'use strict';
const {
  Plugin, PluginSettingTab, Setting, Notice, Modal, FuzzySuggestModal,
  ItemView, MarkdownRenderChild, MarkdownRenderer, TFile, TFolder, normalizePath, Platform,
} = require('obsidian');
const { EditorView } = require('@codemirror/view');

const VIEW_TYPE = 'unternotizen-view';
const CALENDAR_TYPE = 'unternotizen-calendar';
const DUE_KEYS = ['due', 'fällig', 'faellig'];
const CREATED_KEYS = ['created', 'erstellt', 'dateCreated'];
const DEFAULTS = {
  marker: '++',
  version: 5,
  insertAs: 'link',       // embed | link
  storage: 'subfolder',   // subfolder | beside | fixed
  fixedFolder: 'Unternotizen',
  property: 'parents',
  display: 'count',       // count | cards | off: Anzeige der Unternotizen im Parent
  mainSymbol: '+',        // steht vor dem Namen der Hauptnotiz, leer = keins
  oldSymbols: ['›'],      // frühere Zeichen, damit bestehende Hauptnotizen erkannt werden
  merge: true,            // Hauptnotiz und Ordner als ein Eintrag
};

// Gerätebezogen gespeichert, damit nicht mehrere Geräte gleichzeitig nachholen.
const CATCH_UP_KEY = 'unternotizen-catch-up';
const SNAPSHOT_KEY = 'unternotizen-mtimes';
const QUIET_MS = 10000;

const escapeRegex = (s) => s.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');

const pad = (n) => String(n).padStart(2, '0');
const dayKey = (d) => `${d.getFullYear()}-${pad(d.getMonth() + 1)}-${pad(d.getDate())}`;

/** Liest Datumsangaben wie 2026-12-25 oder 2026-12-25T10:30. Ungültiges ergibt null. */
function parseDate(value) {
  if (typeof value !== 'string') return null;
  const m = /^\s*(\d{4})-(\d{2})-(\d{2})(?:[T ](\d{2}):(\d{2}))?/.exec(value);
  if (!m) return null;
  const hasTime = m[4] !== undefined;
  const zoned = hasTime && /(?:Z|[+-]\d{2}:?\d{2})\s*$/.test(value.slice(m[0].length));
  const date = zoned ? new Date(value.trim()) : new Date(+m[1], m[2] - 1, +m[3], +(m[4] || 0), +(m[5] || 0));
  if (Number.isNaN(date.getTime()) || (!zoned && (date.getMonth() !== m[2] - 1 || date.getDate() !== +m[3]))) return null;
  return { date, hasTime };
}

/** Entfernt Zeichen, die in Dateinamen oder Obsidian-Links nicht erlaubt sind. */
function cleanTitle(raw) {
  return raw
    .replace(/^\s*(?:#{1,6}\s+|[-*+]\s+(?:\[.\]\s+)?|>\s+|\d+\.\s+)/, '')
    .replace(/[\\/:*?"<>|#^[\]]/g, ' ')
    .replace(/\s+/g, ' ')
    .trim()
    .replace(/^\.+|\.+$/g, '')
    .slice(0, 120)
    .trim();
}

const inInlineCode = (line, pos) => (line.slice(0, pos).match(/`/g) || []).length % 2 === 1;

/** Findet ++Titel++ direkt vor dem Cursor. */
function findPattern(before, marker) {
  const m = escapeRegex(marker);
  const re = new RegExp(`(^|\\s)${m}(?!\\s)((?:(?!${m}).)+?)${m}$`);
  const hit = re.exec(before);
  if (!hit || /\s$/.test(hit[2]) || inInlineCode(before, hit.index)) return null;
  return { title: hit[2], start: hit.index + hit[1].length };
}

/** Ersetzt jedes ++Titel++ im Text durch replace(Titel). Gibt replace null zurück, bleibt die Stelle stehen. */
function replacePatterns(text, marker, replace) {
  const m = escapeRegex(marker);
  const re = new RegExp(`(^|\\s)${m}(?!\\s)((?:(?!${m}).){1,120}?)${m}(?=$|[\\s.,;:!?)])`, 'g');
  const lines = text.split('\n');
  const plain = lines.map((l) => l.replace(/\r$/, ''));
  return lines.map((line, i) => {
    if (!line.includes(marker) || inProtectedArea(plain.slice(0, i))) return line;
    return line.replace(re, (all, before, title, pos) => {
      if (/\s$/.test(title) || !cleanTitle(title) || inInlineCode(line, pos)) return all;
      const result = replace(title);
      if (result === null) return all;
      return before + (line.trimStart().startsWith('|') ? result.replace('|', '\\|') : result);
    });
  }).join('\n');
}

/** Liegt die Zeile in Frontmatter oder einem Codeblock? */
function inProtectedArea(lines) {
  let fence = null;
  let front = lines[0] === '---';
  for (let i = front ? 1 : 0; i < lines.length; i++) {
    if (front) { if (/^(---|\.\.\.)\s*$/.test(lines[i])) front = false; continue; }
    const f = /^\s*(?:>\s*)*(`{3,}|~{3,})(.*)$/.exec(lines[i]);
    if (!f) continue;
    if (!fence) fence = f[1];
    else if (f[1][0] === fence[0] && f[1].length >= fence.length && !f[2].trim()) fence = null;
  }
  return front || fence !== null;
}

class UnternotizenPlugin extends Plugin {
  async onload() {
    const saved = await this.loadData();
    this.settings = Object.assign({}, DEFAULTS, saved);
    if (saved && !(saved.version >= 4)) {
      // Bis 0.3 wurde der Inhalt eingebettet. Ab 0.4 ist die kompakte Anzeige Standard.
      Object.assign(this.settings, { insertAs: 'link', display: 'count' });
      delete this.settings.showInParent;
    }
    if (saved && !(saved.version >= 5)) {
      // Mit 0.6.1 ist + statt › Standard, weil es auch in anderen Apps oben einsortiert wird.
      if (saved.mainSymbol === '›') this.settings.mainSymbol = '+';
      this.settings.oldSymbols = [...new Set([...this.settings.oldSymbols, '›'])];
      this.settings.version = 5;
      await this.saveData(this.settings);
    }
    this.lastUndo = 0;
    this.localEdits = new Map();
    this.waiting = new Map();
    this.linkTimers = new Set();
    this.register(() => this.linkTimers.forEach((t) => window.clearTimeout(t)));
    this.index = null;
    this.listeners = new Set();

    // Rückgängig/Wiederholen darf das Muster nicht erneut auslösen.
    this.registerEditorExtension(EditorView.updateListener.of((u) => {
      if (u.transactions.some((t) => t.isUserEvent('undo') || t.isUserEvent('redo'))) {
        this.lastUndo = Date.now();
      }
      if (u.transactions.some((t) => ['input', 'delete', 'undo', 'redo'].some((e) => t.isUserEvent(e)))) {
        const file = this.app.workspace.getActiveFile();
        if (file) this.localEdits.set(file.path, Date.now());
      }
    }));
    this.registerEvent(this.app.workspace.on('editor-change', (editor, info) => {
      const file = info.file;
      if (file) window.setTimeout(() => this.checkPattern(editor, file), 0);
    }));

    this.addCommand({
      id: 'create', name: 'Unternotiz anlegen (Auswahl oder Titel)',
      editorCallback: (editor, ctx) => { if (ctx.file) this.createFromCommand(editor, ctx.file); },
    });
    this.addCommand({
      id: 'add-parent', name: 'Weiteren Parent zuordnen',
      checkCallback: (checking) => {
        const file = this.app.workspace.getActiveFile();
        if (!file || file.extension !== 'md') return false;
        if (!checking) this.pickParent(file);
        return true;
      },
    });
    this.addCommand({
      id: 'tidy', name: 'Doppelte Einträge zusammenführen',
      callback: () => this.tidyAll(),
    });
    this.addCommand({
      id: 'process-note', name: 'Muster in dieser Notiz jetzt umwandeln',
      checkCallback: (checking) => {
        const file = this.app.workspace.getActiveFile();
        if (!file || file.extension !== 'md') return false;
        if (!checking) this.processPatterns(file, true);
        return true;
      },
    });
    this.addCommand({
      id: 'mark-mains', name: 'Alle Hauptnotizen kennzeichnen',
      callback: () => this.markAll(),
    });
    this.addCommand({
      id: 'embeds-to-links', name: 'Eingebettete Unternotizen in Links umwandeln (alle Notizen)',
      callback: () => this.embedsToLinks(),
    });
    this.addCommand({ id: 'open-view', name: 'Seitenleiste öffnen', callback: () => this.openView() });
    this.addCommand({
      id: 'set-due', name: 'Fälligkeitsdatum setzen',
      checkCallback: (checking) => {
        const file = this.app.workspace.getActiveFile();
        if (!file || file.extension !== 'md') return false;
        if (!checking) this.pickDue(file);
        return true;
      },
    });
    this.registerEvent(this.app.workspace.on('file-menu', (menu, item) => {
      const file = item instanceof TFolder ? this.noteOfFolder(item.path) : item;
      if (!(file instanceof TFile) || file.extension !== 'md') return;
      menu.addItem((i) => i.setTitle('Fälligkeitsdatum setzen').setIcon('calendar-clock').onClick(() => this.pickDue(file)));
    }));
    this.addCommand({ id: 'open-calendar', name: 'Notizkalender öffnen', callback: () => this.openView(CALENDAR_TYPE) });
    this.addRibbonIcon('network', 'Unternotizen', () => this.openView());
    this.addRibbonIcon('calendar-days', 'Notizkalender', () => this.openView(CALENDAR_TYPE));
    this.registerView(VIEW_TYPE, (leaf) => new UnternotizenView(leaf, this));
    this.registerView(CALENDAR_TYPE, (leaf) => new CalendarView(leaf, this));
    this.registerMarkdownCodeBlockProcessor('unternotizen', (_src, el, ctx) => {
      ctx.addChild(new CardList(el, this, ctx.sourcePath));
    });
    this.addSettingTab(new SettingsTab(this.app, this));

    const changed = () => {
      this.index = null;
      window.clearTimeout(this.timer);
      this.timer = window.setTimeout(() => {
        this.updateExplorer();
        this.updateFooters();
        this.listeners.forEach((fn) => fn());
      }, 250);
    };
    this.registerEvent(this.app.metadataCache.on('changed', changed));
    this.registerEvent(this.app.metadataCache.on('resolved', changed));
    this.registerEvent(this.app.vault.on('rename', (file, oldPath) => {
      changed();
      window.setTimeout(() => this.keepNamesInSync(file, oldPath), 200);
    }));
    this.registerEvent(this.app.vault.on('delete', changed));
    this.register(() => window.clearTimeout(this.timer));

    this.footers = new Map();
    const scheduleFooters = () => {
      // Die Leseansicht baut sich verzögert auf, daher ein zweiter Durchlauf.
      window.clearTimeout(this.footerTimer);
      window.clearTimeout(this.footerTimer2);
      this.footerTimer = window.setTimeout(() => this.updateFooters(), 50);
      this.footerTimer2 = window.setTimeout(() => this.updateFooters(), 500);
    };
    this.registerEvent(this.app.workspace.on('layout-change', scheduleFooters));
    this.registerEvent(this.app.workspace.on('file-open', scheduleFooters));
    this.register(() => {
      window.clearTimeout(this.footerTimer);
      window.clearTimeout(this.footerTimer2);
      for (const host of [...this.footers.keys()]) this.dropFooter(host);
    });

    this.styleEl = document.head.createEl('style');
    this.register(() => this.styleEl.remove());
    this.registerEvent(this.app.workspace.on('file-open', () => this.updateExplorer()));
    this.registerDomEvent(document, 'click', (ev) => this.onExplorerClick(ev), { capture: true });
    this.app.workspace.onLayoutReady(() => {
      this.registerEvent(this.app.vault.on('create', changed));
      this.updateExplorer();
      scheduleFooters();
      this.startCatchUp();
    });
  }

  // ---------- Hauptnotiz und Ordner als ein Eintrag ----------

  /** Dateiname der Hauptnotiz zu einem Ordnernamen, z. B. „› CRO“. */
  mainName(folderName, symbol = this.settings.mainSymbol) {
    return symbol ? `${symbol} ${folderName}` : folderName;
  }

  /** Hauptnotiz eines Ordners, auch mit früherem oder ohne Zeichen. name: abweichender Ordnername. */
  noteOfFolder(path, name = path.split('/').pop()) {
    for (const symbol of [this.settings.mainSymbol, ...this.settings.oldSymbols, '']) {
      const f = this.app.vault.getAbstractFileByPath(`${path}/${this.mainName(name, symbol)}.md`);
      if (f instanceof TFile) return f;
    }
    return null;
  }

  isFolderNote(file) {
    return !!file.parent && !file.parent.isRoot() && file.basename.endsWith(file.parent.name)
      && this.noteOfFolder(file.parent.path) === file;
  }

  /** Name ohne Zeichen, so wie er angezeigt wird. */
  displayName(file) {
    return this.isFolderNote(file) ? file.parent.name : file.basename;
  }

  linkTo(file, source) {
    const target = this.app.metadataCache.fileToLinktext(file, source);
    const name = this.displayName(file);
    return name === file.basename ? `[[${target}]]` : `[[${target}|${name}]]`;
  }

  linkSources(file) {
    const links = this.app.metadataCache.resolvedLinks;
    const files = Object.keys(links).filter((p) => links[p][file.path])
      .map((p) => this.app.vault.getAbstractFileByPath(p)).filter((f) => f instanceof TFile);
    return [...new Set([...files, ...this.childrenOf(file)])];
  }

  /** Benennt eine Hauptnotiz um. Obsidian passt die Links an, danach bekommen sie den lesbaren Namen. */
  async renameMain(file, target, oldName) {
    const sources = this.linkSources(file);
    await this.saveOpen(file);
    await this.app.fileManager.renameFile(file, target);
    await this.finishMain(file, oldName, sources);
  }

  async finishMain(file, oldName, sources) {
    const name = this.displayName(file);
    if (name !== file.basename) {
      await this.app.fileManager.processFrontMatter(file, (fm) => {
        const list = Array.isArray(fm.aliases) ? fm.aliases : fm.aliases ? [fm.aliases] : [];
        const next = list.filter((x) => x !== oldName || oldName === name);
        if (!next.includes(name)) next.push(name);
        fm.aliases = next;
      });
    }
    // Obsidian schreibt die Links teils verzögert um, daher zwei Durchläufe.
    for (const ms of [1000, 6000]) {
      const timer = window.setTimeout(() => {
        this.linkTimers.delete(timer);
        this.nameLinks(file, sources, oldName).catch((e) => console.error('Unternotizen:', e));
      }, ms);
      this.linkTimers.add(timer);
    }
  }

  /** Macht aus [[› CRO]] ein [[› CRO|CRO]], damit im Text weiter „CRO“ steht. */
  async nameLinks(file, sources, oldName) {
    const name = this.displayName(file);
    if (name === file.basename) return;
    const re = new RegExp(`(!?)\\[\\[((?:[^\\]|#]*/)?${escapeRegex(file.basename)})(#[^\\]|]*)?(?:(\\\\?\\|)([^\\]]*))?\\]\\]`, 'g');
    for (const source of sources) {
      if (this.app.vault.getAbstractFileByPath(source.path) !== source) continue;
      const fix = (data) => data.split('\n').map((line) => line.replace(re, (all, embed, target, heading = '', pipe, text) => {
        if (embed || this.app.metadataCache.getFirstLinkpathDest(target, source.path) !== file) return all;
        if (pipe && (text !== oldName || text === name)) return all;
        const sep = pipe || (line.trimStart().startsWith('|') ? '\\|' : '|');
        return `[[${target}${heading}${sep}${name}${pipe ? '' : heading.replace(/#+/g, ' > ')}]]`;
      })).join('\n');
      const before = await this.app.vault.read(source);
      if (fix(before) === before) continue;
      await this.saveOpen(source);
      await this.app.vault.process(source, fix);
    }
  }

  async markAll() {
    let count = 0;
    try {
      for (const f of this.app.vault.getMarkdownFiles().filter((x) => this.isFolderNote(x))) {
        const name = f.parent.name;
        if (f.basename === this.mainName(name)) continue;
        await this.renameMain(f, `${f.parent.path}/${this.mainName(name)}.md`, name);
        count++;
      }
      new Notice(count ? `${count} Hauptnotiz(en) umbenannt.` : 'Alle Hauptnotizen sind schon gekennzeichnet.');
    } catch (e) {
      console.error('Unternotizen:', e);
      new Notice(`Umbenennen abgebrochen nach ${count} Notiz(en): ${e.message}`);
    }
  }

  /** Speichert ungesicherte Eingaben, bevor eine offene Datei verändert wird. */
  async saveOpen(file) {
    const saves = [];
    this.app.workspace.iterateAllLeaves((leaf) => {
      if (leaf.view.file === file && leaf.view.save) saves.push(leaf.view.save());
    });
    await Promise.all(saves);
  }

  /** Verschiebt X.md nach X/› X.md. Obsidian passt Links dabei an. */
  async moveIntoFolder(file) {
    if (this.isFolderNote(file)) return false;
    const folder = file.path.slice(0, -3);
    if (this.noteOfFolder(folder)) return false;
    await this.ensureFolder(folder);
    await this.renameMain(file, `${folder}/${this.mainName(file.basename)}.md`, file.basename);
    return true;
  }

  async tidyAll() {
    const files = this.app.vault.getMarkdownFiles().filter((f) => {
      const folder = f.path.slice(0, -3);
      return !this.isFolderNote(f)
        && this.app.vault.getAbstractFileByPath(folder) instanceof TFolder
        && this.childrenOf(f).some((c) => c.path.startsWith(`${folder}/`));
    });
    let moved = 0;
    try {
      for (const f of files) if (await this.moveIntoFolder(f)) moved++;
      new Notice(moved ? `${moved} Hauptnotiz(en) in ihren Ordner gelegt.` : 'Keine doppelten Einträge gefunden.');
    } catch (e) {
      console.error('Unternotizen:', e);
      new Notice(`Zusammenführen abgebrochen: ${e.message}`);
    }
  }

  /** Wird Ordner oder Hauptnotiz umbenannt, zieht das Gegenstück nach. */
  async keepNamesInSync(file, oldPath) {
    if (!this.settings.merge) return;
    const parts = oldPath.split('/');
    const oldName = parts.pop();
    const { vault, fileManager } = this.app;
    try {
      if (file instanceof TFolder) {
        if (file.name === oldName || this.noteOfFolder(file.path)) return;
        const note = this.noteOfFolder(file.path, oldName);
        if (note) await this.renameMain(note, `${file.path}/${this.mainName(file.name)}.md`, oldName);
      } else if (file instanceof TFile && file.extension === 'md') {
        const dir = parts.join('/');
        if (!dir || file.parent.path !== dir) return;
        const symbols = [this.settings.mainSymbol, ...this.settings.oldSymbols, ''];
        const folderName = parts.pop();
        if (!symbols.some((x) => `${this.mainName(folderName, x)}.md` === oldName)) return;
        const used = symbols.find((x) => x && file.basename.startsWith(`${x} `));
        const name = (used ? file.basename.slice(used.length + 1) : file.basename).trim();
        if (!name || name === folderName) return;
        const target = [...parts, name].join('/');
        if (vault.getAbstractFileByPath(target)) return;
        const sources = this.linkSources(file);
        await fileManager.renameFile(file.parent, target);
        if (file.basename !== this.mainName(name)) await this.renameMain(file, `${target}/${this.mainName(name)}.md`, folderName);
        else await this.finishMain(file, folderName, sources);
      }
    } catch (e) {
      console.error('Unternotizen:', e);
      new Notice(`Ordner und Hauptnotiz konnten nicht gleich benannt werden: ${e.message}`);
    }
  }

  /** Blendet die Hauptnotiz im Dateiexplorer aus und markiert dafür ihren Ordner. */
  updateExplorer() {
    if (!this.settings.merge) { this.styleEl.textContent = ''; return; }
    const attr = (path) => `[data-path="${path.replace(/["\\]/g, '\\$&')}"]`;
    const notes = this.app.vault.getMarkdownFiles().filter((f) => this.isFolderNote(f));
    const rules = notes.map((f) =>
      `.nav-file:has(> .nav-file-title${attr(f.path)}){display:none}`
      + `.nav-folder-title${attr(f.parent.path)} .nav-folder-title-content{text-decoration:underline;text-decoration-color:var(--text-faint);text-underline-offset:3px}`);
    const active = this.app.workspace.getActiveFile();
    if (active && notes.includes(active)) {
      rules.push(`.nav-folder-title${attr(active.parent.path)}{background:var(--nav-item-background-active);color:var(--nav-item-color-active)}`);
    }
    this.styleEl.textContent = rules.join('\n');
  }

  /** Klick auf den Ordnernamen öffnet die Hauptnotiz, der Pfeil klappt weiter auf und zu. */
  onExplorerClick(ev) {
    if (!this.settings.merge || ev.shiftKey || ev.altKey) return;
    const name = ev.target instanceof Element ? ev.target.closest('.nav-folder-title-content') : null;
    if (!name || name.isContentEditable) return;
    const path = name.closest('.nav-folder-title')?.getAttribute('data-path');
    const note = path && path !== '/' ? this.noteOfFolder(path) : null;
    if (!note) return;
    const collapsed = name.closest('.nav-folder')?.classList.contains('is-collapsed');
    const newTab = ev.ctrlKey || ev.metaKey;
    if (!collapsed || newTab) { ev.stopPropagation(); ev.preventDefault(); }
    this.app.workspace.getLeaf(newTab ? 'tab' : false).openFile(note);
    if (Platform.isPhone) this.app.workspace.leftSplit.collapse();
  }

  /** Macht aus ![[Unternotiz]] ein [[Unternotiz]], aber nur bei echten Unternotizen der jeweiligen Notiz. */
  async embedsToLinks() {
    let count = 0;
    let notes = 0;
    try {
      for (const file of this.app.vault.getMarkdownFiles()) {
        const children = this.childrenOf(file);
        if (!children.length) continue;
        await this.saveOpen(file);
        const embeds = (this.app.metadataCache.getFileCache(file)?.embeds || [])
          .filter((e) => !e.link.includes('#') && e.original.startsWith('![[')
            && children.includes(this.app.metadataCache.getFirstLinkpathDest(e.link, file.path)))
          .sort((a, b) => b.position.start.offset - a.position.start.offset);
        if (!embeds.length) continue;
        let changed = 0;
        await this.app.vault.process(file, (data) => {
          changed = 0;
          for (const e of embeds) {
            const { start, end } = e.position;
            // Nur ersetzen, wenn an der Stelle wirklich noch die Einbettung steht.
            if (data.slice(start.offset, end.offset) !== e.original) continue;
            data = data.slice(0, start.offset) + data.slice(start.offset + 1);
            changed++;
          }
          return data;
        });
        if (changed) {
          count += changed;
          notes++;
          for (const c of children) await this.nameLinks(c, [file]);
        }
      }
      new Notice(count ? `${count} Einbettung(en) in ${notes} Notiz(en) in Links umgewandelt.` : 'Keine eingebetteten Unternotizen gefunden.');
    } catch (e) {
      console.error('Unternotizen:', e);
      new Notice(`Umwandeln abgebrochen nach ${count} Einbettung(en): ${e.message}`);
    }
  }

  // ---------- Unternotizen im Parent anzeigen ----------

  updateFooters() {
    const wanted = new Map();
    const compact = this.settings.display === 'count';
    if (this.settings.display !== 'off') {
      for (const leaf of this.app.workspace.getLeavesOfType('markdown')) {
        const { file, contentEl } = leaf.view;
        if (!file || !contentEl) continue;
        const reading = '.markdown-reading-view > .markdown-preview-view > .markdown-preview-sizer';
        const hosts = [
          contentEl.querySelector('.markdown-source-view > .cm-editor > .cm-scroller > .cm-sizer'),
          contentEl.querySelector(`${reading} > ${compact ? '.mod-header' : '.mod-footer'}`) || contentEl.querySelector(reading),
        ];
        for (const host of hosts) if (host) wanted.set(host, file);
      }
    }
    for (const [host, card] of [...this.footers]) {
      if (card.compact !== compact || wanted.get(host) !== card.file || card.containerEl.parentElement !== host) this.dropFooter(host);
    }
    for (const [host, file] of wanted) {
      if (this.footers.has(host)) continue;
      const el = host.createDiv({ cls: compact ? 'un-bar' : 'un-footer' });
      if (compact) {
        // Zwischen Titel/Eigenschaften und Text, in der Leseansicht am Ende des Kopfbereichs.
        const text = [...host.children].find((c) => c.classList.contains('cm-contentContainer'));
        if (text) host.insertBefore(el, text);
      }
      const card = compact ? new CountBar(el, this, file) : new CardList(el, this, file.path, file);
      card.compact = compact;
      this.footers.set(host, card);
      this.addChild(card);
    }
  }

  dropFooter(host) {
    const card = this.footers.get(host);
    this.footers.delete(host);
    this.removeChild(card);
    card.containerEl.remove();
    host.classList.remove('un-has-footer');
  }

  /** Unternotizen, die im Text der Hauptnotiz noch nicht verlinkt oder eingebettet sind. */
  async unlistedChildren(file) {
    const children = this.childrenOf(file);
    if (!children.length) return [];
    if (/^```unternotizen/m.test(await this.app.vault.cachedRead(file))) return [];
    const cache = this.app.metadataCache.getFileCache(file) || {};
    const listed = new Set([...(cache.links || []), ...(cache.embeds || [])].map((l) =>
      this.app.metadataCache.getFirstLinkpathDest(l.link.split('#')[0], file.path)));
    return children.filter((c) => !listed.has(c));
  }

  // ---------- Muster aus anderen Apps nachholen ----------

  get catchUp() {
    const v = this.app.loadLocalStorage(CATCH_UP_KEY);
    return v === null || v === undefined ? !Platform.isMobile : v === true;
  }

  setCatchUp(on) {
    this.app.saveLocalStorage(CATCH_UP_KEY, on);
    if (!on) this.stopWaiting();
    this.saveSnapshot();
  }

  stopWaiting() {
    this.waiting.forEach((t) => window.clearTimeout(t));
    this.waiting.clear();
  }

  saveSnapshot() {
    this.app.saveLocalStorage(SNAPSHOT_KEY,
      Object.fromEntries(this.app.vault.getMarkdownFiles().map((f) => [f.path, f.stat.mtime])));
  }

  startCatchUp() {
    const saveSoon = () => {
      window.clearTimeout(this.snapshotTimer);
      this.snapshotTimer = window.setTimeout(() => this.saveSnapshot(), 10000);
    };
    const onChange = (file) => {
      if (!(file instanceof TFile) || file.extension !== 'md') return;
      saveSoon();
      this.queue(file);
    };
    this.registerEvent(this.app.vault.on('modify', onChange));
    this.registerEvent(this.app.vault.on('create', onChange));
    this.register(() => {
      this.stopWaiting();
      window.clearTimeout(this.snapshotTimer);
    });
    // Was sich geändert hat, während Obsidian zu war. Beim allerersten Start bleibt Altes unangetastet.
    const known = this.app.loadLocalStorage(SNAPSHOT_KEY);
    if (known) {
      for (const f of this.app.vault.getMarkdownFiles()) if (known[f.path] !== f.stat.mtime) this.queue(f);
    }
    // Erst nach der Wartezeit speichern, sonst ginge Offenes bei schnellem Beenden verloren.
    this.snapshotTimer = window.setTimeout(() => this.saveSnapshot(), known ? QUIET_MS + 10000 : 0);
  }

  /** Prüft eine Notiz, sobald sie 10 Sekunden lang unverändert ist. */
  queue(file) {
    if (!this.catchUp || !this.settings.marker) return;
    window.clearTimeout(this.waiting.get(file));
    this.waiting.set(file, window.setTimeout(() => {
      this.waiting.delete(file);
      if (this.app.vault.getAbstractFileByPath(file.path) !== file) return;
      // In Obsidian Getipptes erledigt die Eingabe selbst, Rückgängiggemachtes soll so bleiben.
      if (Date.now() - (this.localEdits.get(file.path) || 0) < QUIET_MS * 2) return;
      this.processPatterns(file, false);
    }, QUIET_MS));
  }

  async processPatterns(file, manual) {
    const { marker } = this.settings;
    try {
      if (!marker) { if (manual) new Notice('In den Einstellungen ist kein Muster festgelegt.'); return; }
      if (manual) await this.saveOpen(file);
      const titles = new Set();
      replacePatterns(await this.app.vault.read(file), marker, (t) => { titles.add(t); return null; });
      const links = new Map();
      for (const raw of titles) {
        const plan = this.planChild(file, raw);
        if (plan.error) { new Notice(`„${this.displayName(file)}“: ${plan.error}`); continue; }
        await this.writeChild(plan, file, '');
        links.set(raw, plan);
      }
      if (!links.size) { if (manual && !titles.size) new Notice('Kein Muster in dieser Notiz gefunden.'); return; }
      await this.saveOpen(file);
      await this.app.vault.process(file, (data) =>
        replacePatterns(data, marker, (t) => (links.has(t) ? links.get(t).insert : null)));
      new Notice(`Unternotizen in „${this.displayName(file)}“ verknüpft: ${[...links.values()].map((p) => p.title).join(', ')}`, 10000);
    } catch (e) {
      console.error('Unternotizen:', e);
      new Notice(`Muster in „${this.displayName(file)}“ konnten nicht umgewandelt werden: ${e.message}`);
    }
  }

  // ---------- Anlegen ----------

  checkPattern(editor, file) {
    if (!this.settings.marker || Date.now() - this.lastUndo < 300) return;
    if (editor.somethingSelected()) return;
    const cur = editor.getCursor();
    const hit = findPattern(editor.getLine(cur.line).slice(0, cur.ch), this.settings.marker);
    if (!hit || !cleanTitle(hit.title)) return;
    if (inProtectedArea(editor.getRange({ line: 0, ch: 0 }, { line: cur.line, ch: 0 }).split('\n').slice(0, -1))) return;
    this.createChild(editor, file, hit.title, '', { line: cur.line, ch: hit.start }, cur);
  }

  createFromCommand(editor, file) {
    const from = editor.getCursor('from');
    const to = editor.getCursor('to');
    const text = editor.getSelection().trim();
    if (text) {
      const [first, ...rest] = text.split('\n');
      this.createChild(editor, file, first, rest.join('\n').trim(), from, to);
    } else {
      new TitleModal(this.app, (title) => this.createChild(editor, file, title, '', from, to)).open();
    }
  }

  childFolder(parent) {
    const dir = parent.parent && !parent.parent.isRoot() ? parent.parent.path : '';
    if (this.settings.storage === 'fixed') return normalizePath(this.settings.fixedFolder || '/');
    if (this.settings.storage === 'beside') return dir;
    // Heißt die Hauptnotiz wie ihr Ordner, liegen die Unternotizen direkt darin.
    if (this.isFolderNote(parent)) return dir;
    return dir ? `${dir}/${parent.basename}` : parent.basename;
  }

  /** Legt fest, wo die Unternotiz liegt und wie sie verlinkt wird, ohne etwas zu verändern. */
  planChild(parent, rawTitle) {
    const title = cleanTitle(rawTitle);
    if (!title) return { error: 'Kein gültiger Titel für die Unternotiz.' };
    let folder = this.childFolder(parent);
    if (folder === '/') folder = '';
    const path = normalizePath(folder ? `${folder}/${title}.md` : `${title}.md`);
    const merge = this.settings.merge && this.settings.storage === 'subfolder';
    if (path.toLowerCase() === parent.path.toLowerCase()
      || (merge && title.toLowerCase() === this.displayName(parent).toLowerCase())) {
      return { error: 'Die Unternotiz kann nicht so heißen wie ihre Hauptnotiz.' };
    }
    const all = this.app.vault.getMarkdownFiles();
    // Hat die Unternotiz selbst schon Unternotizen, liegt sie in ihrem eigenen Ordner.
    const own = path.slice(0, -3).toLowerCase();
    const existing = all.find((f) => f.path.toLowerCase() === path.toLowerCase())
      || all.find((f) => f.parent && f.parent.path.toLowerCase() === own && this.isFolderNote(f));
    const sameName = all.filter((f) => f !== existing && this.displayName(f).toLowerCase() === title.toLowerCase());
    const target = existing ? existing.path : path;
    const name = target.split('/').pop().slice(0, -3);
    const shown = existing ? this.displayName(existing) : title;
    const unique = !all.some((f) => f !== existing && f.basename.toLowerCase() === name.toLowerCase());
    const link = !unique ? `[[${target.slice(0, -3)}|${shown}]]` : name === shown ? `[[${name}]]` : `[[${name}|${shown}]]`;
    return { title, folder, path, merge, existing, sameName, insert: (this.settings.insertAs === 'embed' ? '!' : '') + link };
  }

  async writeChild(plan, parent, body) {
    const { title, folder, path, merge, existing, sameName } = plan;
    if (merge) await this.moveIntoFolder(parent);
    if (existing) {
      if (await this.addParent(existing, parent)) new Notice(`Vorhandene Notiz „${title}“ eingebunden.`);
      return;
    }
    if (folder) await this.ensureFolder(folder);
    const parentLink = this.linkTo(parent, path);
    await this.app.vault.create(path,
      `---\n${this.settings.property}:\n  - ${JSON.stringify(parentLink)}\n---\n${body ? body + '\n' : ''}`);
    if (sameName.length) {
      new Notice(`Achtung: „${title}“ gibt es auch hier:\n${sameName.map((f) => f.path).join('\n')}`, 8000);
    }
  }

  async createChild(editor, parent, rawTitle, body, from, to) {
    const plan = this.planChild(parent, rawTitle);
    if (plan.error) { new Notice(plan.error); return; }
    if (plan.existing && body) {
      new Notice(`„${plan.title}“ gibt es hier schon. Der markierte Text bleibt unverändert stehen.`);
      return;
    }
    const inTable = editor.getLine(from.line).trimStart().startsWith('|');
    const insert = inTable ? plan.insert.replace('|', '\\|') : plan.insert;
    const replace = () => {
      editor.replaceRange(insert, from, to);
      editor.setCursor({ line: from.line, ch: from.ch + insert.length });
    };
    // Bei ausgelagertem Text erst die Datei schreiben, damit nichts verloren gehen kann.
    const original = editor.getRange(from, to);
    if (!body) replace();
    try {
      await this.writeChild(plan, parent, body);
      if (body) {
        if (editor.getRange(from, to) === original) replace();
        else new Notice('Unternotiz angelegt. Der Text wurde inzwischen geändert und deshalb nicht ersetzt.');
      }
    } catch (e) {
      console.error('Unternotizen:', e);
      new Notice(`Unternotiz konnte nicht angelegt werden: ${e.message}`);
    }
  }

  async ensureFolder(folder) {
    let current = '';
    for (const part of folder.split('/')) {
      current = current ? `${current}/${part}` : part;
      if (!this.app.vault.getAbstractFileByPath(current)) await this.app.vault.createFolder(current);
    }
  }

  // ---------- Parents ----------

  parentsOf(file) {
    const fm = this.app.metadataCache.getFileCache(file)?.frontmatter;
    const value = fm?.[this.settings.property];
    const list = Array.isArray(value) ? value : value ? [value] : [];
    const result = [];
    for (const entry of list) {
      const target = this.resolveLink(entry, file.path);
      if (target && target !== file && !result.includes(target)) result.push(target);
    }
    return result;
  }

  resolveLink(entry, source) {
    if (typeof entry !== 'string') return null;
    const m = /^\s*\[\[([^\]|#]+)/.exec(entry);
    return this.app.metadataCache.getFirstLinkpathDest((m ? m[1] : entry).trim(), source);
  }

  childrenOf(file) {
    if (!this.index) {
      this.index = new Map();
      for (const f of this.app.vault.getMarkdownFiles()) {
        for (const p of this.parentsOf(f)) {
          if (!this.index.has(p.path)) this.index.set(p.path, []);
          this.index.get(p.path).push(f);
        }
      }
      this.index.forEach((l) => l.sort((a, b) => this.displayName(a).localeCompare(this.displayName(b), 'de', { numeric: true })));
    }
    return this.index.get(file.path) || [];
  }

  isDescendant(file, ancestor, seen = new Set()) {
    if (seen.has(ancestor.path)) return false;
    seen.add(ancestor.path);
    return this.childrenOf(ancestor).some((c) => c === file || this.isDescendant(file, c, seen));
  }

  async addParent(child, parent) {
    if (child === parent || this.isDescendant(parent, child)) {
      new Notice('Das würde einen Kreis ergeben: Die gewählte Notiz liegt selbst unter dieser Notiz.');
      return false;
    }
    const link = this.linkTo(parent, child.path);
    await this.app.fileManager.processFrontMatter(child, (fm) => {
      const key = this.settings.property;
      const list = Array.isArray(fm[key]) ? fm[key] : fm[key] ? [fm[key]] : [];
      if (!list.some((e) => this.resolveLink(e, child.path) === parent)) list.push(link);
      fm[key] = list;
    });
    return true;
  }

  async removeParent(child, parent) {
    await this.app.fileManager.processFrontMatter(child, (fm) => {
      const key = this.settings.property;
      const list = Array.isArray(fm[key]) ? fm[key] : fm[key] ? [fm[key]] : [];
      fm[key] = list.filter((e) => this.resolveLink(e, child.path) !== parent);
    });
  }

  pickParent(child) {
    new ParentPicker(this.app, child, async (item) => {
      try {
        const parent = item instanceof TFolder ? await this.folderNote(item) : item;
        if (await this.addParent(child, parent)) new Notice(`„${this.displayName(child)}“ liegt jetzt auch unter „${this.displayName(parent)}“.`);
      } catch (e) {
        console.error('Unternotizen:', e);
        new Notice(`Zuordnen fehlgeschlagen: ${e.message}`);
      }
    }).open();
  }

  /** Ein Ordner wird über eine gleichnamige Übersichtsnotiz darin zum Parent. */
  async folderNote(folder) {
    const found = this.noteOfFolder(folder.path);
    if (found) return found;
    const head = this.settings.mainSymbol ? `---\naliases:\n  - ${JSON.stringify(folder.name)}\n---\n` : '';
    return this.app.vault.create(`${folder.path}/${this.mainName(folder.name)}.md`, head + (this.settings.display === 'cards' ? '```unternotizen\n```\n' : ''));
  }

  async openView(type = VIEW_TYPE) {
    let leaf = this.app.workspace.getLeavesOfType(type)[0];
    if (!leaf) {
      leaf = this.app.workspace.getRightLeaf(false);
      if (!leaf) return;
      await leaf.setViewState({ type, active: true });
    }
    this.app.workspace.revealLeaf(leaf);
  }

  dueOf(file) {
    const fm = this.app.metadataCache.getFileCache(file)?.frontmatter || {};
    for (const key of DUE_KEYS) {
      const found = parseDate(fm[key]);
      if (found) return found;
    }
    return null;
  }

  /** Mit Fälligkeit zählt nur diese, sonst das Erstellungsdatum. */
  calendarDate(file) {
    const due = this.dueOf(file);
    return due ? { ...due, due: true } : { ...this.createdAt(file), due: false };
  }

  pickDue(file) {
    const current = this.dueOf(file);
    new DueModal(this.app, this.displayName(file), current ? dayKey(current.date) : '', (day) =>
      this.setDue(file, day).catch((e) => {
        console.error('Unternotizen:', e);
        new Notice(`Fälligkeitsdatum konnte nicht gespeichert werden: ${e.message}`);
      })).open();
  }

  /** day: JJJJ-MM-TT, leer entfernt die Fälligkeit. */
  async setDue(file, day) {
    await this.saveOpen(file);
    await this.app.fileManager.processFrontMatter(file, (fm) => {
      const key = DUE_KEYS.find((k) => k in fm) || DUE_KEYS[0];
      for (const k of DUE_KEYS) if (k !== key || !day) delete fm[k];
      if (day) fm[key] = day;
    });
    new Notice(day
      ? `„${this.displayName(file)}“ ist fällig am ${parseDate(day).date.toLocaleDateString('de-DE')}.`
      : `Fälligkeitsdatum von „${this.displayName(file)}“ entfernt.`);
  }

  /** Erstellungsdatum: zuerst Eigenschaft, dann Tagesnotiz-Name, sonst das Datum der Datei. */
  createdAt(file) {
    const fm = this.app.metadataCache.getFileCache(file)?.frontmatter || {};
    for (const key of CREATED_KEYS) {
      const found = parseDate(fm[key]);
      if (found) return found;
    }
    const daily = /^\d{4}-\d{2}-\d{2}$/.test(file.basename) ? parseDate(file.basename) : null;
    return daily || { date: new Date(file.stat.ctime), hasTime: true };
  }

  fileLink(el, file) {
    const a = el.createEl('a', { text: this.displayName(file), href: '#' });
    a.addEventListener('click', (ev) => {
      ev.preventDefault();
      this.app.workspace.getLeaf(ev.ctrlKey || ev.metaKey ? 'tab' : false).openFile(file);
    });
    return a;
  }
}

/** Zeile „3 Unternotizen“ im Parent, aufklappbar zur Liste. */
class CountBar extends MarkdownRenderChild {
  constructor(el, plugin, file) {
    super(el);
    this.plugin = plugin;
    this.file = file;
    this.open = false;
  }
  onload() {
    const update = () => this.draw();
    this.plugin.listeners.add(update);
    this.register(() => this.plugin.listeners.delete(update));
    for (const type of ['mousedown', 'click']) {
      this.containerEl.addEventListener(type, (ev) => ev.stopPropagation());
    }
    this.draw();
  }
  draw() {
    const label = (n) => (n === 1 ? '1 Unternotiz' : `${n} Unternotizen`);
    const rows = this.plugin.childrenOf(this.file).map((c) => [c, this.plugin.childrenOf(c).length]);
    const signature = JSON.stringify(rows.map(([c, n]) => [c.path, n]));
    if (signature === this.signature) return;
    this.signature = signature;
    this.containerEl.empty();
    if (!rows.length) return;
    const box = this.containerEl.createEl('details');
    box.open = this.open;
    box.addEventListener('toggle', () => { this.open = box.open; });
    box.createEl('summary', { text: label(rows.length) });
    for (const [child, n] of rows) {
      const row = box.createDiv({ cls: 'un-row' });
      this.plugin.fileLink(row, child);
      if (n) row.createEl('span', { cls: 'un-empty', text: label(n) });
    }
  }
}

class CardList extends MarkdownRenderChild {
  /** Mit footerFile: Anzeige am Ende dieser Notiz, sonst Inhalt eines Codeblocks. */
  constructor(el, plugin, sourcePath, footerFile = null) {
    super(el);
    this.file = footerFile;
    this.plugin = plugin;
    this.sourcePath = sourcePath;
    this.run = 0;
  }
  onload() {
    const update = () => this.draw();
    this.plugin.listeners.add(update);
    this.register(() => this.plugin.listeners.delete(update));
    if (this.file) {
      // Klicks sollen Links öffnen und nicht den Editor darunter ansprechen.
      this.containerEl.addEventListener('mousedown', (ev) => ev.stopPropagation());
      this.containerEl.addEventListener('click', (ev) => {
        ev.stopPropagation();
        const a = ev.target instanceof Element ? ev.target.closest('a.internal-link') : null;
        if (!a) return;
        ev.preventDefault();
        const source = a.closest('.un-card')?.getAttribute('data-source') || this.file.path;
        this.plugin.app.workspace.openLinkText(a.getAttribute('data-href') || a.getAttribute('href'), source, ev.ctrlKey || ev.metaKey);
      });
    }
    this.draw();
  }
  async draw() {
    const run = ++this.run;
    const app = this.plugin.app;
    const file = this.file || app.vault.getAbstractFileByPath(this.sourcePath);
    if (!(file instanceof TFile)) return;
    const children = this.file ? await this.plugin.unlistedChildren(file) : this.plugin.childrenOf(file);
    const texts = await Promise.all(children.map((c) => app.vault.cachedRead(c)));
    if (run !== this.run) return;
    const signature = JSON.stringify(children.map((c, i) => [c.path, texts[i]]));
    if (signature === this.signature) return;
    this.signature = signature;
    this.containerEl.empty();
    if (this.file) {
      this.containerEl.parentElement?.classList.toggle('un-has-footer', children.length > 0);
      if (children.length) this.containerEl.createDiv({ cls: 'un-heading', text: 'Zugeordnete Notizen' });
    } else if (!children.length) this.containerEl.createDiv({ cls: 'un-empty', text: 'Noch keine Unternotizen.' });
    for (let i = 0; i < children.length; i++) {
      const card = this.containerEl.createEl('details', { cls: 'un-card' });
      card.open = true;
      card.setAttribute('data-source', children[i].path);
      this.plugin.fileLink(card.createEl('summary'), children[i]);
      // Verschachtelte Einbettungen werden zu Links, damit keine Endlosschleife entsteht.
      const text = texts[i]
        .replace(/^---\r?\n[\s\S]*?\r?\n---(?:\r?\n|$)/, '')
        .replace(/^```unternotizen[\s\S]*?^```\s*$/gm, '')
        .replace(/!\[\[(?![^\]]+\.(?:png|jpe?g|gif|svg|webp|bmp|avif|pdf|mp3|mp4|m4a|wav|webm)[\]|#])/gi, '[[');
      await MarkdownRenderer.render(app, text, card.createDiv(), children[i].path, this);
      if (run !== this.run) return;
    }
  }
}

class UnternotizenView extends ItemView {
  constructor(leaf, plugin) { super(leaf); this.plugin = plugin; }
  getViewType() { return VIEW_TYPE; }
  getDisplayText() { return 'Unternotizen'; }
  getIcon() { return 'network'; }
  async onOpen() {
    const update = () => this.draw();
    this.plugin.listeners.add(update);
    this.register(() => this.plugin.listeners.delete(update));
    this.registerEvent(this.app.workspace.on('file-open', update));
    this.draw();
  }
  draw() {
    const el = this.contentEl;
    el.empty();
    const file = this.app.workspace.getActiveFile();
    if (!file || file.extension !== 'md') {
      el.createDiv({ cls: 'un-empty', text: 'Öffne eine Notiz.' });
      return;
    }
    el.createEl('h4', { text: this.plugin.displayName(file) });
    el.createDiv({ cls: 'un-heading', text: 'Parents' });
    const parents = this.plugin.parentsOf(file);
    if (!parents.length) el.createDiv({ cls: 'un-empty', text: 'Keine' });
    for (const p of parents) {
      const row = el.createDiv({ cls: 'un-row' });
      this.plugin.fileLink(row, p);
      const btn = row.createEl('button', { text: '✕', attr: { 'aria-label': 'Zuordnung entfernen' } });
      btn.addEventListener('click', () => this.plugin.removeParent(file, p));
    }
    el.createEl('button', { text: 'Parent zuordnen' })
      .addEventListener('click', () => this.plugin.pickParent(file));
    el.createDiv({ cls: 'un-heading', text: 'Unternotizen' });
    if (!this.plugin.childrenOf(file).length) el.createDiv({ cls: 'un-empty', text: 'Keine' });
    this.tree(el, file, [file.path]);
  }
  tree(el, file, trail) {
    for (const child of this.plugin.childrenOf(file)) {
      this.plugin.fileLink(el.createDiv({ cls: 'un-row' }), child);
      if (!trail.includes(child.path) && this.plugin.childrenOf(child).length) {
        this.tree(el.createDiv({ cls: 'un-children' }), child, [...trail, child.path]);
      }
    }
  }
}

class CalendarView extends ItemView {
  constructor(leaf, plugin) {
    super(leaf);
    this.plugin = plugin;
    this.selected = new Date();
    this.month = new Date(this.selected.getFullYear(), this.selected.getMonth(), 1);
  }
  getViewType() { return CALENDAR_TYPE; }
  getDisplayText() { return 'Notizkalender'; }
  getIcon() { return 'calendar-days'; }
  async onOpen() {
    const update = () => this.draw();
    this.plugin.listeners.add(update);
    this.register(() => this.plugin.listeners.delete(update));
    this.draw();
  }

  select(date) {
    this.selected = date;
    this.month = new Date(date.getFullYear(), date.getMonth(), 1);
    this.draw();
  }

  shift(months) {
    this.month = new Date(this.month.getFullYear(), this.month.getMonth() + months, 1);
    this.draw();
  }

  draw() {
    const days = new Map();
    for (const file of this.app.vault.getMarkdownFiles()) {
      const entry = { file, ...this.plugin.calendarDate(file) };
      const key = dayKey(entry.date);
      if (!days.has(key)) days.set(key, []);
      days.get(key).push(entry);
    }
    const el = this.contentEl;
    const scroll = el.scrollTop;
    el.empty();

    const head = el.createDiv({ cls: 'un-cal-head' });
    const button = (text, label, onClick) => head.createEl('button', { text, attr: { 'aria-label': label } })
      .addEventListener('click', onClick);
    button('‹', 'Vorheriger Monat', () => this.shift(-1));
    head.createDiv({ cls: 'un-cal-title', text: this.month.toLocaleDateString('de-DE', { month: 'long', year: 'numeric' }) });
    button('›', 'Nächster Monat', () => this.shift(1));
    button('Heute', 'Zum heutigen Tag', () => this.select(new Date()));

    const grid = el.createDiv({ cls: 'un-cal-grid' });
    for (const name of ['Mo', 'Di', 'Mi', 'Do', 'Fr', 'Sa', 'So']) grid.createDiv({ cls: 'un-cal-weekday', text: name });
    const year = this.month.getFullYear();
    const month = this.month.getMonth();
    const offset = (this.month.getDay() + 6) % 7;
    const cells = Math.ceil((offset + new Date(year, month + 1, 0).getDate()) / 7) * 7;
    const today = dayKey(new Date());
    const selected = dayKey(this.selected);
    for (let i = 0; i < cells; i++) {
      const date = new Date(year, month, 1 - offset + i);
      const key = dayKey(date);
      const count = days.get(key)?.length || 0;
      const cls = ['un-cal-day'];
      if (date.getMonth() !== month) cls.push('is-outside');
      if (key === today) cls.push('is-today');
      if (key === selected) cls.push('is-selected');
      const day = grid.createEl('button', {
        cls: cls.join(' '),
        attr: {
          'aria-label': `${date.toLocaleDateString('de-DE', { day: 'numeric', month: 'long' })}, ${count === 1 ? '1 Notiz' : `${count} Notizen`}`,
          'aria-pressed': String(key === selected),
        },
      });
      day.createDiv({ text: String(date.getDate()) });
      day.createDiv({ cls: 'un-cal-count', text: count ? String(count) : '' });
      day.addEventListener('click', () => this.select(date));
    }

    const list = days.get(selected) || [];
    el.createDiv({ cls: 'un-heading', text: this.selected.toLocaleDateString('de-DE', { weekday: 'long', day: 'numeric', month: 'long', year: 'numeric' }) });
    if (!list.length) el.createDiv({ cls: 'un-empty', text: 'An diesem Tag gibt es keine Notizen.' });
    // Fälliges zuerst, dann Einträge ohne Uhrzeit (z. B. Tagesnotizen), danach chronologisch.
    list.sort((a, b) => b.due - a.due || a.hasTime - b.hasTime || a.date - b.date
      || this.plugin.displayName(a.file).localeCompare(this.plugin.displayName(b.file), 'de', { numeric: true }));
    for (const { file, date, hasTime, due } of list) {
      const row = el.createDiv({ cls: 'un-cal-note' });
      row.createDiv({ cls: 'un-cal-time', text: hasTime ? `${pad(date.getHours())}:${pad(date.getMinutes())}` : due ? 'fällig' : '' });
      const text = row.createDiv({ cls: 'un-cal-name' });
      this.plugin.fileLink(text, file);
      const parents = this.plugin.parentsOf(file).map((p) => this.plugin.displayName(p));
      const details = [];
      if (parents.length) details.push(`in ${parents.join(', ')}`);
      if (due) details.push(`erstellt am ${this.plugin.createdAt(file).date.toLocaleDateString('de-DE')}`);
      if (details.length) text.createDiv({ cls: 'un-cal-parents', text: details.join(' · ') });
    }
    el.scrollTop = scroll;
  }
}

class ParentPicker extends FuzzySuggestModal {
  constructor(app, child, onPick) {
    super(app);
    this.child = child;
    this.onPick = onPick;
    this.setPlaceholder('Notiz oder Ordner wählen');
  }
  getItems() {
    return this.app.vault.getAllLoadedFiles().filter((f) =>
      f instanceof TFolder ? !f.isRoot() : f instanceof TFile && f.extension === 'md' && f !== this.child);
  }
  getItemText(item) { return item instanceof TFolder ? `📁 ${item.path}` : item.path.slice(0, -3); }
  onChooseItem(item) { this.onPick(item); }
}

class TitleModal extends Modal {
  constructor(app, onSubmit) { super(app); this.onSubmit = onSubmit; }
  onOpen() {
    this.titleEl.setText('Neue Unternotiz');
    let title = '';
    const submit = () => { this.close(); this.onSubmit(title); };
    new Setting(this.contentEl).setName('Titel').addText((t) => {
      t.onChange((v) => { title = v; });
      t.inputEl.addEventListener('keydown', (e) => {
        if (e.key === 'Enter' && !e.isComposing) { e.preventDefault(); submit(); }
      });
      window.setTimeout(() => t.inputEl.focus(), 0);
    });
    new Setting(this.contentEl).addButton((b) => b.setButtonText('Anlegen').setCta().onClick(submit));
  }
  onClose() { this.contentEl.empty(); }
}

class DueModal extends Modal {
  constructor(app, name, day, onSubmit) {
    super(app);
    this.name = name;
    this.day = day;
    this.onSubmit = onSubmit;
  }
  onOpen() {
    this.titleEl.setText(`Fälligkeitsdatum: ${this.name}`);
    let day = this.day;
    const submit = () => {
      if (!parseDate(day)) { new Notice('Bitte ein Datum wählen.'); return; }
      this.close();
      this.onSubmit(day);
    };
    new Setting(this.contentEl).setName('Fällig am').addText((t) => {
      t.inputEl.type = 'date';
      t.setValue(day).onChange((v) => { day = v; });
      t.inputEl.addEventListener('keydown', (e) => { if (e.key === 'Enter') { e.preventDefault(); submit(); } });
      window.setTimeout(() => t.inputEl.focus(), 0);
    });
    const buttons = new Setting(this.contentEl);
    if (this.day) buttons.addButton((b) => b.setButtonText('Entfernen').onClick(() => { this.close(); this.onSubmit(''); }));
    buttons.addButton((b) => b.setButtonText('Speichern').setCta().onClick(submit));
  }
  onClose() { this.contentEl.empty(); }
}

class SettingsTab extends PluginSettingTab {
  constructor(app, plugin) { super(app, plugin); this.plugin = plugin; }
  display() {
    const { containerEl, plugin } = this;
    const s = plugin.settings;
    const save = async (key, value) => { s[key] = value; plugin.index = null; await plugin.saveData(s); };
    containerEl.empty();
    new Setting(containerEl).setName('Zeichen für das Muster')
      .setDesc('Steht vor und nach dem Titel, z. B. ++Titel++. Leer lassen schaltet das Muster ab.')
      .addText((t) => t.setValue(s.marker).onChange((v) => save('marker', v.trim())));
    new Setting(containerEl).setName('Muster aus anderen Apps nachholen')
      .setDesc('Wandelt Muster um, die z. B. in TaskForge geschrieben wurden, sobald die Notiz 10 Sekunden unverändert ist. Gilt nur für dieses Gerät und sollte nur auf einem Gerät an sein.')
      .addToggle((t) => t.setValue(plugin.catchUp).onChange((v) => plugin.setCatchUp(v)));
    new Setting(containerEl).setName('Einfügen als')
      .addDropdown((d) => d.addOption('link', 'Link').addOption('embed', 'Eingebetteter Inhalt')
        .setValue(s.insertAs).onChange((v) => save('insertAs', v)));
    new Setting(containerEl).setName('Speicherort')
      .addDropdown((d) => d.addOption('subfolder', 'Unterordner mit Namen der Hauptnotiz')
        .addOption('beside', 'Neben der Hauptnotiz').addOption('fixed', 'Fester Ordner')
        .setValue(s.storage).onChange((v) => save('storage', v)));
    new Setting(containerEl).setName('Fester Ordner').setDesc('Gilt nur für „Fester Ordner“.')
      .addText((t) => t.setValue(s.fixedFolder).onChange((v) => save('fixedFolder', v.trim())));
    let symbol = s.mainSymbol;
    new Setting(containerEl).setName('Zeichen für Hauptnotizen')
      .setDesc('Steht vor dem Dateinamen, z. B. + CRO. Der Name ohne Zeichen bleibt als Alias. Leer lassen für kein Zeichen. Nach einer Änderung den Befehl „Alle Hauptnotizen kennzeichnen“ ausführen.')
      .addText((t) => t.setValue(s.mainSymbol).onChange((v) => { symbol = v; }))
      .addButton((b) => b.setButtonText('Übernehmen').onClick(async () => {
        const clean = symbol.trim();
        if (/[\\/:*?"<>|#^[\]]/.test(clean) || clean.startsWith('.')) {
          new Notice('Dieses Zeichen ist in Dateinamen oder Links nicht erlaubt.');
          return;
        }
        if (clean === s.mainSymbol) return;
        s.oldSymbols = [...new Set([s.mainSymbol, ...s.oldSymbols])].filter((x) => x && x !== clean);
        await save('mainSymbol', clean);
        plugin.updateExplorer();
        new Notice('Zeichen übernommen.');
      }));
    new Setting(containerEl).setName('Hauptnotiz und Ordner zusammenfassen')
      .setDesc('Die Hauptnotiz liegt in ihrem Ordner und erscheint nicht als zweiter Eintrag. Klick auf den Ordnernamen öffnet sie.')
      .addToggle((t) => t.setValue(s.merge).onChange(async (v) => { await save('merge', v); plugin.updateExplorer(); }));
    new Setting(containerEl).setName('Unternotizen im Parent')
      .setDesc('Die Datei selbst wird dafür nicht verändert.')
      .addDropdown((d) => d.addOption('count', 'Nur Anzahl, aufklappbar').addOption('cards', 'Karten mit Inhalt am Ende')
        .addOption('off', 'Nicht anzeigen')
        .setValue(s.display).onChange(async (v) => { await save('display', v); plugin.updateFooters(); }));
    new Setting(containerEl).setName('Name der Eigenschaft')
      .addText((t) => t.setValue(s.property).onChange((v) => save('property', v.trim() || DEFAULTS.property)));
  }
}

module.exports = UnternotizenPlugin;
