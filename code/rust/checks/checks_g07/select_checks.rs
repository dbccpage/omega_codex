//! Select the checks a change reaches, and say why each one was selected.
//!
//! Reads the repository and runs nothing except `git`.
//!
//! Selection rule (one rule, applied uniformly):
//!   A check is selected when its *watch set* meets the *reach* of the change.
//!
//!   * reach(change) = the changed files, plus every Lean file that transitively imports a
//!     changed Lean file (reverse import closure).
//!   * watch(check) = the transitive closure, from the check file, of
//!       - Rust module references read from the source text: `crate::m`, `self::m`,
//!         `super::m`, `<own crate>::m` from a test or binary, `mod m;` (with `#[path]`), and
//!         `<dep>::m` for path dependencies of the crate; the crate's `Cargo.toml` and
//!         `Cargo.lock`. `mod` lines of `src/lib.rs` are not followed, so a check watches the
//!         modules it names, not the whole crate;
//!       - repository paths the code names as string literals or `.join("a").join("b")`
//!         chains, and paths relative to the file or its crate. A named directory watches
//!         everything under it;
//!       - Lean imports of every watched Lean file;
//!       - entries declared in `anomalon/omega_engine/operations/operations/cicd/local_ci/declared_deps.json`, for dependencies no
//!         static reading can recover.
//!   * DAG edge: a node whose lean_file / receipt_json / rust_module is in reach selects the
//!     node's checks.
//!
//! The reading of Rust is textual (comments and literals are told apart, nothing is type
//! checked): a module reached only through a glob import, a macro or a re-export under another
//! name is not found and must be declared. A changed code or data file that no check watches
//! is UNWATCHED and makes the plan incomplete. It is never counted as passing.
//!
//! Replaces `scripts/local_ci/select_checks.py`. Differences: the checks are the integration
//! tests and `check_*` binaries of the crates under `code/rust/src/checks`, with `cargo` commands;
//! the toolchain of a check is `lean` or `rust` (there is no `python` toolchain).

use crate::gated_execution::lean_imports;
use crate::pyjson::{obj, Style, J};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;

pub const REPO_DIRS: &[&str] =
    &["lean4", "scripts", "docs", "dag", "code", "tests", "evidence", "audit", "atlas", "research", "education", "ci", "operations"];
pub const PROSE_SUFFIXES: &[&str] = &[".md", ".txt", ".pdf", ".tex", ".bib", ".png", ".jpg", ".svg", ".html"];
/// Directories that are bases for building paths, not dependencies on everything beneath.
pub const BASE_DIRS: &[&str] = &["code/rust", "code/rust/checks"];
pub const LEAN_ENV_MARKERS: &[&str] = &["OMEGA_TEST_LEAN_MUTATIONS", "OMEGA_REQUIRE_LEAN_ARTIFACTS"];
pub const LAKE_INPUTS: &[&str] = &["lakefile.toml", "lean-toolchain", "lake-manifest.json"];
pub const CHECK_CRATES_DIR: &str = "code/rust/checks";
/// Binaries that are checks although their name does not begin with `check_`.
pub const EXTRA_CHECK_BINS: &[&str] = &["validate_derivation_dag", "verify_genesis_record"];
/// The binary selected on every run (sub-second structural gate).
pub const ALWAYS_BIN: &str = "validate_derivation_dag";
/// Key of a node's `artifacts` that lists its checks.
pub const CHECKS_KEY: &str = "rust_checks";

// ---------------------------------------------------------------- reading Rust source

/// One piece of a Rust source: code with comments removed, or the value of a string literal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Piece {
    Code(String),
    Str(String),
}

/// Split Rust source into code and string-literal pieces. Comments are dropped, character
/// literals are replaced by a space, and simple escapes in string literals are decoded.
pub fn lex_rust(text: &str) -> Vec<Piece> {
    let c: Vec<char> = text.chars().collect();
    let mut out = Vec::new();
    let mut code = String::new();
    let mut i = 0;
    let flush = |code: &mut String, out: &mut Vec<Piece>| {
        if !code.is_empty() {
            out.push(Piece::Code(std::mem::take(code)));
        }
    };
    while i < c.len() {
        let ch = c[i];
        let next = c.get(i + 1).copied();
        if ch == '/' && next == Some('/') {
            while i < c.len() && c[i] != '\n' {
                i += 1;
            }
        } else if ch == '/' && next == Some('*') {
            let mut depth = 1;
            i += 2;
            while i < c.len() && depth > 0 {
                if c[i] == '/' && c.get(i + 1) == Some(&'*') {
                    depth += 1;
                    i += 2;
                } else if c[i] == '*' && c.get(i + 1) == Some(&'/') {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            code.push(' ');
        } else if ch == 'r' && matches!(next, Some('"') | Some('#')) && !prev_is_ident(&code) {
            let mut j = i + 1;
            while c.get(j) == Some(&'#') {
                j += 1;
            }
            if c.get(j) != Some(&'"') {
                code.push(ch);
                i += 1;
                continue;
            }
            let hashes = j - i - 1;
            let mut k = j + 1;
            let mut s = String::new();
            loop {
                match c.get(k) {
                    None => break,
                    Some('"') if (1..=hashes).all(|h| c.get(k + h) == Some(&'#')) => {
                        k += hashes + 1;
                        break;
                    }
                    Some(x) => {
                        s.push(*x);
                        k += 1;
                    }
                }
            }
            flush(&mut code, &mut out);
            out.push(Piece::Str(s));
            i = k;
        } else if ch == '"' {
            let mut s = String::new();
            i += 1;
            while i < c.len() && c[i] != '"' {
                if c[i] == '\\' {
                    match c.get(i + 1) {
                        Some('n') => s.push('\n'),
                        Some('t') => s.push('\t'),
                        Some('r') => s.push('\r'),
                        Some('0') => s.push('\0'),
                        Some('\n') => {
                            // line continuation: skip the newline and leading white space
                            i += 2;
                            while i < c.len() && c[i].is_whitespace() {
                                i += 1;
                            }
                            continue;
                        }
                        Some(x) => s.push(*x),
                        None => {}
                    }
                    i += 2;
                } else {
                    s.push(c[i]);
                    i += 1;
                }
            }
            i += 1;
            flush(&mut code, &mut out);
            out.push(Piece::Str(s));
        } else if ch == '\'' {
            // a character literal ('x', '\n', '\u{1F600}') or a lifetime ('a)
            if next == Some('\\') {
                let mut k = i + 2;
                while k < c.len() && c[k] != '\'' {
                    k += 1;
                }
                i = k + 1;
                code.push(' ');
            } else if c.get(i + 2) == Some(&'\'') {
                i += 3;
                code.push(' ');
            } else {
                code.push(ch);
                i += 1;
            }
        } else {
            code.push(ch);
            i += 1;
        }
    }
    flush(&mut code, &mut out);
    out
}

fn prev_is_ident(code: &str) -> bool {
    code.chars().next_back().map_or(false, |c| c.is_alphanumeric() || c == '_')
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Tok {
    Ident(String),
    Sep,   // ::
    Open,  // {
    Close, // }
    Comma,
    Semi,
    Other,
}

fn tokens(code: &str) -> Vec<Tok> {
    let c: Vec<char> = code.chars().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < c.len() {
        let ch = c[i];
        if ch.is_alphabetic() || ch == '_' {
            let s = i;
            while i < c.len() && (c[i].is_alphanumeric() || c[i] == '_') {
                i += 1;
            }
            out.push(Tok::Ident(c[s..i].iter().collect()));
            continue;
        }
        if ch == ':' && c.get(i + 1) == Some(&':') {
            out.push(Tok::Sep);
            i += 2;
            continue;
        }
        if !ch.is_whitespace() {
            out.push(match ch {
                '{' => Tok::Open,
                '}' => Tok::Close,
                ',' => Tok::Comma,
                ';' => Tok::Semi,
                _ => Tok::Other,
            });
        }
        i += 1;
    }
    out
}

/// The module paths written after `head::` in `toks`: `head::a::b` gives `[a, b]`, and
/// `head::{a, b::c}` gives `[a]` and `[b, c]` (nested groups are read one level deep).
fn paths_after(toks: &[Tok], head: &str) -> Vec<Vec<String>> {
    fn run(toks: &[Tok], mut i: usize) -> (Vec<String>, usize) {
        let mut segs = Vec::new();
        while let Some(Tok::Ident(s)) = toks.get(i) {
            segs.push(s.clone());
            if toks.get(i + 1) == Some(&Tok::Sep) {
                i += 2;
            } else {
                i += 1;
                break;
            }
        }
        (segs, i)
    }
    let mut out = Vec::new();
    for i in 0..toks.len() {
        let at_head = toks[i] == Tok::Ident(head.to_string())
            && toks.get(i + 1) == Some(&Tok::Sep)
            && (i == 0 || toks[i - 1] != Tok::Sep);
        if !at_head {
            continue;
        }
        if toks.get(i + 2) == Some(&Tok::Open) {
            let (mut j, mut depth, mut item_start) = (i + 3, 1, true);
            while j < toks.len() && depth > 0 {
                match &toks[j] {
                    Tok::Open => depth += 1,
                    Tok::Close => depth -= 1,
                    Tok::Comma if depth == 1 => item_start = true,
                    Tok::Ident(_) if depth == 1 && item_start => {
                        let (segs, _) = run(toks, j);
                        out.push(segs);
                        item_start = false;
                    }
                    _ => {}
                }
                j += 1;
            }
        } else {
            let (segs, _) = run(toks, i + 2);
            if !segs.is_empty() {
                out.push(segs);
            }
        }
    }
    out
}

/// Names declared by `mod name;` (declarations with a body are not returned).
fn mod_declarations(toks: &[Tok]) -> Vec<String> {
    let mut out = Vec::new();
    for w in toks.windows(3) {
        if let [Tok::Ident(k), Tok::Ident(name), Tok::Semi] = w {
            if k == "mod" {
                out.push(name.clone());
            }
        }
    }
    out
}

// ---------------------------------------------------------------- the repository

fn posix(p: &Path) -> String {
    p.to_string_lossy().replace('\\', "/")
}

/// Normalise `a/./b/../c` without touching the file system; `None` when it leaves the root.
fn normalise(path: &str) -> Option<String> {
    let mut parts: Vec<&str> = Vec::new();
    for part in path.split('/') {
        match part {
            "" | "." => {}
            ".." => {
                parts.pop()?;
            }
            p => parts.push(p),
        }
    }
    Some(parts.join("/"))
}

fn parent(rel: &str) -> &str {
    rel.rfind('/').map_or("", |i| &rel[..i])
}

fn join(dir: &str, name: &str) -> String {
    if dir.is_empty() {
        name.to_string()
    } else {
        format!("{dir}/{name}")
    }
}

/// A repository path as the selector names it: forward slashes, no leading `./`, first
/// component one of [`REPO_DIRS`] (or a lake input); `None` otherwise.
pub fn norm(path: &str) -> Option<String> {
    let mut p = path.replace('\\', "/").trim().trim_start_matches(['.', '/']).to_string();
    while p.contains("//") {
        p = p.replace("//", "/");
    }
    let first = p.split('/').next().unwrap_or("");
    if p.is_empty() || (!REPO_DIRS.contains(&first) && !LAKE_INPUTS.contains(&p.as_str())) {
        return None;
    }
    Some(p.trim_end_matches('/').to_string())
}

/// A path dependency of a crate: the identifier used in source and the crate directory.
#[derive(Clone, Debug)]
struct CrateInfo {
    dir: String,
    name: String,
    path_deps: Vec<(String, String)>,
}

/// The repository as the selector reads it, with caches.
pub struct Repo {
    pub root: PathBuf,
    crates: BTreeMap<String, Option<CrateInfo>>,
    rs_cache: BTreeMap<String, BTreeSet<String>>,
    modules_only: bool,
}

impl Repo {
    pub fn new(root: &Path) -> Repo {
        Repo { root: root.to_path_buf(), crates: BTreeMap::new(), rs_cache: BTreeMap::new(), modules_only: false }
    }

    /// A reader whose [`Repo::rs_dependencies`] returns only the Rust module files a file
    /// references (no manifests, no paths named by string literals).
    pub fn modules_only(root: &Path) -> Repo {
        Repo { modules_only: true, ..Repo::new(root) }
    }

    /// The Rust files reached from `rel` through module references, `rel` included; crate
    /// roots (`lib.rs` and `src/lib.rs`) are not entered.
    pub fn rs_module_closure(&mut self, rel: &str) -> BTreeSet<String> {
        let enter = |f: &str| f.ends_with(".rs") && !f.ends_with("/lib.rs");
        let all = closure(&BTreeSet::from([rel.to_string()]), |f| if enter(f) { self.rs_dependencies(f) } else { BTreeSet::new() });
        all.into_iter().filter(|f| enter(f)).collect()
    }

    pub fn read(&self, rel: &str) -> String {
        std::fs::read(self.root.join(rel)).map(|b| String::from_utf8_lossy(&b).into_owned()).unwrap_or_default()
    }

    fn is_file(&self, rel: &str) -> bool {
        self.root.join(rel).is_file()
    }

    fn is_dir(&self, rel: &str) -> bool {
        self.root.join(rel).is_dir()
    }

    fn walk(&self, rel_dir: &str, suffix: &str, recursive: bool) -> Vec<String> {
        let mut out = Vec::new();
        let mut stack = vec![rel_dir.to_string()];
        while let Some(dir) = stack.pop() {
            let Ok(entries) = std::fs::read_dir(self.root.join(&dir)) else { continue };
            for e in entries.flatten() {
                let name = e.file_name().to_string_lossy().into_owned();
                let rel = join(&dir, &name);
                let is_dir = e.file_type().map_or(false, |t| t.is_dir());
                if is_dir && recursive && name != ".lake" && name != "target" {
                    stack.push(rel);
                } else if !is_dir && name.ends_with(suffix) {
                    out.push(rel);
                }
            }
        }
        out.sort();
        out
    }

    /// The crate (nearest ancestor directory with a Cargo.toml) that owns a file.
    fn crate_of(&mut self, rel: &str) -> Option<CrateInfo> {
        let mut dir = parent(rel).to_string();
        loop {
            if !self.crates.contains_key(&dir) {
                let info = self.read_crate(&dir);
                self.crates.insert(dir.clone(), info);
            }
            if let Some(Some(info)) = self.crates.get(&dir) {
                return Some(info.clone());
            }
            if dir.is_empty() {
                return None;
            }
            dir = parent(&dir).to_string();
        }
    }

    fn read_crate(&self, dir: &str) -> Option<CrateInfo> {
        let manifest = join(dir, "Cargo.toml");
        if !self.is_file(&manifest) {
            return None;
        }
        let (mut name, mut path_deps, mut section) = (String::new(), Vec::new(), String::new());
        for line in self.read(&manifest).lines() {
            let line = line.trim();
            if line.starts_with('[') {
                section = line.trim_matches(['[', ']']).to_string();
                continue;
            }
            let Some((key, value)) = line.split_once('=') else { continue };
            let (key, value) = (key.trim(), value.trim());
            if section == "package" && key == "name" {
                name = value.trim_matches('"').replace('-', "_");
            } else if section.ends_with("dependencies") {
                if let Some(i) = value.find("path") {
                    let after = value[i + 4..].trim_start().trim_start_matches('=').trim_start();
                    if let Some(p) = after.strip_prefix('"').and_then(|s| s.split('"').next()) {
                        if let Some(dep_dir) = normalise(&join(dir, p)) {
                            path_deps.push((key.replace('-', "_"), dep_dir));
                        }
                    }
                }
            }
        }
        Some(CrateInfo { dir: dir.to_string(), name, path_deps })
    }

    fn module_file(&self, base: &str, name: &str) -> Option<String> {
        [join(base, &format!("{name}.rs")), join(base, &format!("{name}/mod.rs"))].into_iter().find(|c| self.is_file(c))
    }

    /// Module files named by the path `segs` under the module directory `base`.
    fn follow(&self, base: &str, segs: &[String], deps: &mut BTreeSet<String>) -> bool {
        let mut base = base.to_string();
        let mut any = false;
        for seg in segs {
            match self.module_file(&base, seg) {
                Some(f) => {
                    deps.insert(f);
                    any = true;
                    base = join(&base, seg);
                }
                None => break,
            }
        }
        any
    }

    /// Repository files a Rust file depends on, by static reading (one step).
    pub fn rs_dependencies(&mut self, rel: &str) -> BTreeSet<String> {
        if let Some(d) = self.rs_cache.get(rel) {
            return d.clone();
        }
        let pieces = lex_rust(&self.read(rel));
        let code: String = pieces.iter().map(|p| if let Piece::Code(c) = p { c.as_str() } else { " \"\" " }).collect();
        let toks = tokens(&code);
        let mut deps = BTreeSet::new();
        let here = parent(rel).to_string();
        let info = self.crate_of(rel);

        if let Some(info) = &info {
            let src = info.dir.clone();
            for extra in ["Cargo.toml", "Cargo.lock"] {
                let f = join(&info.dir, extra);
                if self.is_file(&f) {
                    deps.insert(f);
                }
            }
            let file_name = rel.rsplit('/').next().unwrap_or("");
            let stem = file_name.trim_end_matches(".rs");
            let in_lib = rel.starts_with(&format!("{src}/"))
                && !rel.starts_with(&format!("{src}/bin/"))
                && !rel.starts_with(&format!("{}/tests/", info.dir));
            let is_root = in_lib && here == src && (file_name == "lib.rs" || file_name == "main.rs");
            // the directory holding this module's children, and the one holding its siblings
            let children = if file_name == "mod.rs" || is_root { here.clone() } else { join(&here, stem) };
            let siblings = if file_name == "mod.rs" { parent(&here).to_string() } else { here.clone() };
            if in_lib {
                for segs in paths_after(&toks, "crate") {
                    self.follow(&src, &segs, &mut deps);
                }
                for segs in paths_after(&toks, "super") {
                    self.follow(&siblings, &segs, &mut deps);
                }
                for segs in paths_after(&toks, "self") {
                    self.follow(&children, &segs, &mut deps);
                }
            } else if !info.name.is_empty() {
                let lib = join(&src, "lib.rs");
                let mut used = false;
                for segs in paths_after(&toks, &info.name) {
                    used = true;
                    self.follow(&src, &segs, &mut deps);
                }
                if used && self.is_file(&lib) {
                    deps.insert(lib);
                }
            }
            if !(is_root && file_name == "lib.rs") {
                for name in mod_declarations(&toks) {
                    if let Some(f) = self.module_file(&children, &name).or_else(|| self.module_file(&here, &name)) {
                        deps.insert(f);
                    }
                }
            }
            for (ident, dep_dir) in &info.path_deps {
                let paths = paths_after(&toks, ident);
                if paths.is_empty() {
                    continue;
                }
                let dep_src = dep_dir.clone();
                let manifest = join(dep_dir, "Cargo.toml");
                if self.is_file(&manifest) {
                    deps.insert(manifest);
                }
                for segs in paths {
                    if !self.follow(&dep_src, &segs, &mut deps) && self.is_dir(&dep_src) {
                        deps.insert(format!("{dep_src}/"));
                    }
                }
            }
        }

        if self.modules_only {
            deps.retain(|d| d.ends_with(".rs") && d != rel);
            self.rs_cache.insert(rel.to_string(), deps.clone());
            return deps;
        }

        // paths named by string literals, alone or as .join("a").join("b") chains
        let mut named: Vec<(String, bool)> = Vec::new(); // (text, relative to this file)
        let mut chain: Option<String> = None;
        for (i, piece) in pieces.iter().enumerate() {
            match piece {
                Piece::Str(s) => {
                    let before = if i > 0 { if let Piece::Code(c) = &pieces[i - 1] { c.trim_end() } else { "" } } else { "" };
                    let relative = ["include_str!(", "include_bytes!(", "include!("].iter().any(|m| before.ends_with(m))
                        || before.trim_end_matches(' ').ends_with("path =")
                        || s.starts_with("..")
                        || s.starts_with(".");
                    named.push((s.clone(), relative));
                    chain = Some(match (&chain, before.replace(char::is_whitespace, "").ends_with(").join(")) {
                        (Some(prev), true) => {
                            let joined = format!("{prev}/{s}");
                            named.push((joined.clone(), false));
                            joined
                        }
                        _ => s.clone(),
                    });
                }
                Piece::Code(_) => {}
            }
        }
        let crate_dir = info.as_ref().map(|i| i.dir.clone());
        for (text, relative) in named {
            if text.len() > 300 || text.contains('\n') {
                continue;
            }
            let mut candidates = Vec::new();
            if relative {
                candidates.extend(normalise(&join(&here, &text.replace('\\', "/"))));
            }
            candidates.extend(norm(&text));
            if let Some(dir) = &crate_dir {
                let t = text.replace('\\', "/");
                if !t.is_empty() && !t.starts_with('/') && !t.starts_with('.') && t.contains('/') {
                    candidates.extend(normalise(&join(dir, &t)));
                }
            }
            for p in candidates {
                let known = REPO_DIRS.contains(&p.split('/').next().unwrap_or("")) || LAKE_INPUTS.contains(&p.as_str());
                if p.is_empty() || !known {
                    continue;
                }
                if self.is_dir(&p) {
                    if !REPO_DIRS.contains(&p.as_str()) && !BASE_DIRS.contains(&p.as_str()) {
                        deps.insert(format!("{p}/"));
                    }
                } else if self.is_file(&p) {
                    deps.insert(p);
                }
            }
        }
        deps.remove(rel);
        self.rs_cache.insert(rel.to_string(), deps.clone());
        deps
    }

    /// Lean file -> repository Lean files it imports.
    pub fn lean_graph(&self) -> BTreeMap<String, BTreeSet<String>> {
        let files = self.walk("lean4", ".lean", true);
        let module = |f: &str| f["lean4/".len()..f.len() - ".lean".len()].replace('/', ".");
        let by_module: BTreeMap<String, String> = files.iter().map(|f| (module(f), f.clone())).collect();
        files
            .iter()
            .map(|f| {
                let imports = lean_imports(&self.read(f)).into_iter().filter_map(|m| by_module.get(&m).cloned()).collect();
                (f.clone(), imports)
            })
            .collect()
    }

    pub fn declared_deps(&self) -> BTreeMap<String, Vec<String>> {
        let text = self.read("anomalon/omega_engine/operations/operations/cicd/local_ci/declared_deps.json");
        let data: serde_json::Value = serde_json::from_str(&text).unwrap_or(serde_json::Value::Null);
        data.as_object()
            .into_iter()
            .flatten()
            .filter(|(k, _)| !k.starts_with('_'))
            .map(|(k, v)| (k.clone(), v.as_array().into_iter().flatten().filter_map(|x| x.as_str().map(str::to_string)).collect()))
            .collect()
    }
}

pub fn closure(start: &BTreeSet<String>, mut edges: impl FnMut(&str) -> BTreeSet<String>) -> BTreeSet<String> {
    let mut seen = start.clone();
    let mut stack: Vec<String> = start.iter().cloned().collect();
    while let Some(f) = stack.pop() {
        for next in edges(&f) {
            if seen.insert(next.clone()) {
                stack.push(next);
            }
        }
    }
    seen
}

/// Watched files plus watched directory prefixes for one check.
#[derive(Clone, Debug, Default)]
pub struct Watch {
    pub files: BTreeSet<String>,
    pub dirs: BTreeSet<String>,
}

impl Watch {
    pub fn meets(&self, reach: &BTreeSet<String>) -> Vec<String> {
        reach.iter().filter(|f| self.files.contains(*f) || self.dirs.iter().any(|d| f.starts_with(d.as_str()))).cloned().collect()
    }
}

pub fn watch_set(repo: &mut Repo, rel: &str, lean: &BTreeMap<String, BTreeSet<String>>, declared: &BTreeMap<String, Vec<String>>) -> Watch {
    let mut start = BTreeSet::from([rel.to_string()]);
    start.extend(declared.get(rel).cloned().unwrap_or_default());
    let all = closure(&start, |f| {
        if f.ends_with('/') {
            BTreeSet::new()
        } else if f.ends_with(".lean") {
            lean.get(f).cloned().unwrap_or_default()
        } else if f.ends_with(".rs") {
            repo.rs_dependencies(f)
        } else {
            BTreeSet::new()
        }
    });
    let mut w = Watch::default();
    for f in all {
        if f.ends_with('/') {
            w.dirs.insert(f);
        } else {
            w.files.insert(f);
        }
    }
    w
}

/// (environment keys the code reads, whether it launches lake or lean), from code, not from
/// comments: keys are the literals of `var("KEY")` / `var_os("KEY")` calls; a launch is
/// `Command::new("lake")` / `Command::new("lean")` or an array or call argument list that
/// begins with one of those two literals.
pub fn lean_usage(text: &str) -> (BTreeSet<String>, bool) {
    let pieces = lex_rust(text);
    let mut keys = BTreeSet::new();
    let mut calls = false;
    for (i, piece) in pieces.iter().enumerate() {
        let Piece::Str(s) = piece else { continue };
        let before: String = match i.checked_sub(1).map(|j| &pieces[j]) {
            Some(Piece::Code(c)) => c.chars().filter(|c| !c.is_whitespace()).collect(),
            _ => String::new(),
        };
        if before.ends_with("var(") || before.ends_with("var_os(") {
            keys.insert(s.clone());
        }
        if (s == "lake" || s == "lean") && (before.ends_with("Command::new(") || before.ends_with('[') || before.ends_with("&[")) {
            calls = true;
        }
    }
    (keys, calls)
}

// ---------------------------------------------------------------- checks

#[derive(Clone, Debug, Default)]
pub struct Check {
    pub kind: String,
    pub cmd: Vec<String>,
    pub env: BTreeMap<String, String>,
    pub needs_lean: bool,
    /// For `cargo` checks: (prefix watched, prefix excluded).
    pub watch_prefix: Option<(String, String)>,
}

fn strings(parts: &[&str]) -> Vec<String> {
    parts.iter().map(|s| s.to_string()).collect()
}

/// Every check of the repository: per crate under `code/rust/src/checks`, each integration test
/// (`tests/*.rs`), each `check_*` binary and the binaries of [`EXTRA_CHECK_BINS`], and the
/// crate's own unit tests and a build of its binaries; and the kernel crate's tests in the debug and release profiles.
pub fn discover_checks(repo: &mut Repo) -> BTreeMap<String, Check> {
    let mut checks = BTreeMap::new();
    let mut crate_dirs: Vec<String> = Vec::new();
    if let Ok(entries) = std::fs::read_dir(repo.root.join(CHECK_CRATES_DIR)) {
        for e in entries.flatten() {
            let dir = join(CHECK_CRATES_DIR, &e.file_name().to_string_lossy());
            if repo.is_file(&join(&dir, "Cargo.toml")) {
                crate_dirs.push(dir);
            }
        }
    }
    crate_dirs.sort();
    for dir in &crate_dirs {
        let manifest = join(dir, "Cargo.toml");
        for rel in repo.walk(&join(dir, "tests"), ".rs", false) {
            let stem = rel.rsplit('/').next().unwrap_or("").trim_end_matches(".rs").to_string();
            let cmd = strings(&["cargo", "test", "--offline", "--manifest-path", &manifest, "--test", &stem, "--", "--nocapture"]);
            checks.insert(rel, Check { kind: "cargo-test".into(), cmd, ..Check::default() });
        }
        for rel in repo.walk(&join(dir, "bin"), ".rs", false) {
            let stem = rel.rsplit('/').next().unwrap_or("").trim_end_matches(".rs").to_string();
            if stem.starts_with("check_") || EXTRA_CHECK_BINS.contains(&stem.as_str()) {
                let cmd = strings(&["cargo", "run", "--offline", "--quiet", "--manifest-path", &manifest, "--bin", &stem]);
                checks.insert(rel, Check { kind: "cargo-bin".into(), cmd, ..Check::default() });
            }
        }
        if repo.is_file(&join(dir, "lib.rs")) {
            let cmd = strings(&["cargo", "test", "--offline", "--manifest-path", &manifest, "--lib"]);
            let prefix = Some((format!("{dir}/src/"), format!("{dir}/src/bin/")));
            checks.insert(format!("cargo:{dir}:lib"), Check { kind: "cargo".into(), cmd, watch_prefix: prefix, ..Check::default() });
        }
        if repo.is_dir(&join(dir, "bin")) {
            // a binary wrapper with no test of its own is at least compiled
            let cmd = strings(&["cargo", "build", "--offline", "--manifest-path", &manifest, "--bins"]);
            let prefix = Some((format!("{dir}/src/bin/"), String::from('\0')));
            checks.insert(format!("cargo:{dir}:bins"), Check { kind: "cargo".into(), cmd, watch_prefix: prefix, ..Check::default() });
        }
    }
    if repo.is_file("code/rust/Cargo.toml") {
        for (profile, extra) in [("debug", None), ("release", Some("--release"))] {
            let mut cmd = strings(&["cargo", "test"]);
            cmd.extend(extra.map(str::to_string));
            cmd.extend(strings(&["--manifest-path", "code/rust/Cargo.toml"]));
            let prefix = Some(("code/rust".to_string(), format!("{CHECK_CRATES_DIR}/")));
            checks.insert(format!("cargo:code/rust:{profile}"), Check { kind: "cargo".into(), cmd, watch_prefix: prefix, ..Check::default() });
        }
    }
    let rels: Vec<String> = checks.iter().filter(|(_, c)| c.kind != "cargo").map(|(k, _)| k.clone()).collect();
    for rel in rels {
        // the check file and the Rust files of its own crate that it reaches
        let own = repo.crate_of(&rel).map(|c| format!("{}/", c.dir)).unwrap_or_default();
        let start = BTreeSet::from([rel.clone()]);
        let files = closure(&start, |f| {
            if f.ends_with(".rs") && f.starts_with(&own) && !f.ends_with("/src/lib.rs") {
                repo.rs_dependencies(f)
            } else {
                BTreeSet::new()
            }
        });
        let (mut keys, mut calls) = (BTreeSet::new(), false);
        for f in files.iter().filter(|f| f.ends_with(".rs") && f.starts_with(&own) && !f.ends_with("/src/lib.rs")) {
            let (k, c) = lean_usage(&repo.read(f));
            keys.extend(k);
            calls |= c;
        }
        let check = checks.get_mut(&rel).expect("check listed above");
        check.needs_lean = calls || LEAN_ENV_MARKERS.iter().any(|m| keys.contains(*m));
        if keys.contains("OMEGA_TEST_LEAN_MUTATIONS") {
            check.env.insert("OMEGA_TEST_LEAN_MUTATIONS".into(), "1".into());
        }
    }
    checks
}

// ---------------------------------------------------------------- selection

fn git(root: &Path, args: &[&str]) -> Result<String, String> {
    let out = Command::new("git").args(args).current_dir(root).output().map_err(|e| format!("git: {e}"))?;
    if !out.status.success() {
        return Err(format!("git {} failed: {}", args.join(" "), String::from_utf8_lossy(&out.stderr).trim()));
    }
    Ok(String::from_utf8_lossy(&out.stdout).into_owned())
}

pub fn changed_files(root: &Path, base: &str, head: &str, worktree: bool) -> Result<Vec<String>, String> {
    let mut out: BTreeSet<String> = git(root, &["diff", "--name-only", "-z", &format!("{base}...{head}")])?.split('\0').map(str::to_string).collect();
    if worktree {
        out.extend(git(root, &["diff", "--name-only", "-z", "HEAD"])?.split('\0').map(str::to_string));
        out.extend(git(root, &["ls-files", "--others", "--exclude-standard", "-z"])?.split('\0').map(str::to_string));
    }
    out.remove("");
    Ok(out.into_iter().collect())
}

/// Shell-style match of the whole of `name` against `pattern`: `*` any run of characters
/// (including `/`), `?` one character, `[abc]` / `[a-z]` / `[!abc]` one of a set.
pub fn fnmatchcase(name: &str, pattern: &str) -> bool {
    fn go(n: &[char], p: &[char]) -> bool {
        match p.first() {
            None => n.is_empty(),
            Some('*') => (0..=n.len()).any(|k| go(&n[k..], &p[1..])),
            Some('?') => !n.is_empty() && go(&n[1..], &p[1..]),
            Some('[') => {
                let close = p.iter().skip(2).position(|c| *c == ']').map(|i| i + 2);
                let (Some(close), Some(ch)) = (close, n.first()) else {
                    return close.is_none() && n.first() == Some(&'[') && go(&n[1..], &p[1..]);
                };
                let mut set = &p[1..close];
                let negate = set.first() == Some(&'!');
                if negate {
                    set = &set[1..];
                }
                let mut hit = false;
                let mut i = 0;
                while i < set.len() {
                    if i + 2 < set.len() && set[i + 1] == '-' {
                        hit |= set[i] <= *ch && *ch <= set[i + 2];
                        i += 3;
                    } else {
                        hit |= set[i] == *ch;
                        i += 1;
                    }
                }
                hit != negate && go(&n[1..], &p[close + 1..])
            }
            Some(c) => n.first() == Some(c) && go(&n[1..], &p[1..]),
        }
    }
    go(&name.chars().collect::<Vec<_>>(), &pattern.chars().collect::<Vec<_>>())
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PlanItem {
    pub check: String,
    pub kind: String,
    pub cmd: Vec<String>,
    pub env: BTreeMap<String, String>,
    pub toolchain: String,
    pub why: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Selection {
    pub changed: Vec<String>,
    pub lean_build_targets: Vec<String>,
    pub plan: Vec<PlanItem>,
    pub unwatched_code_or_data: Vec<String>,
    pub waived: Vec<String>,
    pub unwatched_prose: Vec<String>,
    pub complete: bool,
}

impl Selection {
    /// The plan as JSON, keys in the order the Python selector wrote them.
    pub fn to_json(&self) -> J {
        let plan: Vec<J> = self
            .plan
            .iter()
            .map(|p| {
                obj(vec![
                    ("check", J::from(&p.check)),
                    ("kind", J::from(&p.kind)),
                    ("cmd", J::from(p.cmd.clone())),
                    ("env", J::Obj(p.env.iter().map(|(k, v)| (k.clone(), J::from(v))).collect())),
                    ("toolchain", J::from(&p.toolchain)),
                    ("why", J::from(p.why.clone())),
                ])
            })
            .collect();
        obj(vec![
            ("changed", J::from(self.changed.clone())),
            ("lean_build_targets", J::from(self.lean_build_targets.clone())),
            ("plan", J::Arr(plan)),
            ("unwatched_code_or_data", J::from(self.unwatched_code_or_data.clone())),
            ("waived", J::from(self.waived.clone())),
            ("unwatched_prose", J::from(self.unwatched_prose.clone())),
            ("complete", J::from(self.complete)),
        ])
    }
}

fn is_prose(f: &str) -> bool {
    let lower = f.to_lowercase();
    PROSE_SUFFIXES.iter().any(|s| lower.ends_with(s))
}

pub fn select(root: &Path, changed: &[String], run_all: bool, waive: &[String]) -> Selection {
    let mut repo = Repo::new(root);
    let lean = repo.lean_graph();
    let mut rev: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (f, deps) in &lean {
        for d in deps {
            rev.entry(d.clone()).or_default().insert(f.clone());
        }
    }
    let changed_set: BTreeSet<String> = changed.iter().cloned().collect();
    let changed_lean: BTreeSet<String> = changed_set.iter().filter(|f| lean.contains_key(*f)).cloned().collect();
    let mut reach = closure(&changed_lean, |f| rev.get(f).cloned().unwrap_or_default());
    reach.extend(changed_set.iter().cloned());

    let checks = discover_checks(&mut repo);
    let declared = repo.declared_deps();
    let always = format!("/src/bin/{ALWAYS_BIN}.rs");
    let mut why: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut watched_any: BTreeSet<String> = BTreeSet::new();

    for (c, info) in &checks {
        if run_all {
            why.entry(c.clone()).or_default().insert("-All".into());
            continue;
        }
        if c.ends_with(&always) {
            why.entry(c.clone()).or_default().insert("always (structural DAG gate)".into());
        }
        let hit: Vec<String> = match &info.watch_prefix {
            Some((prefix, except)) => changed_set.iter().filter(|f| f.starts_with(prefix.as_str()) && !f.starts_with(except.as_str())).cloned().collect(),
            None => watch_set(&mut repo, c, &lean, &declared).meets(&reach),
        };
        watched_any.extend(hit.iter().filter(|f| changed_set.contains(*f)).cloned());
        for f in hit.iter().take(3) {
            let reason = if changed_set.contains(f) { format!("watches {f}") } else { format!("watches {f} (imports a changed Lean file)") };
            why.entry(c.clone()).or_default().insert(reason);
        }
        if hit.len() > 3 {
            why.entry(c.clone()).or_default().insert(format!("... and {} more watched files", hit.len() - 3));
        }
    }

    let dag: serde_json::Value = serde_json::from_str(&repo.read("dag/derivation_dag.json")).unwrap_or(serde_json::Value::Null);
    for node in dag["nodes"].as_array().into_iter().flatten() {
        let a = &node["artifacts"];
        let touched: Vec<&str> = [&a["lean_file"], &a["receipt_json"], &node["rust_module"]]
            .into_iter()
            .filter_map(|x| x.as_str())
            .filter(|x| !x.is_empty() && reach.contains(*x))
            .collect();
        if touched.is_empty() || run_all {
            continue;
        }
        watched_any.extend(touched.iter().filter(|f| changed_set.contains(**f)).map(|f| f.to_string()));
        for chk in a[CHECKS_KEY].as_array().into_iter().flatten().filter_map(|x| x.as_str()) {
            if checks.contains_key(chk) {
                why.entry(chk.to_string()).or_default().insert(format!("DAG {} -> {}", node["id"].as_str().unwrap_or(""), touched[0]));
            }
        }
    }

    let lean_targets: Vec<String> = reach
        .iter()
        .filter(|f| lean.contains_key(*f))
        .map(|f| f["lean4/".len()..f.len() - ".lean".len()].replace('/', "."))
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let mut plan: Vec<PlanItem> = why
        .iter()
        .map(|(c, reasons)| {
            let info = &checks[c];
            let toolchain = if info.kind != "cargo" && info.needs_lean { "lean" } else { "rust" };
            PlanItem { check: c.clone(), kind: info.kind.clone(), cmd: info.cmd.clone(), env: info.env.clone(), toolchain: toolchain.into(), why: reasons.iter().cloned().collect() }
        })
        .collect();

    let lake_inputs: Vec<String> = changed_set.iter().filter(|f| LAKE_INPUTS.contains(&f.as_str())).cloned().collect();
    if run_all || !lean_targets.is_empty() || !lake_inputs.is_empty() || plan.iter().any(|p| p.toolchain == "lean") {
        // Incremental: the .lake cache keeps untouched modules compiled.
        let mut reasons = Vec::new();
        if !lean_targets.is_empty() {
            reasons.push(format!("rebuild {} changed/dependent modules", lean_targets.len()));
        }
        reasons.extend(lake_inputs.iter().map(|f| format!("watches {f}")));
        if reasons.is_empty() {
            reasons.push("selected Lean checks need compiled modules".into());
        }
        plan.insert(0, PlanItem { check: "lake:build".into(), kind: "lake".into(), cmd: strings(&["lake", "build"]), env: BTreeMap::new(), toolchain: "lean".into(), why: reasons });
        watched_any.extend(lake_inputs);
    }

    let unwatched: Vec<&String> = changed_set.iter().filter(|f| !watched_any.contains(*f)).collect();
    let prose: Vec<String> = unwatched.iter().filter(|f| is_prose(f)).map(|f| f.to_string()).collect();
    let code: Vec<String> = unwatched.iter().filter(|f| !is_prose(f)).map(|f| f.to_string()).collect();
    let waived: Vec<String> = code.iter().filter(|f| waive.iter().any(|g| fnmatchcase(f, g))).cloned().collect();
    let blocking: Vec<String> = code.iter().filter(|f| !waived.contains(f)).cloned().collect();
    Selection {
        changed: changed_set.into_iter().collect(),
        lean_build_targets: lean_targets,
        plan,
        complete: blocking.is_empty(),
        unwatched_code_or_data: blocking,
        waived,
        unwatched_prose: prose,
    }
}

const USAGE: &str = "usage: select_checks [--base REV] [--worktree] [--files [FILE ...]] [--all] [--waive [GLOB ...]] [--json]";

/// Command line of the former script; `args` excludes the program name. The repository is
/// `OMEGA_ROOT` when set. Exit codes: 0 (also for an incomplete plan, as before), 1 when
/// `git` fails, 2 usage error.
pub fn main(args: &[String]) -> i32 {
    let root = std::env::var("OMEGA_ROOT").ok().filter(|s| !s.is_empty()).map(PathBuf::from).unwrap_or_else(codex_check_common::repo_root);
    let (mut base, mut worktree, mut all, mut json) = ("origin/main".to_string(), false, false, false);
    let (mut files, mut waive): (Option<Vec<String>>, Vec<String>) = (None, Vec::new());
    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        i += 1;
        let list = |i: &mut usize| {
            let mut v = Vec::new();
            while *i < args.len() && !args[*i].starts_with("--") {
                v.push(args[*i].clone());
                *i += 1;
            }
            v
        };
        match a {
            "--base" if i < args.len() => {
                base = args[i].clone();
                i += 1;
            }
            "--worktree" => worktree = true,
            "--all" => all = true,
            "--json" => json = true,
            "--files" => files = Some(list(&mut i)),
            "--waive" => waive = list(&mut i),
            "-h" | "--help" => {
                println!("{USAGE}");
                return 0;
            }
            _ if a.starts_with("--base=") => base = a["--base=".len()..].to_string(),
            _ => {
                eprintln!("{USAGE}\nselect_checks: error: unrecognized arguments: {a}");
                return 2;
            }
        }
    }
    let changed = if all {
        Vec::new()
    } else if let Some(f) = files {
        f.iter().map(|p| posix(Path::new(p))).collect()
    } else {
        match changed_files(&root, &base, "HEAD", worktree) {
            Ok(c) => c,
            Err(e) => {
                eprintln!("select_checks: {e}");
                return 1;
            }
        }
    };
    let res = select(&root, &changed, all, &waive);
    if json {
        println!("{}", res.to_json().dumps(Style { sort_keys: false, indent: Some(1), ensure_ascii: true }));
        return 0;
    }
    println!("{} changed files -> {} checks, {} Lean modules reached", res.changed.len(), res.plan.len(), res.lean_build_targets.len());
    for p in &res.plan {
        println!("  [{:6}] {}", p.toolchain, p.check);
        for w in p.why.iter().take(4) {
            println!("           because {w}");
        }
    }
    for f in &res.unwatched_code_or_data {
        println!("UNWATCHED {f}");
    }
    for f in &res.waived {
        println!("WAIVED    {f}");
    }
    println!("{}", if res.complete { "plan complete" } else { "plan INCOMPLETE: unwatched changes above" });
    0
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lexer_separates_literals_comments_and_lifetimes() {
        let src = "// \"not/a/literal\"\nfn f<'a>(x: &'a str) -> char { let _ = r#\"raw \"q\" text\"#; /* \"c\" */ let p = \"a\\\"b\"; '\"' }";
        let lits: Vec<String> = lex_rust(src).into_iter().filter_map(|p| if let Piece::Str(s) = p { Some(s) } else { None }).collect();
        assert_eq!(lits, ["raw \"q\" text", "a\"b"]);
    }

    #[test]
    fn module_paths_are_read() {
        let toks = tokens("use crate::a::b; use crate::{c, d::e, f::{g}}; fn x() { other::crate::z(); crate::h::run() }");
        assert_eq!(
            paths_after(&toks, "crate"),
            vec![vec!["a", "b"], vec!["c"], vec!["d", "e"], vec!["f"], vec!["h", "run"]]
        );
        assert_eq!(mod_declarations(&tokens("mod a; pub mod b; mod c { }")), ["a", "b"]);
    }

    #[test]
    fn globs_and_names() {
        assert!(fnmatchcase("research/x/y.json", "research/*"));
        assert!(fnmatchcase("a/b.rs", "a/?.r[a-s]") && !fnmatchcase("a/b.rs", "a/?.r[!a-s]"));
        assert!(!fnmatchcase("a/b.rs", "A/*"));
        assert_eq!(norm("./docs//x.md"), Some("docs/x.md".into()));
        assert_eq!(norm("lakefile.toml"), Some("lakefile.toml".into()));
        assert_eq!(norm("lib.rs"), None);
    }

    #[test]
    fn lean_usage_reads_code_not_comments() {
        let (keys, calls) = lean_usage("// Command::new(\"lake\")\nfn f() { let _ = std::env::var(\"OMEGA_TEST_LEAN_MUTATIONS\"); }");
        assert!(keys.contains("OMEGA_TEST_LEAN_MUTATIONS") && !calls);
        assert!(lean_usage("fn f() { std::process::Command::new(\"lake\"); }").1);
        assert!(lean_usage("const C: &[&str] = &[\"lean\", \"--version\"];").1);
    }

    #[test]
    fn module_closure_excludes_flattened_library_roots_but_keeps_referenced_modules() {
        let root = codex_check_common::repo_root();
        let mut repo = Repo::modules_only(&root);
        let files = repo.rs_module_closure("code/rust/checks/checks_g07/tests/test_check_environment_axiom_census.rs");
        assert!(files.contains("code/rust/checks/checks_g07/check_environment_axiom_census.rs"));
        assert!(files.contains("code/rust/checks/checks_g07/pyjson.rs"));
        assert!(files.iter().all(|path| !path.ends_with("/lib.rs")), "{files:?}");
        assert!(!files.contains("code/rust/checks/checks_g09/lean_mutation.rs"), "{files:?}");
    }

    #[test]
    fn this_crate_is_read_as_expected() {
        let root = codex_check_common::repo_root();
        let mut repo = Repo::new(&root);
        let deps = repo.rs_dependencies("code/rust/checks/checks_g07/bin/select_checks.rs");
        assert!(deps.contains("code/rust/checks/checks_g07/select_checks.rs"), "{deps:?}");
        assert!(deps.contains("code/rust/checks/checks_g07/Cargo.toml"));
        let deps = repo.rs_dependencies("code/rust/checks/checks_g07/select_checks.rs");
        assert!(deps.contains("code/rust/checks/checks_g07/gated_execution.rs"), "{deps:?}");
        assert!(deps.contains("anomalon/omega_engine/operations/operations/cicd/local_ci/declared_deps.json"), "{deps:?}");
        assert!(deps.contains("code/rust/checks/common/Cargo.toml"), "{deps:?}");
    }

    #[test]
    fn a_changed_module_selects_its_binary_and_an_unknown_file_is_unwatched() {
        let root = codex_check_common::repo_root();
        let changed = vec!["code/rust/checks/checks_g07/check_leibnizian_graph.rs".to_string(), "dag/no_such_data_file.json".to_string()];
        let res = select(&root, &changed, false, &[]);
        assert!(res.plan.iter().any(|p| p.check == "code/rust/checks/checks_g07/bin/check_leibnizian_graph.rs"), "{:?}", res.plan);
        assert_eq!(res.unwatched_code_or_data, ["dag/no_such_data_file.json"]);
        assert!(!res.complete);
        let waived = select(&root, &changed, false, &["dag/no_such_*".to_string()]);
        assert!(waived.complete && waived.waived == ["dag/no_such_data_file.json"]);
    }
}
