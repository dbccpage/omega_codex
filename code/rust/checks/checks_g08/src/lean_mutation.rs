//! Shared harness for the Lean statement-mutation tests.
//!
//! A mutation test takes a Lean source of the repository, replaces one piece of text so that
//! a statement becomes false, compiles the copy in a temporary directory and requires the
//! compile to fail. The repository's own Lean files are never written.
//!
//! Gating: the compiles run only when `OMEGA_TEST_LEAN_MUTATIONS=1`. Without it a gated test
//! prints why it did nothing and returns; the test harness then reports it as passed, so a
//! green run without the variable says nothing about Lean. The checks that need no compiler
//! (each mutation site occurs exactly once in the source, label bookkeeping) always run.
//!
//! A failed compile shows that the mutant does not compile, not why. The individual tests
//! say what further evidence they ask for (error location, error kind, a refuting witness).

use codex_check_common::repo_root;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

pub const GATE: &str = "OMEGA_TEST_LEAN_MUTATIONS";

/// True when the real-Lean mutation tests are switched on; otherwise prints the reason.
pub fn enabled() -> bool {
    if std::env::var(GATE).as_deref() == Ok("1") {
        return true;
    }
    eprintln!("skipped: set {GATE}=1 to compile real Lean mutations");
    false
}

static COUNTER: AtomicUsize = AtomicUsize::new(0);

/// A fresh directory under the system temporary directory, removed when dropped.
pub struct TempDir(PathBuf);

impl TempDir {
    pub fn new(tag: &str) -> TempDir {
        let nanos = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
        let name = format!("omega_g08_{tag}_{}_{}_{nanos}", std::process::id(), COUNTER.fetch_add(1, Ordering::SeqCst));
        let path = std::env::temp_dir().join(name);
        std::fs::create_dir_all(&path).expect("create temporary directory");
        TempDir(path)
    }
    pub fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// How a mutant is compiled.
#[derive(Clone, Debug)]
pub enum Runner {
    /// `lean <file>` from the repository root, with LEAN_PATH set to this directory if given.
    Lean { lean_path: Option<PathBuf> },
    /// `lake env lean <file>` from the repository root.
    LakeEnv,
}

/// The library build the plain-`lean` tests point LEAN_PATH at.
pub fn library_build() -> PathBuf {
    repo_root().join(".lake/build/lib/lean")
}

#[derive(Clone, Debug)]
pub struct Config {
    /// Lean source, relative to the repository root.
    pub source: &'static str,
    /// The mutant is written as `<stem>Mutant.lean`.
    pub stem: &'static str,
    pub runner: Runner,
    /// Kill the compile after this many seconds; `None` waits without limit.
    pub timeout_secs: Option<u64>,
}

impl Config {
    pub fn lean(source: &'static str, stem: &'static str) -> Config {
        Config { source, stem, runner: Runner::Lean { lean_path: Some(library_build()) }, timeout_secs: None }
    }
    pub fn lean_core_only(source: &'static str, stem: &'static str) -> Config {
        Config { source, stem, runner: Runner::Lean { lean_path: None }, timeout_secs: None }
    }
    pub fn lake(source: &'static str, stem: &'static str, timeout_secs: Option<u64>) -> Config {
        Config { source, stem, runner: Runner::LakeEnv, timeout_secs }
    }
    pub fn original(&self) -> String {
        read_source(self.source)
    }
    pub fn compile(&self, text: &str) -> Option<Output> {
        compile(&self.runner, self.stem, text, self.timeout_secs)
    }
}

pub struct Output {
    /// Exit code; `None` when the process was ended by a signal.
    pub code: Option<i32>,
    /// Standard output followed by standard error.
    pub out: String,
}

impl Output {
    pub fn ok(&self) -> bool {
        self.code == Some(0)
    }
}

/// A repository text file with CRLF read as LF.
pub fn read_source(rel: &str) -> String {
    let path = repo_root().join(rel);
    let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    text.replace("\r\n", "\n")
}

/// Write `text` as `<stem>Mutant.lean` in a fresh temporary directory, compile it, remove the
/// directory. `None` when the compile ran past the timeout (the process is killed).
pub fn compile(runner: &Runner, stem: &str, text: &str, timeout_secs: Option<u64>) -> Option<Output> {
    let tmp = TempDir::new("lean");
    let path = tmp.path().join(format!("{stem}Mutant.lean"));
    std::fs::write(&path, text).expect("write mutant");
    let mut cmd = match runner {
        Runner::Lean { lean_path } => {
            let mut c = Command::new("lean");
            if let Some(p) = lean_path {
                c.env("LEAN_PATH", p);
            }
            c
        }
        Runner::LakeEnv => {
            let mut c = Command::new("lake");
            c.args(["env", "lean"]);
            c
        }
    };
    cmd.arg(&path).current_dir(repo_root());
    let captured = crate::proc::run_capture(&mut cmd, timeout_secs).unwrap_or_else(|e| panic!("{e}"));
    captured.map(|c| Output { code: c.code, out: c.stdout + &c.stderr })
}

/// Number of non-overlapping occurrences of `needle`.
pub fn count(haystack: &str, needle: &str) -> usize {
    haystack.matches(needle).count()
}

/// Replace the single occurrence of `old`; panics unless there is exactly one.
pub fn mutate(original: &str, label: &str, old: &str, new: &str) -> String {
    assert_eq!(count(original, old), 1, "{label}: the text to mutate must occur exactly once");
    original.replacen(old, new, 1)
}

/// Run `f` over the items on up to `workers` threads; results keep the order of the items.
pub fn parallel_map<T: Sync, R: Send>(items: &[T], workers: usize, f: impl Fn(&T) -> R + Sync) -> Vec<R> {
    let next = AtomicUsize::new(0);
    let slots: Vec<std::sync::Mutex<Option<R>>> = items.iter().map(|_| std::sync::Mutex::new(None)).collect();
    std::thread::scope(|scope| {
        for _ in 0..workers.max(1).min(items.len().max(1)) {
            scope.spawn(|| loop {
                let i = next.fetch_add(1, Ordering::SeqCst);
                if i >= items.len() {
                    break;
                }
                let r = f(&items[i]);
                *slots[i].lock().unwrap() = Some(r);
            });
        }
    });
    slots.into_iter().map(|s| s.into_inner().unwrap().expect("worker finished")).collect()
}

/// One compiler diagnostic position found in a line of output.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Located<'a> {
    pub line: usize,
    pub col: usize,
    /// The row text before the `:line:col:` position (normally the file path).
    pub before: &'a str,
    /// The row text after the severity word.
    pub after: &'a str,
    pub row: &'a str,
}

/// Every `:<line>:<col>: <word>` in the output, in order (`word` is "error" or "warning").
pub fn located<'a>(output: &'a str, word: &str) -> Vec<Located<'a>> {
    let mut found = Vec::new();
    for row in output.lines() {
        let bytes = row.as_bytes();
        let mut i = 0;
        while i < bytes.len() {
            if bytes[i] != b':' {
                i += 1;
                continue;
            }
            let digits = |from: usize| -> usize { bytes[from..].iter().take_while(|c| c.is_ascii_digit()).count() };
            let n1 = digits(i + 1);
            let j = i + 1 + n1;
            if n1 > 0 && bytes.get(j) == Some(&b':') {
                let n2 = digits(j + 1);
                let k = j + 1 + n2;
                if n2 > 0 && row[k..].starts_with(": ") && row[k + 2..].starts_with(word) {
                    found.push(Located {
                        line: row[i + 1..j].parse().unwrap_or(usize::MAX),
                        col: row[j + 1..k].parse().unwrap_or(usize::MAX),
                        before: &row[..i],
                        after: &row[k + 2 + word.len()..],
                        row,
                    });
                }
            }
            i += 1;
        }
    }
    found
}

/// Lines of the errors reported for the file `<stem>Mutant.lean`.
pub fn error_lines(output: &str, stem: &str) -> Vec<usize> {
    let marker = format!("{stem}Mutant.lean");
    located(output, "error").iter().filter(|l| l.before.ends_with(&marker)).map(|l| l.line).collect()
}

/// Lines of the "declaration uses sorry" warnings reported for `<stem>Mutant.lean`.
pub fn placeholder_lines(output: &str, stem: &str) -> Vec<usize> {
    let marker = format!("{stem}Mutant.lean");
    located(output, "warning")
        .iter()
        .filter(|l| l.before.ends_with(&marker))
        .filter(|l| {
            let Some(rest) = l.after.strip_prefix(": declaration uses ") else { return false };
            let Some(rest) = rest.strip_prefix(['`', '\'']) else { return false };
            let Some(rest) = rest.strip_prefix("sorry") else { return false };
            rest.starts_with(['`', '\''])
        })
        .map(|l| l.line)
        .collect()
}

/// If `row` opens with one of `keywords` followed by white space, the keyword and the text
/// after the white space.
pub fn header<'a>(row: &'a str, keywords: &[&'static str]) -> Option<(&'static str, &'a str)> {
    for kw in keywords {
        if let Some(rest) = row.strip_prefix(kw) {
            if rest.starts_with(char::is_whitespace) {
                return Some((kw, rest.trim_start()));
            }
        }
    }
    None
}

/// The first token of `rest`: up to white space, or also up to a character of `stops`.
pub fn first_token<'a>(rest: &'a str, stops: &[char]) -> &'a str {
    let end = rest.find(|c: char| c.is_whitespace() || stops.contains(&c)).unwrap_or(rest.len());
    &rest[..end]
}

/// Name of the last declaration header (a row opening with one of `keywords`) at or before
/// the 1-based `line`. The name is the token after the keyword and may be empty.
pub fn declaration_at(text: &str, line: usize, keywords: &[&'static str]) -> Option<String> {
    let mut name = None;
    for (k, row) in text.lines().enumerate() {
        if k + 1 > line {
            break;
        }
        if let Some((_, rest)) = header(row, keywords) {
            name = Some(first_token(rest, &[]).to_string());
        }
    }
    name
}

/// True when `word` occurs in `text` with no word character on either side.
pub fn has_word(text: &str, word: &str) -> bool {
    let is_word = |c: char| c.is_alphanumeric() || c == '_';
    text.match_indices(word).any(|(i, _)| {
        !text[..i].chars().next_back().is_some_and(is_word) && !text[i + word.len()..].chars().next().is_some_and(is_word)
    })
}

/// True when `text` holds `before`, then one or more word characters, then `after`.
pub fn has_with_word_between(text: &str, before: &str, after: &str) -> bool {
    text.match_indices(before).any(|(i, _)| {
        let rest = &text[i + before.len()..];
        let n = rest.chars().take_while(|c| c.is_alphanumeric() || *c == '_').map(char::len_utf8).sum::<usize>();
        n > 0 && rest[n..].starts_with(after)
    })
}

/// Each mutation site occurs exactly once in the unmutated source. Needs no compiler.
pub fn assert_sites_unique(source: &str, sites: &[(&str, &str)]) {
    let original = read_source(source);
    assert!(!sites.is_empty(), "no mutations declared for {source}");
    for (label, old) in sites {
        assert_eq!(count(&original, old), 1, "{label}: site occurs {} times in {source}", count(&original, old));
    }
}

/// The unmutated source compiles (the control: without it a broken build would reject every
/// mutant).
pub fn assert_original_compiles(cfg: &Config) {
    let result = cfg.compile(&cfg.original()).expect("compile of the original timed out");
    assert!(result.ok(), "{} does not compile:\n{}", cfg.source, result.out);
}

/// Every mutant fails to compile. `workers` compiles run at a time. The only evidence asked
/// for here is the failed compile.
pub fn assert_mutations_fail(cfg: &Config, mutations: &[(&str, &str, &str)], workers: usize) {
    let original = cfg.original();
    let texts: Vec<String> = mutations.iter().map(|(label, old, new)| mutate(&original, label, old, new)).collect();
    let results = parallel_map(&texts, workers, |t| cfg.compile(t));
    let mut failures = Vec::new();
    for ((label, _, _), result) in mutations.iter().zip(results) {
        match result {
            None => failures.push(format!("{label}: INCONCLUSIVE, the compile timed out")),
            Some(r) if r.ok() => failures.push(format!("{label} still compiles")),
            Some(_) => {}
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// For each witnessed mutant: append the witness block (header, one `example : False` with
/// the given term, the closing line) to the mutant and require that the compile fails, that
/// some error is located, and that every located error lies before the appended block. With
/// `reject_placeholder`, a `sorry` warning at or after the block also fails the test.
///
/// The mutated theorem enters the environment even though its proof fails, so the example
/// type-checks only if the mutated statement elaborates and the named instance refutes it.
pub fn assert_witnessed_false(
    cfg: &Config,
    mutations: &[(&str, &str, &str)],
    witnesses: &[(&str, &str)],
    witness_header: &str,
    closing_line: &str,
    reject_placeholder: bool,
) {
    let original = cfg.original();
    let mut failures = Vec::new();
    for (label, term) in witnesses {
        let (_, old, new) = mutations.iter().find(|(l, _, _)| l == label).unwrap_or_else(|| panic!("{label}: no such mutation"));
        let mutant = mutate(&original, label, old, new);
        let block_start = count(&mutant, "\n") + 2;
        let text = format!("{mutant}{witness_header}example : False :=\n  {term}\n{closing_line}\n");
        let result = cfg.compile(&text).expect("compile timed out");
        let lines = error_lines(&result.out, cfg.stem);
        if result.ok() {
            failures.push(format!("{label} still compiles"));
        } else if lines.is_empty() {
            failures.push(format!("{label}: no located error\n{}", result.out));
        } else if *lines.iter().max().unwrap() >= block_start {
            failures.push(format!(
                "{label}: the witness does not refute the mutated statement (inconclusive)\n{}",
                result.out
            ));
        } else if reject_placeholder && placeholder_lines(&result.out, cfg.stem).iter().any(|n| *n >= block_start) {
            failures.push(format!("{label}: the witness uses a placeholder\n{}", result.out));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// The refutations, inserted before `marker` in the unmutated module, compile with no error
/// and no `sorry`.
pub fn assert_refutations_compile(cfg: &Config, marker: &str, refutations: &[(&str, &str)]) {
    let original = cfg.original();
    assert_eq!(count(&original, marker), 1, "namespace end marker");
    let block = refutations.iter().map(|(_, text)| *text).collect::<Vec<_>>().join("\n");
    let result = cfg.compile(&original.replacen(marker, &format!("{block}\n{marker}"), 1)).expect("compile timed out");
    assert!(result.ok(), "{}", result.out);
    assert!(!result.out.contains("sorry"), "{}", result.out);
    assert_eq!(count(&result.out, "error"), 0, "{}", result.out);
}

/// `kind` is "decide" or "refute", and exactly the "refute" mutations have a refutation.
pub fn assert_refute_bookkeeping(mutations: &[(&str, &str, &str, &str, &str)], refutations: &[(&str, &str)]) {
    for (label, _, _, _, kind) in mutations {
        assert!(*kind == "decide" || *kind == "refute", "{label}: kind {kind}");
        assert_eq!(*kind == "refute", refutations.iter().any(|(l, _)| l == label), "{label}");
    }
    for (label, _) in refutations {
        assert!(mutations.iter().any(|(l, ..)| l == label), "{label}: refutation without a mutation");
    }
}

/// Every mutant (label, old, new, declaration, kind) fails to compile with its first located
/// error inside the named declaration; for kind "decide" that first error line must be a
/// `decide` failure ("`decide` proved that the proposition").
pub fn assert_fail_at_statement(cfg: &Config, mutations: &[(&str, &str, &str, &str, &str)], keywords: &[&'static str]) {
    let original = cfg.original();
    let texts: Vec<String> = mutations.iter().map(|(label, old, new, _, _)| mutate(&original, label, old, new)).collect();
    let results = parallel_map(&texts, 4, |t| cfg.compile(t));
    let mut failures = Vec::new();
    for (((label, _, _, decl, kind), result), text) in mutations.iter().zip(results).zip(&texts) {
        let Some(result) = result else {
            failures.push(format!("{label}: the compile timed out"));
            continue;
        };
        if result.ok() {
            failures.push(format!("{label} still compiles"));
            continue;
        }
        let errors = located(&result.out, "error");
        let Some(first) = errors.first() else {
            failures.push(format!("{label}: no located error"));
            continue;
        };
        let at = declaration_at(text, first.line, keywords);
        if at.as_deref() != Some(*decl) {
            failures.push(format!("{label}: first error in {at:?}, expected {decl}: {}", first.row));
        } else if *kind == "decide" && !first.row.contains("`decide` proved that the proposition") {
            failures.push(format!("{label}: first error is not a decide failure: {}", first.row));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

fn link_or_copy(from: &Path, to: &Path) {
    #[cfg(unix)]
    let linked = std::os::unix::fs::symlink(from, to).is_ok();
    #[cfg(windows)]
    let linked = std::os::windows::fs::symlink_file(from, to).is_ok();
    if !linked {
        // Symbolic links can need a privilege (Windows); a copy gives the same search root.
        std::fs::copy(from, to).unwrap_or_else(|e| panic!("{} -> {}: {e}", from.display(), to.display()));
    }
}

fn overlay_tree(tree: &Path, at: &Path, dest: &Path, replace: bool) {
    let rd = std::fs::read_dir(at).unwrap_or_else(|e| panic!("{}: {e}", at.display()));
    for item in rd {
        let path = item.expect("directory entry").path();
        let rel = path.strip_prefix(tree).unwrap();
        if path.is_dir() {
            std::fs::create_dir_all(dest.join(rel)).expect("create overlay directory");
            overlay_tree(tree, &path, dest, replace);
        } else {
            let link = dest.join(rel);
            if link.symlink_metadata().is_ok() {
                if !replace {
                    continue;
                }
                std::fs::remove_file(&link).expect("replace overlay entry");
            }
            link_or_copy(&path, &link);
        }
    }
}

/// Merge two `.olean` trees into one search root (Lean resolves a package directory from a
/// single LEAN_PATH entry). `base` is laid down first; on a clash `extra` replaces the base
/// file when `extra_wins`, and is left out otherwise.
pub fn overlay(base: &Path, extra: &Path, dest: &Path, extra_wins: bool) {
    std::fs::create_dir_all(dest).expect("create overlay root");
    overlay_tree(base, base, dest, false);
    overlay_tree(extra, extra, dest, extra_wins);
}

/// LEAN_PATH for the tests that honour `OMEGA_WAVE_OLEAN`: the library build, or an overlay
/// of the library build and that directory. The returned guard keeps the overlay alive.
pub fn lean_path_with_wave_overlay(extra_wins: bool) -> (PathBuf, Option<TempDir>) {
    match std::env::var("OMEGA_WAVE_OLEAN") {
        Ok(extra) if !extra.is_empty() => {
            let tmp = TempDir::new("olean");
            overlay(&library_build(), Path::new(&extra), tmp.path(), extra_wins);
            (tmp.path().to_path_buf(), Some(tmp))
        }
        _ => (library_build(), None),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn located_reads_line_column_and_message() {
        let out = "C:\\tmp\\XMutant.lean:12:4: error: omega could not prove the goal\nnote\n/t/XMutant.lean:3:0: warning: declaration uses 'sorry'\n";
        let errors = located(out, "error");
        assert_eq!(errors.len(), 1);
        assert_eq!((errors[0].line, errors[0].col, errors[0].after), (12, 4, ": omega could not prove the goal"));
        assert_eq!(error_lines(out, "X"), vec![12]);
        assert_eq!(error_lines(out, "Y"), Vec::<usize>::new());
        assert_eq!(placeholder_lines(out, "X"), vec![3]);
    }

    #[test]
    fn declaration_at_takes_the_last_header_at_or_before_the_line() {
        let text = "theorem a : True := by\n  trivial\ndefinitely not\ndef b := 1\n";
        let kw = ["theorem", "def"];
        assert_eq!(declaration_at(text, 1, &kw).as_deref(), Some("a"));
        assert_eq!(declaration_at(text, 3, &kw).as_deref(), Some("a"));
        assert_eq!(declaration_at(text, 99, &kw).as_deref(), Some("b"));
        assert_eq!(declaration_at("x\n", 1, &kw), None);
    }

    #[test]
    fn word_helpers() {
        assert!(has_word("by sorry", "sorry"));
        assert!(!has_word("sorryAx", "sorry"));
        assert!(has_with_word_between("omega could not prove the goal", "omega could not ", " the goal"));
        assert!(!has_with_word_between("omega could not  the goal", "omega could not ", " the goal"));
    }

    #[test]
    fn mutate_requires_one_site_and_parallel_map_keeps_order() {
        assert_eq!(mutate("a b c", "t", "b", "x"), "a x c");
        assert!(std::panic::catch_unwind(|| mutate("a b b", "t", "b", "x")).is_err());
        assert_eq!(parallel_map(&[1, 2, 3, 4, 5], 3, |x| x * 2), vec![2, 4, 6, 8, 10]);
    }

    #[test]
    fn overlay_merges_and_respects_the_clash_rule() {
        let (a, b, d1, d2) = (TempDir::new("a"), TempDir::new("b"), TempDir::new("d1"), TempDir::new("d2"));
        std::fs::create_dir_all(a.path().join("P")).unwrap();
        std::fs::create_dir_all(b.path().join("P")).unwrap();
        std::fs::write(a.path().join("P/x.olean"), "base").unwrap();
        std::fs::write(a.path().join("P/only_base.olean"), "base").unwrap();
        std::fs::write(b.path().join("P/x.olean"), "extra").unwrap();
        std::fs::write(b.path().join("P/only_extra.olean"), "extra").unwrap();
        overlay(a.path(), b.path(), d1.path(), true);
        overlay(a.path(), b.path(), d2.path(), false);
        assert_eq!(std::fs::read_to_string(d1.path().join("P/x.olean")).unwrap(), "extra");
        assert_eq!(std::fs::read_to_string(d2.path().join("P/x.olean")).unwrap(), "base");
        for d in [&d1, &d2] {
            assert!(d.path().join("P/only_base.olean").is_file() && d.path().join("P/only_extra.olean").is_file());
        }
    }
}
