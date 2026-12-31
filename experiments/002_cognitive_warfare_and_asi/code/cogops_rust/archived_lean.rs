//! Lean process, scratch-directory and axiom-report helpers shared by the
//! archived-paper replay binaries.

use regex::Regex;
use std::{
    collections::BTreeMap,
    env,
    fs::{self, File},
    path::{Path, PathBuf},
    process::{self, Command, ExitStatus, Stdio},
    sync::OnceLock,
    thread,
    time::{Duration, Instant, SystemTime, UNIX_EPOCH},
};

pub const DEFAULT_LEAN: &str = "lean +leanprover/lean4:v4.35.0";
pub const PROCESS_TIMEOUT: Duration = Duration::from_secs(600);

/// The Lean command line: `PAPER_LEAN` split on whitespace, else [`DEFAULT_LEAN`].
pub fn lean_command() -> Result<Vec<String>, String> {
    let text = match env::var_os("PAPER_LEAN") {
        Some(value) => value.into_string().map_err(|_| "PAPER_LEAN must be valid UTF-8".to_owned())?,
        None => DEFAULT_LEAN.to_owned(),
    };
    let argv: Vec<String> = text.split_whitespace().map(str::to_owned).collect();
    if argv.is_empty() {
        return Err("PAPER_LEAN must name a Lean executable".to_owned());
    }
    Ok(argv)
}

/// A uniquely named directory under the system temporary directory, removed on drop.
pub struct Scratch {
    parent: PathBuf,
    pub path: PathBuf,
}

impl Scratch {
    pub fn create(prefix: &str) -> Result<Self, String> {
        let parent = env::temp_dir().canonicalize().map_err(|error| error.to_string())?;
        let stamp = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_err(|error| error.to_string())?
            .as_nanos();
        let path = parent.join(format!("{prefix}{}_{stamp}", process::id()));
        fs::create_dir(&path).map_err(|error| format!("{}: {error}", path.display()))?;
        Ok(Self { parent, path })
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        if let Ok(resolved) = self.path.canonicalize() {
            if resolved == self.path && resolved.parent() == Some(self.parent.as_path()) {
                let _ = fs::remove_dir_all(resolved);
            }
        }
    }
}

pub struct Completed {
    pub status: ExitStatus,
    pub stdout: String,
    pub stderr: String,
}

/// Run `argv` in `cwd` with a deadline. Output streams drain to files under
/// `scratch` so neither can block the child.
pub fn execute(argv: &[String], cwd: &Path, scratch: &Path, timeout: Duration) -> Result<Completed, String> {
    let (program, args) = argv.split_first().ok_or("empty command")?;
    let stdout_path = scratch.join(".stdout");
    let stderr_path = scratch.join(".stderr");
    let io = |error: std::io::Error| format!("{argv:?}: {error}");
    let mut child = Command::new(program)
        .args(args)
        .current_dir(cwd)
        .stdin(Stdio::null())
        .stdout(File::create(&stdout_path).map_err(io)?)
        .stderr(File::create(&stderr_path).map_err(io)?)
        .spawn()
        .map_err(io)?;
    let started = Instant::now();
    let status = loop {
        if let Some(status) = child.try_wait().map_err(io)? {
            break status;
        }
        if started.elapsed() >= timeout {
            let _ = child.kill();
            let _ = child.wait();
            return Err(format!("{argv:?} timed out after {} seconds", timeout.as_secs()));
        }
        thread::sleep(Duration::from_millis(10));
    };
    let read = |path: &Path| {
        let bytes = fs::read(path)?;
        String::from_utf8(bytes).map_err(|error| std::io::Error::new(std::io::ErrorKind::InvalidData, format!("non-UTF-8 output: {error}")))
    };
    let completed = Completed {
        status,
        stdout: read(&stdout_path).map_err(io)?,
        stderr: read(&stderr_path).map_err(io)?,
    };
    let _ = fs::remove_file(stdout_path);
    let _ = fs::remove_file(stderr_path);
    Ok(completed)
}

/// Run a command that must succeed; return stdout followed by stderr.
pub fn run_checked(argv: &[String], cwd: &Path, scratch: &Path) -> Result<String, String> {
    let completed = execute(argv, cwd, scratch, PROCESS_TIMEOUT)?;
    if !completed.status.success() {
        return Err(format!(
            "FAILED {}\n{}{}",
            argv.join(" "),
            completed.stdout,
            completed.stderr
        ));
    }
    Ok(completed.stdout + &completed.stderr)
}

fn report_pattern(dot_all: bool) -> &'static Regex {
    static SINGLE: OnceLock<Regex> = OnceLock::new();
    static MULTI: OnceLock<Regex> = OnceLock::new();
    let body = r"'([\w.]+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)";
    if dot_all {
        MULTI.get_or_init(|| Regex::new(&format!("(?s){body}")).expect("axiom pattern"))
    } else {
        SINGLE.get_or_init(|| Regex::new(body).expect("axiom pattern"))
    }
}

/// `#print axioms` reports as one-line matches; dependency items are trimmed and
/// kept even when empty (the Papers 009-011 replay parser).
pub fn axioms_single_line(text: &str) -> BTreeMap<String, Vec<String>> {
    report_pattern(false)
        .captures_iter(text)
        .map(|found| {
            let dependencies = match found.get(2).map(|list| list.as_str()) {
                Some(list) if !list.is_empty() => list.split(',').map(|item| item.trim().to_owned()).collect(),
                _ => Vec::new(),
            };
            (found[1].to_owned(), dependencies)
        })
        .collect()
}

/// `#print axioms` reports that may wrap across lines; empty items are dropped
/// (the observer-context replay parser).
pub fn axioms_multi_line(text: &str) -> BTreeMap<String, Vec<String>> {
    report_pattern(true)
        .captures_iter(text)
        .map(|found| {
            let dependencies = found
                .get(2)
                .map_or("", |list| list.as_str())
                .split(',')
                .map(str::trim)
                .filter(|item| !item.is_empty())
                .map(str::to_owned)
                .collect();
            (found[1].to_owned(), dependencies)
        })
        .collect()
}

/// `sorry`, `admit` or `native_decide` as a whole word.
pub fn has_forbidden_keyword(source: &str) -> bool {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    PATTERN
        .get_or_init(|| Regex::new(r"\b(sorry|admit|native_decide)\b").expect("keyword pattern"))
        .is_match(source)
}

/// Delete non-nested `/- ... -/` spans (shortest match), as a single regex pass would.
pub fn strip_flat_block_comments(source: &str) -> String {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    PATTERN
        .get_or_init(|| Regex::new(r"(?s)/-.*?-/").expect("comment pattern"))
        .replace_all(source, "")
        .into_owned()
}

/// Remove Lean 4 line comments (`--`) and nested block comments (`/- ... -/`).
/// Newlines inside block comments are kept; string literals are copied verbatim.
pub fn strip_lean_comments(source: &str) -> String {
    let chars: Vec<char> = source.chars().collect();
    let mut out = String::with_capacity(source.len());
    let mut i = 0;
    let mut depth = 0usize;
    let mut in_string = false;
    while i < chars.len() {
        let ch = chars[i];
        let next = chars.get(i + 1).copied();
        if depth > 0 {
            if ch == '/' && next == Some('-') {
                depth += 1;
                i += 2;
            } else if ch == '-' && next == Some('/') {
                depth -= 1;
                i += 2;
            } else {
                if ch == '\n' {
                    out.push('\n');
                }
                i += 1;
            }
            continue;
        }
        if in_string {
            out.push(ch);
            if ch == '\\' && i + 1 < chars.len() {
                out.push(chars[i + 1]);
                i += 2;
                continue;
            }
            if ch == '"' {
                in_string = false;
            }
            i += 1;
            continue;
        }
        if ch == '/' && next == Some('-') {
            depth = 1;
            i += 2;
        } else if ch == '-' && next == Some('-') {
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
            }
        } else {
            if ch == '"' {
                in_string = true;
            }
            out.push(ch);
            i += 1;
        }
    }
    out
}

/// Split text into lines at the same boundaries as a universal-newline `splitlines`.
pub fn split_lines(text: &str) -> Vec<&str> {
    let mut lines = Vec::new();
    let mut start = 0;
    let mut chars = text.char_indices().peekable();
    while let Some((at, ch)) = chars.next() {
        let breaks = matches!(
            ch,
            '\n' | '\r' | '\u{0b}' | '\u{0c}' | '\u{1c}' | '\u{1d}' | '\u{1e}' | '\u{85}' | '\u{2028}' | '\u{2029}'
        );
        if breaks {
            lines.push(&text[start..at]);
            let mut end = at + ch.len_utf8();
            if ch == '\r' {
                if let Some(&(next_at, '\n')) = chars.peek() {
                    chars.next();
                    end = next_at + 1;
                }
            }
            start = end;
        }
    }
    if start < text.len() {
        lines.push(&text[start..]);
    }
    lines
}

/// The repository root, four levels above the directory of this crate's manifest.
pub fn repository_root() -> Result<PathBuf, String> {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../..")
        .canonicalize()
        .map_err(|error| format!("repository root: {error}"))
}
