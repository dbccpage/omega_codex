//! Small process, temporary-directory and text helpers shared by the gate controls and the
//! statement-mutation tests. Text helpers follow the Python functions the checks were
//! written against (`str.splitlines`, `str.isspace`, `str.count`, universal newlines).

use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

static COUNTER: AtomicU64 = AtomicU64::new(0);

/// Owns a uniquely named directory and removes it (recursively) when dropped.
pub struct TempDir {
    path: PathBuf,
}

impl TempDir {
    /// Create `<parent>/<prefix><unique>`; `parent` is created when missing.
    pub fn new_in(parent: &Path, prefix: &str) -> Result<TempDir, String> {
        std::fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
        for _ in 0..64 {
            let nanos = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map(|d| d.as_nanos())
                .unwrap_or(0);
            let n = COUNTER.fetch_add(1, Ordering::SeqCst);
            let path = parent.join(format!("{prefix}{}-{nanos:x}-{n}", std::process::id()));
            match std::fs::create_dir(&path) {
                Ok(()) => return Ok(TempDir { path }),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(format!("{}: {e}", path.display())),
            }
        }
        Err(format!("no free temporary directory name under {}", parent.display()))
    }

    /// Create a directory under the system temporary directory.
    pub fn new(prefix: &str) -> Result<TempDir, String> {
        TempDir::new_in(&std::env::temp_dir(), prefix)
    }

    pub fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.path);
    }
}

/// What a finished child process left: exit code (-1 when it has none) and its decoded
/// output (UTF-8, invalid bytes replaced, `\r\n` and `\r` read as `\n`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Finished {
    pub returncode: i32,
    pub stdout: String,
    pub stderr: String,
}

impl Finished {
    /// `stdout + stderr`.
    pub fn output(&self) -> String {
        format!("{}{}", self.stdout, self.stderr)
    }
}

/// Run a command to completion with captured output. With a timeout, the child is killed
/// when it runs longer and an error is returned.
pub fn run_captured(cmd: &mut Command, timeout: Option<Duration>) -> Result<Finished, String> {
    let shown = format!("{:?}", cmd);
    let mut child = cmd
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("cannot run {shown}: {e}"))?;
    let mut out_pipe = child.stdout.take().expect("piped stdout");
    let mut err_pipe = child.stderr.take().expect("piped stderr");
    let out_reader = std::thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = out_pipe.read_to_end(&mut buf);
        buf
    });
    let err_reader = std::thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = err_pipe.read_to_end(&mut buf);
        buf
    });
    let started = Instant::now();
    let status = loop {
        match child.try_wait().map_err(|e| format!("{shown}: {e}"))? {
            Some(status) => break status,
            None => {
                if timeout.is_some_and(|limit| started.elapsed() > limit) {
                    let _ = child.kill();
                    let _ = child.wait();
                    return Err(format!("{shown}: timed out after {} s", timeout.unwrap().as_secs()));
                }
                std::thread::sleep(Duration::from_millis(25));
            }
        }
    };
    let stdout = out_reader.join().map_err(|_| format!("{shown}: stdout reader failed"))?;
    let stderr = err_reader.join().map_err(|_| format!("{shown}: stderr reader failed"))?;
    Ok(Finished {
        returncode: status.code().unwrap_or(-1),
        stdout: universal_newlines(&String::from_utf8_lossy(&stdout)),
        stderr: universal_newlines(&String::from_utf8_lossy(&stderr)),
    })
}

/// Text as Python's text mode reads it: `\r\n` and a lone `\r` become `\n`.
pub fn universal_newlines(text: &str) -> String {
    text.replace("\r\n", "\n").replace('\r', "\n")
}

/// `str.isspace` for one character.
pub fn is_py_space(c: char) -> bool {
    c.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(&c)
}

/// A word character of Python's `\w` on text: a letter, a digit or `_`.
pub fn is_word_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// `text.strip()`.
pub fn py_strip(text: &str) -> &str {
    text.trim_matches(is_py_space)
}

/// `text.splitlines()`: lines without their terminators; no empty last line.
pub fn split_lines(text: &str) -> Vec<&str> {
    let mut lines = Vec::new();
    let mut start = 0;
    let mut chars = text.char_indices().peekable();
    while let Some((i, c)) = chars.next() {
        let is_break = matches!(
            c,
            '\n' | '\r' | '\u{0b}' | '\u{0c}' | '\u{1c}' | '\u{1d}' | '\u{1e}' | '\u{85}' | '\u{2028}' | '\u{2029}'
        );
        if !is_break {
            continue;
        }
        lines.push(&text[start..i]);
        let mut next = i + c.len_utf8();
        if c == '\r' {
            if let Some(&(j, '\n')) = chars.peek() {
                chars.next();
                next = j + 1;
            }
        }
        start = next;
    }
    if start < text.len() {
        lines.push(&text[start..]);
    }
    lines
}

/// `haystack.count(needle)`: non-overlapping occurrences (needle not empty).
pub fn count_occurrences(haystack: &str, needle: &str) -> usize {
    if needle.is_empty() {
        return 0;
    }
    haystack.matches(needle).count()
}

/// `\bword\b` somewhere in `text`: the byte offset of the first such occurrence at or
/// after `from`, where `word` starts and ends with word characters.
pub fn find_bounded_word(text: &str, word: &str, from: usize) -> Option<usize> {
    let mut at = from;
    while let Some(i) = text[at..].find(word) {
        let start = at + i;
        if is_bounded_at(text, word, start) {
            return Some(start);
        }
        at = start + text[start..].chars().next().map_or(1, char::len_utf8);
    }
    None
}

/// Whether `word` sits at byte offset `start` of `text` with no word character on either side.
pub fn is_bounded_at(text: &str, word: &str, start: usize) -> bool {
    if !text.is_char_boundary(start) || !text[start..].starts_with(word) {
        return false;
    }
    let before = text[..start].chars().next_back().is_some_and(is_word_char);
    let after = text[start + word.len()..].chars().next().is_some_and(is_word_char);
    !before && !after
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn splitlines_follows_python() {
        assert_eq!(split_lines("a\r\nb\rc\n\nd"), vec!["a", "b", "c", "", "d"]);
        assert_eq!(split_lines("a\n"), vec!["a"]);
        assert_eq!(split_lines("a\u{2028}b"), vec!["a", "b"]);
        assert!(split_lines("").is_empty());
    }

    #[test]
    fn bounded_words() {
        assert_eq!(find_bounded_word("-- sorry\n", "sorry", 0), Some(3));
        assert_eq!(find_bounded_word("sorry_not sorry", "sorry", 0), Some(10));
        assert_eq!(find_bounded_word("admitted", "admit", 0), None);
    }

    #[test]
    fn newlines_and_count() {
        assert_eq!(universal_newlines("a\r\nb\rc\n"), "a\nb\nc\n");
        assert_eq!(count_occurrences("aaaa", "aa"), 2);
        assert_eq!(py_strip(" \t x \n"), "x");
    }
}
