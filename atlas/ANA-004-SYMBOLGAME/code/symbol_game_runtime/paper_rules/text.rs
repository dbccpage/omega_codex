//! Python string and `re` behaviour the rules relied on. AuthorityEffect: None.
//!
//! The Python patterns used look-around and back-references, which the `regex`
//! crate does not have; those few matchers are written out here by hand with
//! the same leftmost, non-overlapping results. Offsets are byte offsets.

use regex::Regex;
use serde_json::Value;

/// Compile a static pattern once.
macro_rules! re {
    ($name:ident, $pattern:expr) => {
        pub(crate) fn $name() -> &'static regex::Regex {
            static CELL: std::sync::OnceLock<regex::Regex> = std::sync::OnceLock::new();
            CELL.get_or_init(|| regex::Regex::new($pattern).expect("static pattern compiles"))
        }
    };
}
pub(crate) use re;

/// Python `str.isspace` for one character.
pub fn is_space(c: char) -> bool {
    c.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(&c)
}

pub fn strip(s: &str) -> &str {
    s.trim_matches(is_space)
}

pub fn lstrip(s: &str) -> &str {
    s.trim_start_matches(is_space)
}

/// Python `str.splitlines()`.
pub fn splitlines(s: &str) -> Vec<&str> {
    let mut lines = Vec::new();
    let mut start = 0;
    let mut chars = s.char_indices().peekable();
    while let Some((i, c)) = chars.next() {
        let end = match c {
            '\r' => {
                if let Some((_, '\n')) = chars.peek() {
                    chars.next();
                    i + 2
                } else {
                    i + 1
                }
            }
            '\n' | '\u{0b}' | '\u{0c}' | '\u{1c}' | '\u{1d}' | '\u{1e}' | '\u{85}' | '\u{2028}'
            | '\u{2029}' => i + c.len_utf8(),
            _ => continue,
        };
        lines.push(&s[start..i]);
        start = end;
    }
    if start < s.len() {
        lines.push(&s[start..]);
    }
    lines
}

/// 1-based line of a byte offset, counting `\n` only.
pub fn line_of(text: &str, offset: usize) -> usize {
    text.as_bytes()[..offset]
        .iter()
        .filter(|b| **b == b'\n')
        .count()
        + 1
}

pub fn take_chars(s: &str, n: usize) -> String {
    s.chars().take(n).collect()
}

pub fn char_len(s: &str) -> usize {
    s.chars().count()
}

/// `" ".join(lines[start:end])` with Python slice clamping.
pub fn join_window(lines: &[&str], start: isize, end: isize) -> String {
    let len = lines.len() as isize;
    let s = start.clamp(0, len) as usize;
    let e = end.clamp(0, len) as usize;
    if s >= e {
        return String::new();
    }
    lines[s..e].join(" ")
}

/// Whitespace split, at most one split (Python `split(maxsplit=1)`).
pub fn split_once_ws(s: &str) -> Vec<&str> {
    let s = lstrip(s);
    if s.is_empty() {
        return Vec::new();
    }
    match s.find(is_space) {
        None => vec![s],
        Some(i) => {
            let rest = lstrip(&s[i..]);
            if rest.is_empty() {
                vec![&s[..i]]
            } else {
                vec![&s[..i], rest]
            }
        }
    }
}

/// Path parts as `PurePosixPath(p).parts` for a relative path.
pub fn parts(path: &str) -> Vec<&str> {
    path.split('/')
        .filter(|p| !p.is_empty() && *p != ".")
        .collect()
}

pub fn basename(path: &str) -> &str {
    parts(path).last().copied().unwrap_or("")
}

/// `PurePosixPath(p).suffix`.
pub fn suffix(path: &str) -> &str {
    let name = basename(path);
    match name.rfind('.') {
        Some(i) if i > 0 && i < name.len() - 1 => &name[i..],
        _ => "",
    }
}

/// `posixpath.dirname`.
pub fn dirname(path: &str) -> &str {
    match path.rfind('/') {
        None => "",
        Some(i) => {
            let head = &path[..=i];
            let trimmed = head.trim_end_matches('/');
            if trimmed.is_empty() {
                head
            } else {
                trimmed
            }
        }
    }
}

/// `posixpath.join(a, b)`.
pub fn join(a: &str, b: &str) -> String {
    if b.starts_with('/') || a.is_empty() {
        return b.to_owned();
    }
    if a.ends_with('/') {
        format!("{a}{b}")
    } else {
        format!("{a}/{b}")
    }
}

/// `posixpath.normpath`.
pub fn normpath(path: &str) -> String {
    if path.is_empty() {
        return ".".to_owned();
    }
    let leading = path.len() - path.trim_start_matches('/').len();
    let initial = match leading {
        0 => "",
        2 => "//",
        _ => "/",
    };
    let mut comps: Vec<&str> = Vec::new();
    for comp in path.split('/') {
        if comp.is_empty() || comp == "." {
            continue;
        }
        if comp != ".." || (initial.is_empty() && comps.is_empty()) || comps.last() == Some(&"..") {
            comps.push(comp);
        } else if !comps.is_empty() {
            comps.pop();
        }
    }
    let joined = format!("{initial}{}", comps.join("/"));
    if joined.is_empty() {
        ".".to_owned()
    } else {
        joined
    }
}

/// Python `str(value)` for JSON-decoded values.
pub fn py_str(value: &Value) -> String {
    match value {
        Value::String(s) => s.clone(),
        other => py_repr(other),
    }
}

pub fn py_repr(value: &Value) -> String {
    match value {
        Value::Null => "None".to_owned(),
        Value::Bool(true) => "True".to_owned(),
        Value::Bool(false) => "False".to_owned(),
        Value::Number(n) => n.to_string(),
        Value::String(s) => {
            if s.contains('\'') && !s.contains('"') {
                format!("\"{s}\"")
            } else {
                format!("'{}'", s.replace('\\', "\\\\").replace('\'', "\\'"))
            }
        }
        Value::Array(items) => {
            let inner: Vec<String> = items.iter().map(py_repr).collect();
            format!("[{}]", inner.join(", "))
        }
        Value::Object(map) => {
            let inner: Vec<String> = map
                .iter()
                .map(|(k, v)| format!("{}: {}", py_repr(&Value::String(k.clone())), py_repr(v)))
                .collect();
            format!("{{{}}}", inner.join(", "))
        }
    }
}

/// Python truthiness of a JSON value.
pub fn truthy(value: &Value) -> bool {
    match value {
        Value::Null => false,
        Value::Bool(b) => *b,
        Value::Number(n) => {
            let text = n.to_string();
            text.trim_start_matches('-')
                .chars()
                .any(|c| c.is_ascii_digit() && c != '0')
        }
        Value::String(s) => !s.is_empty(),
        Value::Array(a) => !a.is_empty(),
        Value::Object(o) => !o.is_empty(),
    }
}

fn char_before(text: &str, at: usize) -> Option<char> {
    text[..at].chars().next_back()
}

fn next_boundary(text: &str, at: usize) -> usize {
    text[at..]
        .chars()
        .next()
        .map_or(text.len(), |c| at + c.len_utf8())
}

/// Matches of `re` whose start passes `ok(char_before_start)`, emulating a
/// leading look-behind: a rejected start is retried one character later.
pub fn find_with_lookbehind<'t>(
    re: &Regex,
    text: &'t str,
    ok: impl Fn(Option<char>) -> bool,
) -> Vec<regex::Captures<'t>> {
    let mut out = Vec::new();
    let mut pos = 0;
    while pos <= text.len() {
        let Some(caps) = re.captures_at(text, pos) else {
            break;
        };
        let whole = caps.get(0).expect("group 0");
        if ok(char_before(text, whole.start())) {
            pos = if whole.end() == whole.start() {
                next_boundary(text, whole.end())
            } else {
                whole.end()
            };
            out.push(caps);
        } else {
            pos = next_boundary(text, whole.start());
        }
        if pos >= text.len() && whole.end() >= text.len() {
            break;
        }
    }
    out
}

fn is_line_start(bytes: &[u8], at: usize) -> bool {
    at == 0 || bytes[at - 1] == b'\n'
}

/// `^(`{3,}|~{3,}).*?^\1` with DOTALL and MULTILINE: fenced code spans.
pub fn fenced_code_spans(text: &str) -> Vec<(usize, usize)> {
    let bytes = text.as_bytes();
    let mut spans = Vec::new();
    let mut p = 0;
    while p < bytes.len() {
        if is_line_start(bytes, p) && (bytes[p] == b'`' || bytes[p] == b'~') {
            let ch = bytes[p];
            let run = bytes[p..].iter().take_while(|b| **b == ch).count();
            if run >= 3 {
                let mut matched = None;
                for k in (3..=run).rev() {
                    let mut q = p + k;
                    while q < bytes.len() {
                        if is_line_start(bytes, q)
                            && bytes.len() - q >= k
                            && bytes[q..q + k].iter().all(|b| *b == ch)
                        {
                            matched = Some(q + k);
                            break;
                        }
                        q += 1;
                    }
                    if matched.is_some() {
                        break;
                    }
                }
                if let Some(end) = matched {
                    spans.push((p, end));
                    p = end;
                    continue;
                }
            }
        }
        p += 1;
    }
    spans
}

/// `(`+)(?!`).+?(?<!`)\1`: inline code spans (no newline inside).
pub fn inline_code_spans(text: &str) -> Vec<(usize, usize)> {
    let bytes = text.as_bytes();
    let mut spans = Vec::new();
    let mut p = 0;
    while p < bytes.len() {
        if bytes[p] == b'`' {
            let e = p + bytes[p..].iter().take_while(|b| **b == b'`').count();
            let k = e - p;
            if e < bytes.len() && bytes[e] != b'\n' {
                let mut q = next_boundary(text, e);
                let mut found = None;
                while q < bytes.len() {
                    if bytes[q] == b'`'
                        && bytes[q - 1] != b'`'
                        && bytes.len() - q >= k
                        && bytes[q..q + k].iter().all(|b| *b == b'`')
                    {
                        found = Some(q + k);
                        break;
                    }
                    if bytes[q] == b'\n' {
                        break;
                    }
                    q = next_boundary(text, q);
                }
                if let Some(end) = found {
                    spans.push((p, end));
                    p = end;
                    continue;
                }
            }
        }
        p = next_boundary(text, p);
    }
    spans
}

/// Replace each span with `replace(span_text)`.
pub fn replace_spans(
    text: &str,
    spans: &[(usize, usize)],
    replace: impl Fn(&str) -> String,
) -> String {
    let mut out = String::with_capacity(text.len());
    let mut last = 0;
    for (s, e) in spans {
        out.push_str(&text[last..*s]);
        out.push_str(&replace(&text[*s..*e]));
        last = *e;
    }
    out.push_str(&text[last..]);
    out
}

/// Every non-newline character becomes a space, keeping line numbers.
pub fn blank_keep_lines(span: &str) -> String {
    span.chars()
        .map(|c| if c == '\n' { '\n' } else { ' ' })
        .collect()
}

/// Blank fenced, then inline, code while keeping line numbers stable.
pub fn strip_code(text: &str) -> String {
    let fenced = replace_spans(text, &fenced_code_spans(text), blank_keep_lines);
    replace_spans(&fenced, &inline_code_spans(&fenced), blank_keep_lines)
}

/// Strings in a JSON tree, depth first, for repeated access by key.
pub fn walk_objects(value: &Value) -> Vec<&serde_json::Map<String, Value>> {
    let mut out = Vec::new();
    fn go<'a>(v: &'a Value, out: &mut Vec<&'a serde_json::Map<String, Value>>) {
        match v {
            Value::Object(map) => {
                out.push(map);
                for child in map.values() {
                    go(child, out);
                }
            }
            Value::Array(items) => {
                for child in items {
                    go(child, out);
                }
            }
            _ => {}
        }
    }
    go(value, &mut out);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn splitlines_matches_python() {
        assert_eq!(splitlines("a\nb\r\nc\rd\n"), vec!["a", "b", "c", "d"]);
        assert_eq!(splitlines(""), Vec::<&str>::new());
        assert_eq!(splitlines("\n\n"), vec!["", ""]);
    }

    #[test]
    fn normpath_matches_python() {
        assert_eq!(normpath("a/./b/../c"), "a/c");
        assert_eq!(normpath("../x"), "../x");
        assert_eq!(normpath("a/../.."), "..");
        assert_eq!(normpath(""), ".");
        assert_eq!(normpath("/a/../../b"), "/b");
    }

    #[test]
    fn code_spans() {
        let text = "x `a` y\n```\ncode\n```\nz";
        assert_eq!(inline_code_spans("x `a` y"), vec![(2, 5)]);
        assert_eq!(fenced_code_spans(text), vec![(8, 20)]);
        assert_eq!(inline_code_spans("``a``b`"), vec![(0, 5)]);
    }
}
