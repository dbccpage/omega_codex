//! Hand-written scanners for the few patterns the checks need (the crate carries no regex
//! dependency). Each function states the pattern it implements.

/// A word character in the sense of `\w`: alphanumeric or underscore.
pub fn is_word(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

fn boundary(chars: &[char], i: usize) -> bool {
    let before = i > 0 && is_word(chars[i - 1]);
    let after = i < chars.len() && is_word(chars[i]);
    before != after
}

/// The Claim Hygiene word list of the DAG validator, in its matching order.
pub const FORBIDDEN_PHRASES: [&str; 21] = [
    "proves",
    "prove",
    "proved",
    "proving",
    "guarantees",
    "mathematically verifies",
    "fundamentally",
    "true intelligence",
    "impossible",
    "universal",
    "flawless",
    "perfectly",
    "clearly",
    "obviously",
    "simply",
    "merely",
    "weaponized",
    "metaphysics",
    "ontology",
    "philosophy",
    "philosophical",
];

/// First match of `\b(?:p1|p2|...)\b`, ASCII case-insensitive, as (char index, matched text).
/// Alternatives are tried in the given order at each position, as a backtracking engine does.
pub fn find_phrase<S: AsRef<str>>(text: &str, phrases: &[S]) -> Option<(usize, String)> {
    phrase_matches(text, phrases, true).into_iter().next()
}

/// Every non-overlapping match of the same pattern, left to right.
pub fn find_phrases<S: AsRef<str>>(text: &str, phrases: &[S]) -> Vec<(usize, String)> {
    phrase_matches(text, phrases, false)
}

fn phrase_matches<S: AsRef<str>>(text: &str, phrases: &[S], first_only: bool) -> Vec<(usize, String)> {
    let chars: Vec<char> = text.chars().collect();
    let lowered: Vec<Vec<char>> = phrases.iter().map(|p| p.as_ref().to_lowercase().chars().collect()).collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < chars.len() {
        let mut matched = None;
        if boundary(&chars, i) {
            for p in &lowered {
                let end = i + p.len();
                if end <= chars.len()
                    && chars[i..end].iter().zip(p).all(|(a, b)| a.to_ascii_lowercase() == *b)
                    && boundary(&chars, end)
                {
                    matched = Some(end);
                    break;
                }
            }
        }
        match matched {
            Some(end) => {
                out.push((i, chars[i..end].iter().collect()));
                if first_only {
                    break;
                }
                i = end;
            }
            None => i += 1,
        }
    }
    out
}

/// First forbidden Claim Hygiene term in `text`, if any.
pub fn forbidden_term(text: &str) -> Option<String> {
    find_phrase(text, &FORBIDDEN_PHRASES).map(|m| m.1)
}

/// All matches of `\b(?:P1|P2|...)-\d{min_digits,}\b` for the given prefixes; when
/// `skip_formerly` is set, a match directly preceded by "formerly " is left out
/// (the `(?<!formerly )` of the validator).
pub fn node_id_refs(text: &str, prefixes: &[&str], min_digits: usize, skip_formerly: bool) -> Vec<String> {
    let chars: Vec<char> = text.chars().collect();
    let formerly: Vec<char> = "formerly ".chars().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < chars.len() {
        let mut matched = None;
        if boundary(&chars, i) {
            for p in prefixes {
                let pc: Vec<char> = p.chars().collect();
                let mut j = i + pc.len();
                if j < chars.len() && chars[i..j] == pc[..] && chars[j] == '-' {
                    j += 1;
                    let d0 = j;
                    while j < chars.len() && chars[j].is_ascii_digit() {
                        j += 1;
                    }
                    if j - d0 >= min_digits && boundary(&chars, j) {
                        matched = Some(j);
                        break;
                    }
                }
            }
        }
        match matched {
            Some(j) => {
                let preceded = i >= formerly.len() && chars[i - formerly.len()..i] == formerly[..];
                if !(skip_formerly && preceded) {
                    out.push(chars[i..j].iter().collect());
                    i = j;
                } else {
                    i += 1;
                }
            }
            None => i += 1,
        }
    }
    out
}

/// `[A-Za-z_][\w.']*` over the whole string.
pub fn is_ident(s: &str) -> bool {
    let mut it = s.chars();
    match it.next() {
        Some(c) if c.is_ascii_alphabetic() || c == '_' => it.all(|c| is_word(c) || c == '.' || c == '\''),
        _ => false,
    }
}

fn skip_blank(s: &str) -> (&str, usize) {
    let t = s.trim_start_matches([' ', '\t']);
    (t, s.len() - t.len())
}

/// The module-name tails of Lean import commands, one per matching line:
/// `^[ \t]*(?:public[ \t]+)?(?:meta[ \t]+)?import[ \t]+(?:all[ \t]+)?([^\r\n]*)`.
pub fn lean_import_tails(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    for line in text.split('\n') {
        let line = line.split('\r').next().unwrap_or("");
        let (mut rest, _) = skip_blank(line);
        for modifier in ["public", "meta"] {
            if let Some(after) = rest.strip_prefix(modifier) {
                let (t, n) = skip_blank(after);
                if n > 0 {
                    rest = t;
                }
            }
        }
        let Some(after) = rest.strip_prefix("import") else { continue };
        let (mut tail, n) = skip_blank(after);
        if n == 0 {
            continue;
        }
        if let Some(after_all) = tail.strip_prefix("all") {
            let (t, n) = skip_blank(after_all);
            if n > 0 {
                tail = t;
            }
        }
        out.push(tail.to_string());
    }
    out
}

/// Module names of the Lean import commands of `text` (comment tails after `--` dropped).
pub fn lean_imported_names(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    for tail in lean_import_tails(text) {
        let code = tail.split("--").next().unwrap_or("");
        // A bare modifier is not a module. The quoted identifier «all» is.
        for name in code.split_whitespace().filter(|&name| name != "all") {
            let parts: Option<Vec<_>> = name
                .split('.')
                .map(|part| {
                    if let Some(quoted) = part.strip_prefix('«').and_then(|s| s.strip_suffix('»')) {
                        let valid = !quoted.is_empty() && quoted.chars().all(|c| is_word(c) || c == '\'');
                        return valid.then_some(quoted);
                    }
                    let mut chars = part.chars();
                    let valid = chars.next().is_some_and(|c| c.is_alphabetic() || c == '_')
                        && chars.all(|c| is_word(c) || c == '\'');
                    valid.then_some(part)
                })
                .collect();
            if let Some(parts) = parts {
                out.push(parts.join("."));
            }
        }
    }
    out
}

/// All matches of `(?:N\d{2}|OQ-\d{2}|RT-\d{2})` (no word boundaries, as in the validator).
pub fn research_ref_tokens(text: &str) -> Vec<String> {
    let chars: Vec<char> = text.chars().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < chars.len() {
        let mut hit = None;
        for p in ["N", "OQ-", "RT-"] {
            let pc: Vec<char> = p.chars().collect();
            let j = i + pc.len();
            if j + 2 <= chars.len()
                && chars[i..j] == pc[..]
                && chars[j].is_ascii_digit()
                && chars[j + 1].is_ascii_digit()
            {
                hit = Some(j + 2);
                break;
            }
        }
        match hit {
            Some(j) => {
                out.push(chars[i..j].iter().collect());
                i = j;
            }
            None => i += 1,
        }
    }
    out
}

/// True when each fragment occurs in `text`, each after the end of the one before
/// (the reading of a pattern `a.*b.*c` on one line).
pub fn contains_in_order(text: &str, fragments: &[&str]) -> bool {
    let mut at = 0;
    for f in fragments {
        match text[at..].find(f) {
            Some(k) => at += k + f.len(),
            None => return false,
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn forbidden_terms() {
        assert_eq!(forbidden_term("This PROVES it"), Some("PROVES".into()));
        assert_eq!(forbidden_term("improve the proof"), None);
        assert_eq!(forbidden_term("it is proved."), Some("proved".into()));
        assert_eq!(forbidden_term("mathematically  verifies"), None);
    }

    #[test]
    fn node_refs() {
        let ids = node_id_refs("see DER-01, (formerly OWE-11) and IMG-3 xDER-02 OWE-999", &["OWE", "DER", "IMG"], 2, true);
        assert_eq!(ids, vec!["DER-01", "OWE-999"]);
    }

    #[test]
    fn imports() {
        let text = "import A.B C -- note D\n  public meta import all E\nimportant F\n-- import G\n";
        assert_eq!(lean_imported_names(text), vec!["A.B", "C", "E"]);
    }

    #[test]
    fn ref_tokens() {
        assert_eq!(research_ref_tokens("N14 and OQ-07/RT-11x N1"), vec!["N14", "OQ-07", "RT-11"]);
    }
}
