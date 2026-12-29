//! Text scans of the PFP fail-closed gate. AuthorityEffect: None.
//!
//! Hand-written equivalents of the Python patterns the gate used, over
//! characters (Python string indices), with Python's Unicode `\s`, `\w`
//! and IGNORECASE folding for the letters involved.

/// Promotional words refused by the claim hygiene check, in match priority order.
pub const FORBIDDEN_HYPE_WORDS: &[&str] = &[
    "proves",
    "guarantees",
    "universal",
    concat!("flaw", "less"),
    "obviously",
    "clearly",
    concat!("fundamen", "tally"),
    "true intelligence",
    "impossible",
    concat!("weap", "onized"),
];

/// Python `str.isspace` (and so `\s` and `str.strip`).
pub fn is_space(c: char) -> bool {
    c.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(&c)
}

/// Python Unicode `\w`.
pub fn is_word(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// Python `str.strip()` with no argument.
pub fn strip(text: &str) -> &str {
    text.trim_matches(is_space)
}

/// The single-character case fold Python's IGNORECASE compares with.
fn fold(c: char) -> char {
    match c {
        '\u{131}' => 'i',
        '\u{17f}' => 's',
        '\u{b5}' => '\u{3bc}',
        '\u{345}' | '\u{1fbe}' => '\u{3b9}',
        '\u{3c2}' => '\u{3c3}',
        '\u{3d0}' => '\u{3b2}',
        '\u{3d1}' => '\u{3b8}',
        '\u{3d5}' => '\u{3c6}',
        '\u{3d6}' => '\u{3c0}',
        '\u{3f0}' => '\u{3ba}',
        '\u{3f1}' => '\u{3c1}',
        '\u{3f5}' => '\u{3b5}',
        '\u{1e9b}' => '\u{1e61}',
        _ => c.to_lowercase().next().unwrap_or(c),
    }
}

/// Python `str.casefold()` for the characters whose fold differs from lowercase.
pub fn casefold(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for c in text.chars() {
        match c {
            '\u{df}' | '\u{1e9e}' => out.push_str("ss"),
            '\u{130}' => out.push_str("i\u{307}"),
            '\u{149}' => out.push_str("\u{2bc}n"),
            '\u{fb00}' => out.push_str("ff"),
            '\u{fb01}' => out.push_str("fi"),
            '\u{fb02}' => out.push_str("fl"),
            '\u{fb03}' => out.push_str("ffi"),
            '\u{fb04}' => out.push_str("ffl"),
            '\u{fb05}' | '\u{fb06}' => out.push_str("st"),
            '\u{17f}' | '\u{3c2}' | '\u{b5}' | '\u{345}' | '\u{1fbe}' | '\u{3d0}' | '\u{3d1}'
            | '\u{3d5}' | '\u{3d6}' | '\u{3f0}' | '\u{3f1}' | '\u{3f5}' | '\u{1e9b}' => {
                out.push(fold(c))
            }
            _ => out.extend(c.to_lowercase()),
        }
    }
    out
}

fn boundary(chars: &[char], at: usize) -> bool {
    let before = at > 0 && is_word(chars[at - 1]);
    let after = at < chars.len() && is_word(chars[at]);
    before != after
}

/// Match `literal` case-insensitively at `at`; returns the end index.
fn literal_at(chars: &[char], at: usize, literal: &[char]) -> Option<usize> {
    let end = at + literal.len();
    if end > chars.len() {
        return None;
    }
    chars[at..end]
        .iter()
        .zip(literal)
        .all(|(a, b)| fold(*a) == fold(*b))
        .then_some(end)
}

/// One hype match: matched text and its character offset.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HypeMatch {
    pub token: String,
    pub offset: usize,
}

/// `_HYPE_REGEX.finditer(text)`: `\b(word|...)\b` with IGNORECASE, leftmost-first.
pub fn hype_matches(text: &str) -> Vec<HypeMatch> {
    let chars: Vec<char> = text.chars().collect();
    let words: Vec<Vec<char>> = FORBIDDEN_HYPE_WORDS
        .iter()
        .map(|word| word.chars().collect())
        .collect();
    let mut found = Vec::new();
    let mut at = 0;
    while at <= chars.len() {
        let hit = boundary(&chars, at)
            .then(|| {
                words.iter().find_map(|word| {
                    literal_at(&chars, at, word).filter(|end| boundary(&chars, *end))
                })
            })
            .flatten();
        match hit {
            Some(end) => {
                found.push(HypeMatch {
                    token: chars[at..end].iter().collect(),
                    offset: at,
                });
                at = end.max(at + 1);
            }
            None => at += 1,
        }
    }
    found
}

/// `_HYPE_REGEX.search(text).group(0)`.
pub fn first_hype(text: &str) -> Option<String> {
    hype_matches(text).into_iter().next().map(|hit| hit.token)
}

/// `re.search(r"%[A-Z0-9_]+%", text)`.
pub fn has_placeholder(text: &str) -> bool {
    let chars: Vec<char> = text.chars().collect();
    let slot = |c: char| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_';
    (0..chars.len()).any(|start| {
        if chars[start] != '%' {
            return false;
        }
        let run = chars[start + 1..].iter().take_while(|c| slot(**c)).count();
        run > 0 && chars.get(start + 1 + run) == Some(&'%')
    })
}

fn skip_space(chars: &[char], mut at: usize) -> usize {
    while at < chars.len() && is_space(chars[at]) {
        at += 1;
    }
    at
}

/// `re.search(r"2\s*\*\s*x\s*\+\s*4\s*\*\s*y\s*=\s*10", text)`.
pub fn has_singular_linalg_equation(text: &str) -> bool {
    let chars: Vec<char> = text.chars().collect();
    let tokens: [&[char]; 8] = [
        &['2'],
        &['*'],
        &['x'],
        &['+'],
        &['4'],
        &['*'],
        &['y'],
        &['='],
    ];
    (0..chars.len()).any(|start| {
        let mut at = start;
        for (index, token) in tokens.iter().enumerate() {
            if index > 0 {
                at = skip_space(&chars, at);
            }
            if !chars[at..].starts_with(token) {
                return false;
            }
            at += token.len();
        }
        at = skip_space(&chars, at);
        chars[at..].starts_with(&['1', '0'])
    })
}

/// `re.search(r"\[\s*\[([0-9\s,-]+)\]\s*,\s*\[([0-9\s,-]+)\]\s*\]", text)` groups.
pub fn first_two_row_matrix(text: &str) -> Option<(String, String)> {
    let chars: Vec<char> = text.chars().collect();
    let cell = |c: char| c.is_ascii_digit() || is_space(c) || c == ',' || c == '-';
    let expect = |at: usize, c: char| (chars.get(at) == Some(&c)).then_some(at + 1);
    let row = |at: usize| -> Option<(usize, String)> {
        let at = expect(at, '[')?;
        let run = chars[at..].iter().take_while(|c| cell(**c)).count();
        if run == 0 {
            return None;
        }
        let end = expect(at + run, ']')?;
        Some((end, chars[at..at + run].iter().collect()))
    };
    (0..chars.len()).find_map(|start| {
        let at = expect(start, '[')?;
        let (at, first) = row(skip_space(&chars, at))?;
        let at = expect(skip_space(&chars, at), ',')?;
        let (at, second) = row(skip_space(&chars, at))?;
        expect(skip_space(&chars, at), ']')?;
        Some((first, second))
    })
}

/// `re.search(rf"\b{var}\s*=\s*{val}\b", text, re.IGNORECASE)` with escaped literals.
pub fn has_binding(text: &str, var: &str, val: &str) -> bool {
    let chars: Vec<char> = text.chars().collect();
    let var: Vec<char> = var.chars().collect();
    let val: Vec<char> = val.chars().collect();
    (0..=chars.len()).any(|start| {
        if !boundary(&chars, start) {
            return false;
        }
        let Some(after_var) = literal_at(&chars, start, &var) else {
            return false;
        };
        let mut eq = after_var;
        // `\s*=`: try every split, since `var` may end inside a space run.
        loop {
            if chars.get(eq) == Some(&'=') {
                let spaces = skip_space(&chars, eq + 1) - (eq + 1);
                let found = (0..=spaces).rev().any(|taken| {
                    literal_at(&chars, eq + 1 + taken, &val)
                        .is_some_and(|end| boundary(&chars, end))
                });
                if found {
                    return true;
                }
            }
            if eq < chars.len() && is_space(chars[eq]) {
                eq += 1;
            } else {
                return false;
            }
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hype_scan_respects_word_boundaries_and_case() {
        assert_eq!(first_hype("This CLEARLY works").as_deref(), Some("CLEARLY"));
        assert_eq!(first_hype("unclearly"), None);
        assert_eq!(first_hype("clearly_x"), None);
        let hits = hype_matches("é proves; true intelligence!");
        assert_eq!(
            hits,
            vec![
                HypeMatch {
                    token: "proves".into(),
                    offset: 2
                },
                HypeMatch {
                    token: "true intelligence".into(),
                    offset: 10
                },
            ]
        );
        assert_eq!(first_hype("PROVEſ").as_deref(), Some("PROVEſ"));
    }

    #[test]
    fn pattern_scans_match_the_python_expressions() {
        assert!(has_placeholder("x %UNDEFINED_BOUND% y"));
        assert!(!has_placeholder("100% %lower%"));
        assert!(has_singular_linalg_equation("solve 2 * x + 4*y =  10 now"));
        assert!(!has_singular_linalg_equation("2*x + 4*y = 1"));
        assert_eq!(
            first_two_row_matrix("det of [[3, 7, 1], [2, 5]] please"),
            Some(("3, 7, 1".into(), "2, 5".into()))
        );
        assert_eq!(
            first_two_row_matrix("[[a], [1]] [ [1,2] , [3,4] ]"),
            Some(("1,2".into(), "3,4".into()))
        );
        assert!(has_binding("so X = 1 and y=2.", "x", "1"));
        assert!(!has_binding("x = 12", "x", "1"));
        assert!(!has_binding("max = 1", "x", "1"));
    }

    #[test]
    fn strip_and_casefold_follow_python() {
        assert_eq!(strip("\u{1f} a b \n"), "a b");
        assert_eq!(casefold("Straße"), "strasse");
        assert_eq!(casefold("ABC"), "abc");
    }
}
