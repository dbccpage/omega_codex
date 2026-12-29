//! Pandoc and XeLaTeX build-hygiene rules and their text probes. AuthorityEffect: None.
//!
//! Three defect classes stop or silently damage a Markdown -> pandoc ->
//! XeLaTeX build: `\( ... \)` math without `tex_math_single_backslash`, a
//! backslash glued to a word in prose, and glyphs the font lacks (XeLaTeX logs
//! `Missing character` and still exits 0). The list-style rule (MD004) lives
//! here too.

use super::text::{
    basename, fenced_code_spans, find_with_lookbehind, inline_code_spans, is_space, line_of,
    replace_spans, splitlines, strip, take_chars,
};
use super::*;
use std::collections::BTreeMap;

const LATEX_PDF: &str = "LATEX_PDF";
pub const SINGLE_BACKSLASH_MATH_EXTENSION: &str = "tex_math_single_backslash";
pub const CANONICAL_PANDOC_MARKDOWN_READER: &str =
    "markdown+tex_math_dollars+tex_math_single_backslash+raw_tex+pipe_tables";

pub static RULES: [Rule; 4] = [
    Rule {
        meta: Meta {
            id: "R_PANDOC_SINGLE_BACKSLASH_MATH",
            name: "Pandoc Reader Parses Single-Backslash Math",
            category: LATEX_PDF,
            severity: Severity::Blocker,
            description: "If the manuscript writes inline math as \\( ... \\), every package build script that declares a pandoc Markdown reader must enable +tex_math_single_backslash.",
        },
        evaluate: single_backslash_rule,
    },
    Rule {
        meta: Meta {
            id: "R_MD_PROSE_BACKSLASH",
            name: "No Stray TeX Control Sequences in Prose",
            category: LATEX_PDF,
            severity: Severity::Blocker,
            description: "Outside code, math and raw TeX environments, a backslash directly after a letter, digit, colon or closing bracket becomes an undefined TeX command under raw_tex.",
        },
        evaluate: prose_backslash_rule,
    },
    Rule {
        meta: Meta {
            id: "R_TEX_MISSING_GLYPHS",
            name: "No Missing Glyphs in the XeLaTeX Log",
            category: LATEX_PDF,
            severity: Severity::Blocker,
            description: "XeLaTeX drops characters the font lacks and still exits 0; a retained <stem>.log must contain no 'Missing character' lines.",
        },
        evaluate: missing_glyph_rule,
    },
    Rule {
        meta: Meta {
            id: "R_MD_UL_STYLE_DASH",
            name: "Markdown Unordered Lists Must Use Dash Style (MD004)",
            category: LATEX_PDF,
            severity: Severity::Blocker,
            description: "All Markdown documents in the paper package must use dash style ('-') for unordered lists per MD004; asterisk list markers ('*') and suppressing/ignoring MD004 are prohibited.",
        },
        evaluate: list_style_rule,
    },
];

type R = Result<Outcome, RuleRefusal>;

pub const GLYPH_MATH_COMMANDS: [(&str, &str); 11] = [
    ("∖", "\\setminus"),
    ("∩", "\\cap"),
    ("∪", "\\cup"),
    ("ε", "\\varepsilon"),
    ("⁻", "^-"),
    ("↦", "\\mapsto"),
    ("∅", "\\emptyset"),
    ("⋯", "\\cdots"),
    ("⊆", "\\subseteq"),
    ("⊂", "\\subset"),
    ("₅", "_5"),
];

const GLUED_ALLOWLIST: [&str; 24] = [
    "allowbreak",
    "break",
    "cite",
    "citep",
    "citet",
    "dots",
    "eqref",
    "footnote",
    "hfill",
    "index",
    "label",
    "ldots",
    "linebreak",
    "newline",
    "nobreak",
    "par",
    "qquad",
    "quad",
    "ref",
    "relax",
    "slash",
    "textsubscript",
    "textsuperscript",
    "xspace",
];

text::re!(
    reader_spec,
    r"\b(markdown(?:_[a-z]+)?)((?:[+-][a-z0-9_]+)+)"
);
text::re!(reader_ext, r"([+-])([a-z0-9_]+)");
text::re!(adjacent_literals, r#"["']\s+["']"#);
text::re!(math_command, r"\\[A-Za-z]|[_^]");
text::re!(glued_command, r"\\([A-Za-z]+)");
text::re!(
    missing_character,
    r"(?m)^Missing character: There is no (.+?) (?:\(U\+[0-9A-Fa-f]{4,6}\) )?in font (.+?)!?\s*$"
);
text::re!(thematic_break, r"^[ \t]*(?:\*[ \t]*){3,}\s*$");
text::re!(asterisk_item, r"^[ \t]*\*[ \t]+(\S.*)?$");
text::re!(
    md004_comment,
    r"(?i)<!--\s*markdownlint-(?:disable|capture)[\s\S]*?\b(?:MD004|ul-style)\b"
);
text::re!(html_comment, r"(?s)<!--.*?-->");
text::re!(display_dollars, r"(?s)\$\$.*?\$\$");
text::re!(link_target, r"\]\([^)\s]*\)");
text::re!(angle_url, r"<[a-z]+://[^>\s]+>");
text::re!(
    build_script,
    r"^(?:(?:scripts|tools)/[^/]+\.(?:py|sh|ps1)|(?:[Mm]akefile|build\.sh|build_all\.ps1))$"
);
text::re!(json_md004_off, r#""(?:MD004|ul-style)"\s*:\s*false"#);
text::re!(
    json_style,
    r#""style"\s*:\s*"(?:asterisk|consistent|sublist)""#
);
text::re!(yaml_md004_off, r"(?:MD004|ul-style)\s*:\s*false");
text::re!(
    yaml_style,
    r#"style\s*:\s*["']?(?:asterisk|consistent|sublist)["']?"#
);

fn spans_of(re: &regex::Regex, text: &str) -> Vec<(usize, usize)> {
    re.find_iter(text).map(|m| (m.start(), m.end())).collect()
}

fn bytes_before_ne(bytes: &[u8], at: usize, forbid: &[u8]) -> bool {
    at == 0 || !forbid.contains(&bytes[at - 1])
}

/// `(?<!\\)\\<open>.*?(?<!\\)\\<close>`; `dotall` lets the body cross lines,
/// otherwise the body is `.+?` (one or more, no newline).
fn escaped_pair_spans(text: &str, open: u8, close: u8, dotall: bool) -> Vec<(usize, usize)> {
    let b = text.as_bytes();
    let mut spans = Vec::new();
    let mut s = 0;
    while s + 1 < b.len() {
        if b[s] == b'\\' && b[s + 1] == open && bytes_before_ne(b, s, b"\\") {
            let body = s + 2;
            let mut q = body;
            let mut found = None;
            loop {
                if (dotall || q > body)
                    && b.get(q) == Some(&b'\\')
                    && b.get(q + 1) == Some(&close)
                    && b[q - 1] != b'\\'
                {
                    found = Some(q + 2);
                    break;
                }
                if q >= b.len() || (!dotall && b[q] == b'\n') {
                    break;
                }
                q = next_char(text, q);
            }
            if let Some(end) = found {
                spans.push((s, end));
                s = end;
                continue;
            }
        }
        s = next_char(text, s);
    }
    spans
}

fn next_char(text: &str, at: usize) -> usize {
    text[at..]
        .chars()
        .next()
        .map_or(text.len(), |c| at + c.len_utf8())
}

/// `\\begin\{([^}]+)\}.*?\\end\{\1\}` with DOTALL.
fn environment_spans(text: &str) -> Vec<(usize, usize)> {
    let mut spans = Vec::new();
    let mut pos = 0;
    while let Some(off) = text[pos..].find("\\begin{") {
        let s = pos + off;
        let name_start = s + "\\begin{".len();
        let found = text[name_start..]
            .find('}')
            .filter(|n| *n > 0)
            .and_then(|n| {
                let name = &text[name_start..name_start + n];
                let close = format!("\\end{{{name}}}");
                let body = name_start + n + 1;
                text[body..].find(&close).map(|at| body + at + close.len())
            });
        match found {
            Some(end) => {
                spans.push((s, end));
                pos = end;
            }
            None => pos = s + 1,
        }
    }
    spans
}

/// `(?<![\\$])\$(?=\S)(?:[^$\n]|\n(?![ \t]*\n))+?(?<=\S)(?<!\\)\$`.
fn inline_dollar_spans(text: &str) -> Vec<(usize, usize)> {
    let b = text.as_bytes();
    let mut spans = Vec::new();
    let mut s = 0;
    while s < b.len() {
        if b[s] == b'$' && bytes_before_ne(b, s, b"\\$") {
            let first = text[s + 1..].chars().next();
            if first.is_some_and(|c| !is_space(c)) {
                let mut pos = s + 1;
                let mut units = 0usize;
                let mut found = None;
                while let Some(c) = text[pos..].chars().next() {
                    if c == '$' {
                        let prev = text[..pos].chars().next_back();
                        if units > 0 && prev.is_some_and(|p| !is_space(p) && p != '\\') {
                            found = Some(pos + 1);
                        }
                        break;
                    }
                    if c == '\n' {
                        let rest = &text[pos + 1..];
                        let blank = rest.trim_start_matches([' ', '\t']).starts_with('\n');
                        if blank {
                            break;
                        }
                    }
                    pos += c.len_utf8();
                    units += 1;
                }
                if let Some(end) = found {
                    spans.push((s, end));
                    s = end;
                    continue;
                }
            }
        }
        s = next_char(text, s);
    }
    spans
}

fn blank_out(span: &str) -> String {
    format!(" {}", "\n".repeat(span.matches('\n').count()))
}

fn blank_code_regions(markdown: &str) -> String {
    let t = replace_spans(markdown, &spans_of(html_comment(), markdown), blank_out);
    let t = replace_spans(&t, &fenced_code_spans(&t), blank_out);
    replace_spans(&t, &inline_code_spans(&t), blank_out)
}

/// Markdown with code, math, raw TeX environments and link targets blanked.
pub fn strip_non_prose(markdown: &str) -> String {
    let t = blank_code_regions(markdown);
    let t = replace_spans(&t, &spans_of(display_dollars(), &t), blank_out);
    let t = replace_spans(&t, &environment_spans(&t), blank_out);
    let t = replace_spans(&t, &escaped_pair_spans(&t, b'(', b')', true), blank_out);
    let t = replace_spans(&t, &escaped_pair_spans(&t, b'[', b']', true), blank_out);
    let t = replace_spans(&t, &inline_dollar_spans(&t), blank_out);
    let t = replace_spans(&t, &spans_of(link_target(), &t), blank_out);
    replace_spans(&t, &spans_of(angle_url(), &t), blank_out)
}

/// Line numbers of `\( ... \)` spans that contain TeX math commands.
pub fn find_single_backslash_math(markdown: &str) -> Vec<usize> {
    let text = blank_code_regions(markdown);
    escaped_pair_spans(&text, b'(', b')', false)
        .into_iter()
        .filter(|(s, e)| math_command().is_match(&text[s + 2..e - 2]))
        .map(|(s, _)| line_of(&text, s))
        .collect()
}

/// Each Markdown reader spec in a build script, with whether single-backslash math is on.
pub fn pandoc_reader_specs(script: &str) -> Vec<(String, bool)> {
    let joined = adjacent_literals().replace_all(script, "");
    reader_spec()
        .captures_iter(&joined)
        .map(|caps| {
            let mut enabled = false;
            for ext in reader_ext().captures_iter(&caps[2]) {
                if &ext[2] == SINGLE_BACKSLASH_MATH_EXTENSION {
                    enabled = &ext[1] == "+";
                }
            }
            (caps[0].to_owned(), enabled)
        })
        .collect()
}

/// `(line, command)` for each backslash command glued to a preceding word in prose.
pub fn find_glued_control_sequences(markdown: &str) -> Vec<(usize, String)> {
    let text = strip_non_prose(markdown);
    let b = text.as_bytes();
    let glued = find_with_lookbehind(glued_command(), &text, |c| {
        c.is_some_and(|c| c.is_ascii_alphanumeric() || matches!(c, ':' | ')' | ']'))
    });
    let mut hits = Vec::new();
    for caps in glued {
        let start = caps.get(0).expect("group 0").start();
        let command = &caps[1];
        if GLUED_ALLOWLIST.contains(&command) {
            continue;
        }
        let lo = start.saturating_sub(256);
        let mut word = start;
        while word > lo && b[word - 1].is_ascii_alphanumeric() {
            word -= 1;
        }
        if word < start && word > 0 && b[word - 1] == b'\\' {
            continue;
        }
        hits.push((line_of(&text, start), command.to_owned()));
    }
    hits
}

/// Glyph -> occurrence count for every `Missing character` line.
pub fn parse_missing_glyphs(log: &str) -> BTreeMap<String, u64> {
    let mut counts = BTreeMap::new();
    for caps in missing_character().captures_iter(log) {
        *counts.entry(caps[1].to_owned()).or_insert(0) += 1;
    }
    counts
}

pub fn suggest_glyph_mapping(glyph: &str) -> Option<String> {
    GLYPH_MATH_COMMANDS
        .iter()
        .find(|(g, _)| *g == glyph)
        .map(|(_, command)| format!("\\newunicodechar{{{glyph}}}{{\\um{{{command}}}}}"))
}

pub fn describe_missing_glyphs(counts: &BTreeMap<String, u64>) -> String {
    counts
        .iter()
        .map(|(glyph, count)| {
            let code = glyph.chars().next().map_or(0, u32::from);
            let hint =
                suggest_glyph_mapping(glyph).map_or_else(String::new, |m| format!(" -> {m}"));
            format!("{glyph} (U+{code:04X}) x{count}{hint}")
        })
        .collect::<Vec<_>>()
        .join("; ")
}

/// 1-based `(line, stripped line)` for asterisk list items (MD004).
pub fn find_asterisk_list_items(text: &str) -> Vec<(usize, String)> {
    let mut hits = Vec::new();
    let mut in_code = false;
    let mut fence = String::new();
    let mut in_math = false;
    for (i, line) in splitlines(text).into_iter().enumerate() {
        let stripped = strip(line);
        if stripped.starts_with("```") || stripped.starts_with("~~~") {
            let this = take_chars(stripped, 3);
            if !in_code {
                in_code = true;
                fence = this;
                continue;
            } else if stripped.starts_with(fence.as_str()) {
                in_code = false;
                fence.clear();
                continue;
            }
        }
        if in_code {
            continue;
        }
        if in_math {
            if stripped == "$$" || stripped.ends_with("$$") || stripped == "\\]" {
                in_math = false;
            }
            continue;
        }
        if stripped == "$$" || stripped == "\\[" {
            in_math = true;
            continue;
        } else if stripped.starts_with("$$") {
            if !(stripped.ends_with("$$") && stripped.chars().count() > 2) {
                in_math = true;
            }
            continue;
        }
        if thematic_break().is_match(line) {
            continue;
        }
        if asterisk_item().is_match(line) {
            hits.push((i + 1, stripped.to_owned()));
        }
    }
    hits
}

/// 1-based `(line, snippet)` for markdownlint MD004 suppression comments.
pub fn find_md004_suppressions(text: &str) -> Vec<(usize, String)> {
    md004_comment()
        .find_iter(text)
        .map(|m| {
            let snippet = take_chars(&strip(m.as_str()).replace('\n', " "), 60);
            (line_of(text, m.start()), snippet)
        })
        .collect()
}

fn single_backslash_rule(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let Some(md) = ctx.primary_markdown() else {
        return Ok(pass(
            json!({ "checked": false, "reason": "no primary Markdown" }),
        ));
    };
    let lines = find_single_backslash_math(&ctx.read_text(md));
    if lines.is_empty() {
        return Ok(pass(
            json!({ "checked": true, "single_backslash_math_spans": 0 }),
        ));
    }
    let mut findings = Vec::new();
    let mut spec_count = 0;
    for script in ctx
        .list_paths()
        .iter()
        .filter(|p| build_script().is_match(p))
    {
        for (spec, enabled) in pandoc_reader_specs(&ctx.read_text(script)) {
            spec_count += 1;
            if !enabled {
                findings.push(
                    Finding::new(
                        m,
                        format!(
                            "Reader '{spec}' lacks +{SINGLE_BACKSLASH_MATH_EXTENSION}, but the manuscript has {} \\( ... \\) math span(s) (first at {md}:L{}).",
                            lines.len(),
                            lines[0]
                        ),
                    )
                    .at(script.as_str())
                    .fix(format!(
                        "Add +{SINGLE_BACKSLASH_MATH_EXTENSION} to the reader (kit reader: {CANONICAL_PANDOC_MARKDOWN_READER})."
                    )),
                );
            }
        }
    }
    Ok(verdict(
        findings,
        json!({
            "checked": spec_count > 0,
            "single_backslash_math_spans": lines.len(),
            "reader_specs": spec_count,
        }),
    ))
}

fn prose_backslash_rule(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let Some(md) = ctx.primary_markdown() else {
        return Ok(pass(
            json!({ "checked": false, "reason": "no primary Markdown" }),
        ));
    };
    let hits = find_glued_control_sequences(&ctx.read_text(md));
    if hits.is_empty() {
        return Ok(pass(json!({ "checked": true, "hits": 0 })));
    }
    let count = hits.len();
    let findings = hits
        .into_iter()
        .map(|(line, command)| {
            Finding::new(m, format!("Backslash command '\\{command}' glued to a word in prose on line {line}"))
                .at(md)
                .line(line)
                .fix("Write a set difference as ∖ (U+2216) or $A\\setminus B$; put paths and literal backslashes in `code spans`.")
        })
        .collect();
    Ok(fail(findings, json!({ "hits": count })))
}

fn missing_glyph_rule(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let Some(tex) = ctx.primary_tex() else {
        return Ok(pass(
            json!({ "checked": false, "reason": "no primary .tex" }),
        ));
    };
    let log = format!("{}.log", &tex[..tex.len() - ".tex".len()]);
    if !ctx.has_file(&log) {
        return Ok(pass(
            json!({ "checked": false, "reason": format!("{log} not retained") }),
        ));
    }
    let counts = parse_missing_glyphs(&ctx.read_text(&log));
    if counts.is_empty() {
        return Ok(pass(json!({ "checked": true, "missing_glyphs": {} })));
    }
    let total: u64 = counts.values().sum();
    Ok(fail(
        vec![Finding::new(
            m,
            format!("XeLaTeX dropped {total} glyph(s): {}", describe_missing_glyphs(&counts)),
        )
        .at(log.as_str())
        .fix("Map each glyph in the preamble with \\newunicodechar (the kit uses \\um{...} for math symbols), or choose a font that has it.")],
        json!({ "missing_glyphs": counts }),
    ))
}

fn list_style_rule(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let md_files: Vec<&String> = ctx
        .list_paths()
        .iter()
        .filter(|p| p.ends_with(".md"))
        .collect();
    if md_files.is_empty() {
        return Ok(pass(
            json!({ "checked": false, "reason": "no markdown files" }),
        ));
    }
    let mut findings = Vec::new();
    let mut asterisks = 0;
    for md in &md_files {
        let text = ctx.read_text(md);
        let items = find_asterisk_list_items(&text);
        asterisks += items.len();
        for (line, snippet) in items {
            findings.push(
                Finding::new(m, format!("Unordered list item uses asterisk marker violating MD004 on line {line}: '{snippet}'"))
                    .at(md.as_str())
                    .line(line)
                    .fix("Change asterisk list item marker '*' to dash '-' and verify markdownlint MD004 passes."),
            );
        }
        for (line, snippet) in find_md004_suppressions(&text) {
            findings.push(
                Finding::new(m, format!("Markdownlint MD004/ul-style disabled or suppressed on line {line}: '{snippet}'"))
                    .at(md.as_str())
                    .line(line)
                    .fix("Remove markdownlint suppression comment; fix the underlying list markers to dashes on disk."),
            );
        }
    }
    for config in [
        ".markdownlint.json",
        ".markdownlint.jsonc",
        ".markdownlint.yaml",
        ".markdownlint.yml",
    ] {
        for path in ctx.list_paths().iter().filter(|p| basename(p) == config) {
            let content = ctx.read_text(path);
            let disabled = if config.ends_with(".yaml") || config.ends_with(".yml") {
                yaml_md004_off().is_match(&content) || yaml_style().is_match(&content)
            } else {
                json_md004_off().is_match(&content) || json_style().is_match(&content)
            };
            if disabled {
                findings.push(
                    Finding::new(
                        m,
                        format!("Markdownlint MD004/ul-style disabled or configured with non-dash style in config: {path}"),
                    )
                    .at(path.as_str())
                    .fix("Configure MD004 with style 'dash' or remove the suppression override."),
                );
            }
        }
    }
    if findings.is_empty() {
        return Ok(pass(json!({
            "checked": true,
            "markdown_files_checked": md_files.len(),
            "asterisk_list_items": 0,
        })));
    }
    let total = findings.len();
    Ok(fail(
        findings,
        json!({
            "markdown_files_checked": md_files.len(),
            "asterisk_list_items": asterisks,
            "total_defects": total,
        }),
    ))
}

/// `paper_text_probe`: run one named probe over `text` (or `counts`).
pub fn probe(payload: &Value) -> Result<Value, String> {
    let name = payload.get("probe").and_then(Value::as_str).unwrap_or("");
    let text = || {
        payload
            .get("text")
            .and_then(Value::as_str)
            .ok_or_else(|| "PAPER_PROBE_INVALID: text must be a string".to_owned())
    };
    let output = match name {
        "find_single_backslash_math" => json!(find_single_backslash_math(text()?)),
        "pandoc_reader_specs" => json!(pandoc_reader_specs(text()?)),
        "find_glued_control_sequences" => json!(find_glued_control_sequences(text()?)),
        "strip_non_prose" => json!(strip_non_prose(text()?)),
        "parse_missing_glyphs" => {
            let counts = parse_missing_glyphs(text()?);
            json!({ "counts": counts, "description": describe_missing_glyphs(&counts) })
        }
        "describe_missing_glyphs" => {
            let Some(Value::Object(raw)) = payload.get("counts") else {
                return Err("PAPER_PROBE_INVALID: counts must be an object".to_owned());
            };
            let mut counts = BTreeMap::new();
            for (glyph, count) in raw {
                let Some(count) = count.as_u64() else {
                    return Err(
                        "PAPER_PROBE_INVALID: counts must be non-negative integers".to_owned()
                    );
                };
                counts.insert(glyph.clone(), count);
            }
            json!(describe_missing_glyphs(&counts))
        }
        "find_asterisk_list_items" => json!(find_asterisk_list_items(text()?)),
        "find_md004_suppressions" => json!(find_md004_suppressions(text()?)),
        "markdown_list_style" => {
            let text = text()?;
            json!({
                "asterisk_list_items": find_asterisk_list_items(text),
                "md004_suppressions": find_md004_suppressions(text),
            })
        }
        other => return Err(format!("PAPER_PROBE_UNKNOWN: {other}")),
    };
    Ok(json!({ "probe": name, "output": output, "authority_effect": "None" }))
}
