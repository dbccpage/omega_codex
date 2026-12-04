//! Checks on dag/derivations/01_pregenesis/der_333/beginning_record/FIRST_50_STEPS.md.
//!
//! The note orders 50 steps after DER-333 and cites existing nodes for them. These tests bind
//! the note to the repository: the table and its counts, every cited DAG id, every cited Lean
//! name, and the numbers it quotes from the receipt of DER-333. They do not check the reading
//! order itself, which is the note's and is not a DAG status.

use checks_g03::pyjson::J;
use checks_g03::source::Source;
use checks_g03::textscan::{forbidden_term, is_ident, is_word, node_id_refs};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::Path;
use std::sync::OnceLock;

const NOTE: &str = "dag/derivations/01_pregenesis/der_333/beginning_record/FIRST_50_STEPS.md";
const NODE: &str = "DER-333";
const MODULE_FILE: &str = "fm/lean/WitnessedDifference/Beginning.lean";
const RECEIPT: &str = "dag/derivations/01_pregenesis/evidence/lean_receipts/wdp_beginning_verification.json";

const TAGS: [&str; 4] = ["ADMIT", "FORCED", "TIE", "PRICED"];
const TAG_COUNTS: [(&str, usize); 4] = [("ADMIT", 12), ("FORCED", 33), ("TIE", 3), ("PRICED", 2)];
const TIE_STEPS: [u32; 3] = [14, 32, 43];
const PRICED_STEPS: [u32; 2] = [13, 25];
/// Bill line -> step at which it is admitted (section 5 of the note).
const BILL: [(&str, u32); 12] = [
    ("B1", 1),
    ("B2", 2),
    ("B3", 15),
    ("B4", 19),
    ("B5", 22),
    ("B6", 29),
    ("B7", 30),
    ("B8", 34),
    ("B9", 38),
    ("B10", 40),
    ("B11", 42),
    ("B12", 45),
];

/// Backticked words of the note that are not Lean declarations, each with the reason.
const NOT_DECLARATIONS: [(&str, &str); 12] = [
    ("Bool", "host type"),
    ("propext", "host axiom"),
    ("Quot.sound", "host axiom"),
    ("Oc", "variable of the note: the occurrence sort"),
    ("V", "variable of the note: the place sort"),
    ("X", "variable of the note: a carrier"),
    ("o", "variable of the note: a token"),
    ("Occurred", "structure field of DER-86 (fm/lean/Studies/OccurrenceLadder.lean)"),
    ("require", "event of DER-92 (fm/lean/Studies/RequirementChannel.lean)"),
    ("oriented_boundary", "folder of the Genesis repository"),
    ("two_arises", "name withdrawn in Genesis, cited as withdrawn (header of Breaking.lean)"),
    ("b163f83", "commit of main, not a name"),
];
/// Where a word of NOT_DECLARATIONS is said to live in a repository file, that file.
const SAID_TO_OCCUR_IN: [(&str, &str); 3] = [
    ("Occurred", "fm/lean/Studies/OccurrenceLadder.lean"),
    ("require", "fm/lean/Studies/RequirementChannel.lean"),
    ("two_arises", "atlas/archive/020_finite_obstruction_calculus/030_genesis/lean4/Derivation/Breaking.lean"),
];
/// Lean names the note cites from the Genesis repository that this repository does not hold.
const OUTSIDE_REPOSITORY: [&str; 0] = [];

const NODE_PREFIXES: [&str; 4] = ["DER", "OWE", "TFQ", "IMG"];
const PRUNED: [&str; 5] = [".git", ".lake", "node_modules", "__pycache__", "target"];

fn name_char(c: char) -> bool {
    is_word(c) || c == '.' || c == '\''
}

fn last_segment(name: &str) -> &str {
    name.rsplit('.').next().unwrap_or(name)
}

/// Names declared in Lean text: at a line start, after optional blanks and any of the
/// modifiers private, protected, noncomputable, one of theorem, lemma, def, abbrev,
/// structure, inductive, class, instance, then blanks and a name of word characters, dots
/// and primes. The last dotted segment of each name is returned.
fn declarations_in(text: &str) -> BTreeSet<String> {
    let chars: Vec<char> = text.chars().collect();
    let skip_ws = |mut i: usize| {
        while i < chars.len() && chars[i].is_whitespace() {
            i += 1;
        }
        i
    };
    let word_at = |i: usize, w: &str| -> Option<usize> {
        let wc: Vec<char> = w.chars().collect();
        let end = i + wc.len();
        // the keyword must be followed by at least one blank
        (end < chars.len() && chars[i..end] == wc[..] && chars[end].is_whitespace()).then(|| skip_ws(end))
    };
    let mut out = BTreeSet::new();
    let mut line_start = 0;
    while line_start <= chars.len() {
        let mut i = skip_ws(line_start);
        while let Some(next) = ["private", "protected", "noncomputable"].iter().find_map(|m| word_at(i, m)) {
            i = next;
        }
        let keywords = ["theorem", "lemma", "def", "abbrev", "structure", "inductive", "class", "instance"];
        if let Some(start) = keywords.iter().find_map(|k| word_at(i, k)) {
            let end = (start..chars.len()).find(|&k| !name_char(chars[k])).unwrap_or(chars.len());
            if end > start {
                let name: String = chars[start..end].iter().collect();
                out.insert(last_segment(&name).to_string());
            }
        }
        match (line_start..chars.len()).find(|&k| chars[k] == '\n') {
            Some(nl) => line_start = nl + 1,
            None => break,
        }
    }
    out
}

fn read_lossy(path: &Path) -> String {
    String::from_utf8_lossy(&std::fs::read(path).unwrap_or_default()).into_owned()
}

fn walk_lean(dir: &Path, names: &mut BTreeSet<String>) {
    let Ok(entries) = std::fs::read_dir(dir) else { return };
    for entry in entries.flatten() {
        let name = entry.file_name().to_string_lossy().into_owned();
        let Ok(kind) = entry.file_type() else { continue };
        if kind.is_dir() {
            if !PRUNED.contains(&name.as_str()) {
                walk_lean(&entry.path(), names);
            }
        } else if name.ends_with(".lean") {
            names.extend(declarations_in(&read_lossy(&entry.path())));
        }
    }
}

fn repository_declarations() -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    walk_lean(Source::repo().root(), &mut names);
    names
}

fn is_file_name(token: &str) -> bool {
    [".lean", ".md", ".json", ".py", ".rs"].iter().any(|ext| token.ends_with(ext))
}

/// The text with every fenced block removed (three backticks to the next three backticks).
fn without_code_blocks(text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(open) = rest.find("```") {
        match rest[open + 3..].find("```") {
            Some(close) => {
                out.push_str(&rest[..open]);
                rest = &rest[open + 3 + close + 3..];
            }
            None => break,
        }
    }
    out.push_str(rest);
    out
}

/// Contents of backtick pairs on one line: a backtick, one or more characters that are
/// neither a backtick nor a newline, a backtick; matches do not overlap.
fn backticked(text: &str) -> Vec<String> {
    let chars: Vec<char> = text.chars().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < chars.len() {
        if chars[i] == '`' {
            let end = (i + 1..chars.len()).find(|&k| chars[k] == '`' || chars[k] == '\n');
            if let Some(e) = end {
                if chars[e] == '`' && e > i + 1 {
                    out.push(chars[i + 1..e].iter().collect());
                    i = e + 1;
                    continue;
                }
            }
        }
        i += 1;
    }
    out
}

/// A table row `| <digits> | tag | text | cites |`: (step, tag, text, cites), cells trimmed.
fn table_row(line: &str) -> Option<(u32, String, String, String)> {
    let rest = line.strip_prefix('|')?.trim_start();
    let digits = rest.chars().take_while(char::is_ascii_digit).count();
    if digits == 0 {
        return None;
    }
    let step: u32 = rest[..digits].parse().ok()?;
    let rest = rest[digits..].trim_start().strip_prefix('|')?;
    let (tag, rest) = rest.split_once('|')?;
    let (text, rest) = rest.split_once('|')?;
    let cites = rest.trim_end().strip_suffix('|')?;
    Some((step, tag.trim().to_string(), text.trim().to_string(), cites.trim().to_string()))
}

/// A run of backticked names (comma separated) directly followed by a parenthesised list of
/// node ids: returns (names, ids) for each such citation on the line.
fn citations(line: &str) -> Vec<(Vec<String>, Vec<String>)> {
    let chars: Vec<char> = line.chars().collect();
    let skip_ws = |mut i: usize| {
        while i < chars.len() && chars[i].is_whitespace() {
            i += 1;
        }
        i
    };
    let node_id = |i: usize| -> Option<usize> {
        NODE_PREFIXES.iter().find_map(|p| {
            let pc: Vec<char> = p.chars().collect();
            let mut j = i + pc.len();
            if j < chars.len() && chars[i..j] == pc[..] && chars[j] == '-' {
                j += 1;
                let d0 = j;
                while j < chars.len() && chars[j].is_ascii_digit() {
                    j += 1;
                }
                return (j > d0).then_some(j);
            }
            None
        })
    };
    let parse_at = |start: usize| -> Option<(usize, Vec<String>, Vec<String>)> {
        let mut names = Vec::new();
        let mut i = start;
        while i < chars.len() && chars[i] == '`' {
            let close = (i + 1..chars.len()).find(|&k| chars[k] == '`')?;
            let name: String = chars[i + 1..close].iter().collect();
            if !is_ident(&name) {
                break;
            }
            names.push(name);
            i = close + 1;
            if i < chars.len() && chars[i] == ',' {
                i = skip_ws(i + 1);
            }
        }
        if names.is_empty() {
            return None;
        }
        i = skip_ws(i);
        if chars.get(i) != Some(&'(') {
            return None;
        }
        i += 1;
        let mut ids = Vec::new();
        loop {
            let end = node_id(i)?;
            ids.push(chars[i..end].iter().collect());
            i = end;
            match chars.get(i) {
                Some(',') => i = skip_ws(i + 1),
                Some(')') => return Some((i + 1, names, ids)),
                _ => return None,
            }
        }
    };
    let mut out = Vec::new();
    let mut i = 0;
    while i < chars.len() {
        if chars[i] == '`' {
            if let Some((end, names, ids)) = parse_at(i) {
                out.push((names, ids));
                i = end;
                continue;
            }
        }
        i += 1;
    }
    out
}

struct Note {
    text: String,
    prose: String,
    nodes: HashMap<String, J>,
    rows: Vec<(u32, String, String, String)>,
    names: BTreeSet<String>,
}

fn note() -> &'static Note {
    static N: OnceLock<Note> = OnceLock::new();
    N.get_or_init(|| {
        let src = Source::repo();
        let text = src.read_text(NOTE).unwrap();
        // Lean code blocks restate statements; the citations are in the prose and tables
        let prose = without_code_blocks(&text);
        let dag = J::parse(&src.read_text("dag/derivation_dag.json").unwrap()).unwrap();
        let nodes = dag.g("nodes").items().iter().map(|n| (n.g("id").as_str().unwrap().to_string(), n.clone())).collect();
        let rows = text.lines().filter_map(table_row).collect();
        let names = backticked(&prose).into_iter().filter(|t| is_ident(t) && !is_file_name(t)).collect();
        Note { text, prose, nodes, rows, names }
    })
}

fn strings(v: &J) -> Vec<String> {
    v.items().iter().filter_map(|x| x.as_str().map(String::from)).collect()
}

fn node_declarations(node_id: &str) -> BTreeSet<String> {
    let node = &note().nodes[node_id];
    let artifacts = node.g("artifacts");
    let mut names: BTreeSet<String> = strings(artifacts.g("lean_theorems")).into_iter().collect();
    names.extend(strings(node.g("lean_theorems")));
    if let Some(lean_file) = artifacts.g("lean_file").as_str() {
        let path = Source::repo().path(lean_file);
        if path.exists() {
            names.extend(declarations_in(&read_lossy(&path)));
        }
    }
    names
}

fn first_tags() -> Vec<String> {
    note().rows.iter().map(|r| r.1.split_whitespace().next().unwrap_or("").trim_end_matches(',').to_string()).collect()
}

fn section_six() -> &'static str {
    let text = &note().text;
    let start = text.find("## 6. What is registered and what is cited").expect("section 6");
    let end = text.find("## 7.").expect("section 7");
    &text[start..end]
}

fn receipt_dependencies() -> (J, Vec<(String, Vec<String>)>) {
    let receipt = J::parse(&Source::repo().read_text(RECEIPT).unwrap()).unwrap();
    let deps = receipt.g("dependencies").members().iter().map(|(k, v)| (k.clone(), strings(v))).collect();
    (receipt, deps)
}

#[test]
fn rows_are_one_to_fifty_in_order() {
    let steps: Vec<u32> = note().rows.iter().map(|r| r.0).collect();
    assert_eq!(steps, (1..=50).collect::<Vec<u32>>());
    for (step, _, text, cites) in &note().rows {
        assert!(!text.is_empty() && !cites.is_empty(), "step {step}");
    }
}

#[test]
fn tag_counts() {
    let first = first_tags();
    let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
    for tag in &first {
        assert!(TAGS.contains(&tag.as_str()), "unknown tag {tag}");
        *counts.entry(tag.as_str()).or_default() += 1;
    }
    assert_eq!(counts, TAG_COUNTS.into_iter().collect());
    assert_eq!(TAG_COUNTS.iter().map(|(_, n)| n).sum::<usize>(), 50);
    let by_tag = |t: &str| -> Vec<u32> { note().rows.iter().zip(&first).filter(|(_, f)| *f == t).map(|(r, _)| r.0).collect() };
    assert_eq!(by_tag("TIE"), TIE_STEPS);
    assert_eq!(by_tag("PRICED"), PRICED_STEPS);
    let sentence = "Counts over steps 1 to 50: ADMIT 12, FORCED 33, TIE 3 (steps 14, 32, 43), PRICED 2 (steps 13, 25).";
    assert!(note().text.contains(sentence));
}

#[test]
fn admissions_match_the_bill() {
    let admitted: BTreeMap<String, u32> = note()
        .rows
        .iter()
        .filter(|r| r.1.starts_with("ADMIT"))
        .map(|r| (r.1.split_whitespace().nth(1).expect("ADMIT names a bill line").to_string(), r.0))
        .collect();
    assert_eq!(admitted, BILL.iter().map(|(k, v)| (k.to_string(), *v)).collect());
    for (line, step) in BILL {
        let prefix = format!("| {line} | {step} |");
        assert!(note().text.lines().any(|l| l.starts_with(&prefix)), "{prefix}");
    }
}

#[test]
fn every_dag_id_exists() {
    let cited: BTreeSet<String> = node_id_refs(&note().text, &NODE_PREFIXES, 1, false).into_iter().collect();
    assert!(cited.contains(NODE));
    let unknown: Vec<&String> = cited.iter().filter(|id| !note().nodes.contains_key(*id)).collect();
    assert!(unknown.is_empty(), "{unknown:?}");
}

#[test]
fn every_lean_name_is_a_repository_declaration_or_listed() {
    let declared = repository_declarations();
    let unresolved: Vec<&String> = note()
        .names
        .iter()
        .filter(|n| {
            !declared.contains(last_segment(n))
                && !NOT_DECLARATIONS.iter().any(|(w, _)| w == n)
                && !OUTSIDE_REPOSITORY.contains(&n.as_str())
        })
        .collect();
    assert!(unresolved.is_empty(), "{unresolved:?}");
}

#[test]
fn exception_lists_are_exact() {
    // no stale entry: every listed word is cited in the note
    for word in NOT_DECLARATIONS.iter().map(|(w, _)| *w).chain(OUTSIDE_REPOSITORY) {
        assert!(note().prose.contains(&format!("`{word}`")), "{word}");
        assert!(!(NOT_DECLARATIONS.iter().any(|(w, _)| *w == word) && OUTSIDE_REPOSITORY.contains(&word)));
    }
    for (word, path) in SAID_TO_OCCUR_IN {
        assert!(Source::repo().read_text(path).unwrap().contains(word), "{word}");
    }
    // a name cited from outside is said to be outside on the line that cites it
    for word in OUTSIDE_REPOSITORY {
        let cited = format!("`{word}`");
        let lines: Vec<&str> = note().text.lines().filter(|l| l.contains(&cited)).collect();
        assert!(!lines.is_empty(), "{word}");
        for line in lines {
            assert!(line.contains("not in omega_codex at main"), "{word}");
        }
    }
}

#[test]
fn names_cited_with_a_node_are_declared_in_that_node() {
    let mut checked = 0;
    let mut wrong = Vec::new();
    let mut cache: HashMap<String, BTreeSet<String>> = HashMap::new();
    for (line_no, line) in note().prose.lines().enumerate() {
        for (names, ids) in citations(line) {
            let ids: Vec<String> = ids.into_iter().filter(|i| !i.starts_with("OWE")).collect();
            if ids.is_empty() {
                continue;
            }
            for name in names {
                checked += 1;
                let declared = ids
                    .iter()
                    .any(|id| cache.entry(id.clone()).or_insert_with(|| node_declarations(id)).contains(last_segment(&name)));
                if !declared {
                    wrong.push((line_no + 1, name, ids.clone()));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{wrong:?}");
    assert!(checked >= 150, "only {checked} names were checked");
}

#[test]
fn node_binding_refuses_a_wrong_node() {
    // control on the rule above: a name of DER-331 is not a declaration of DER-102
    assert!(node_declarations("DER-331").contains("edge_least"));
    assert!(!node_declarations("DER-102").contains("edge_least"));
    let found = citations("`edge_least`, `d2_initial` (DER-102)");
    assert_eq!(found, vec![(vec!["edge_least".to_string(), "d2_initial".to_string()], vec!["DER-102".to_string()])]);
    assert!(citations("`edge_least` is like (DER-102)").is_empty());
}

#[test]
fn section_six_lists_exactly_the_registered_theorems() {
    let (receipt, deps) = receipt_dependencies();
    let registered: BTreeSet<String> = deps.iter().map(|(k, _)| k.clone()).collect();
    assert_eq!(receipt.g("theorems_checked").as_i64(), Some(registered.len() as i64));
    // second column of the table: the theorems; the first column is prose
    let cells: Vec<&str> = section_six()
        .lines()
        .filter(|l| l.starts_with("| ") && !l.starts_with("| Claim"))
        .map(|l| l.split('|').nth(2).unwrap_or(""))
        .collect();
    assert_eq!(cells.len(), 5);
    let listed: BTreeSet<String> = backticked(&cells.join("\n")).into_iter().filter(|t| is_ident(t)).collect();
    assert_eq!(listed, registered);
    // lines of the module that start with `theorem <name>`
    let module = Source::repo().read_text(MODULE_FILE).unwrap();
    let in_module: BTreeSet<String> = module
        .lines()
        .filter_map(|l| l.strip_prefix("theorem"))
        .filter(|rest| rest.starts_with(char::is_whitespace))
        .map(|rest| rest.trim_start().chars().take_while(|c| is_word(*c) || *c == '.').collect::<String>())
        .filter(|name| !name.is_empty())
        .collect();
    assert_eq!(registered, in_module);
}

#[test]
fn header_numbers_match_the_receipt() {
    let (_, deps) = receipt_dependencies();
    let with = |axioms: &[&str]| {
        deps.iter()
            .filter(|(_, v)| {
                let mut sorted: Vec<&str> = v.iter().map(String::as_str).collect();
                sorted.sort();
                sorted == axioms
            })
            .count()
    };
    let (none, quot, both) = (with(&[]), with(&["Quot.sound"]), with(&["Quot.sound", "propext"]));
    assert_eq!(none + quot + both, deps.len());
    let sentence = format!(
        "({} theorems, Lean 4.33 core; {none} with no axioms, {quot} with `Quot.sound`, {both} with `propext` and `Quot.sound`)",
        deps.len()
    );
    assert!(note().text.contains(&sentence), "{sentence}");
    // The source note records the registration path at the time of the review.
    let registration =
        format!("registered as {NODE} (`fm/lean/WitnessedDifference/Beginning.lean`, page `docs/wdp_beginning.md`)");
    assert!(note().text.contains(&registration));
    assert!(Source::repo().is_file("dag/derivations/06_wdp/notes/wdp_beginning.md"));
}

#[test]
fn barred_words_are_absent() {
    assert_eq!(forbidden_term(&note().text), None);
    let barred = ["g", "t", "o", "c"].concat();
    assert!(!note().text.to_lowercase().contains(&barred));
}

#[test]
fn claims_the_node_does_not_make_are_stated() {
    for phrase in [
        "a minimum",
        "a derivation of two-ness",
        "an occurrence from inside",
        "an operational specification or a performed witnessing",
    ] {
        assert!(section_six().contains(phrase), "{phrase}");
    }
}
