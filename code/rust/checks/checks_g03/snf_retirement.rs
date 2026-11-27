//! Shared helpers for the simplex-normal-forms retirement tests
//! (tests/test_snf_retirement_m1.rs through m12.rs): the pinned source checkout,
//! receipt rows, ledger sections, the intake admission and the banned-word scan
//! for retirement prose.

use crate::pyjson::J;
use crate::source::Source;
use crate::textscan::{find_phrase, forbidden_term, is_word};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Once;

pub const RECEIPT: &str = "dag/derivations/10_snf_retirement/source_file_receipts.md";
pub const PLAN: &str = "dag/derivations/10_snf_retirement/PLAN.md";
/// The source commit the contract triples (m1 through m5) were read at.
pub const CONTRACT_COMMIT: &str = "32cd93e9082e0e7b522d0b7183e3fa5b5d654625";
/// The comparison base on main.
pub const UPSTREAM: &str = "2d0b4ca302e5de4a207d7a393d41955a83eb9a82";
pub const INTAKE_HUB: &str = "OWE-7999";
/// Git pathspec that leaves `atlas/archive/` out of the "no Python file was added" checks.
/// The archive is where this repository keeps legacy Python as cited records that are not
/// run (about 2,700 `.py` files there on main, among them the cognitive-warfare build copies
/// and `atlas/archive/080_simplex_normal_forms_source/code/python/`, the source package the normal_forms
/// crate ports). A Python file added anywhere else still fails those checks, and an
/// untracked Python file still fails anywhere.
pub const OUTSIDE_ARCHIVE: &str = ":(exclude)atlas/archive/";
pub const INTAKE_ADMISSION: &str = "snf_retirement_intake_2026_11_17";
pub const INTAKE_REF: &str = "INTAKE-2026-11-16";
/// The closing sentence of an SNF obligation that no related node is named for.
pub const NO_LEAN: &str = "No Lean module in this repo states it.";
const SKIP_LINE: &str = "SKIP source-hash checks: simplex-normal-forms checkout not found";

/// Words kept out of retirement prose in addition to the Claim Hygiene list.
pub const SNF_BANNED: [&str; 9] = [
    "edge",
    "edges",
    "primitive",
    "primitives",
    "foundational",
    "fundamental",
    "fundamentals",
    "fundamentally",
    "GTOC",
];

/// The pinned source checkout: `SNF_SOURCE` when set, else the sibling
/// `simplex-normal-forms` beside the worktree. `None` (after printing one SKIP
/// line per test binary) when neither exists; callers then skip only the
/// blob-hash checks.
pub fn source_repo() -> Option<PathBuf> {
    if let Ok(p) = std::env::var("SNF_SOURCE") {
        let p = PathBuf::from(p);
        assert!(p.join(".git").exists(), "SNF_SOURCE is set but is not a git checkout: {}", p.display());
        return Some(p);
    }
    let sibling = Source::repo().root().parent().map(|d| d.join("simplex-normal-forms"));
    match sibling {
        Some(s) if s.join(".git").exists() => Some(s),
        _ => {
            static SKIP: Once = Once::new();
            SKIP.call_once(|| println!("{SKIP_LINE}"));
            None
        }
    }
}

/// Output of `git -C repo args`, failing the test on a nonzero exit.
pub fn git_out(repo: &Path, args: &[&str]) -> Vec<u8> {
    let out = Command::new("git")
        .arg("-C")
        .arg(repo)
        .args(args)
        .output()
        .unwrap_or_else(|err| panic!("git could not start: {err}"));
    assert!(out.status.success(), "git {} failed: {}", args.join(" "), String::from_utf8_lossy(&out.stderr));
    out.stdout
}

/// Trimmed nonempty lines of a git command run in the worktree.
pub fn worktree_git_lines(args: &[&str]) -> Vec<String> {
    String::from_utf8(git_out(Source::repo().root(), args))
        .expect("git output is utf-8")
        .lines()
        .map(str::trim)
        .filter(|line| !line.is_empty())
        .map(str::to_string)
        .collect()
}

/// Bytes of `path` at `commit` in the source checkout.
pub fn blob_at(repo: &Path, commit: &str, path: &str) -> Vec<u8> {
    git_out(repo, &["cat-file", "blob", &format!("{commit}:{path}")])
}

/// A worktree file as text.
pub fn read(rel: &str) -> String {
    Source::repo().read_text(rel).unwrap_or_else(|err| panic!("{err}"))
}

/// A worktree JSON file.
pub fn parsed(rel: &str) -> J {
    J::parse(&read(rel)).unwrap_or_else(|err| panic!("{rel}: {err}"))
}

pub fn node<'a>(dag: &'a J, id: &str) -> &'a J {
    dag.g("nodes").items().iter().find(|n| n.g("id").as_str() == Some(id)).unwrap_or_else(|| panic!("missing node {id}"))
}

pub fn strings(v: &J) -> Vec<String> {
    v.items().iter().map(|x| x.as_str().unwrap_or("").to_string()).collect()
}

/// Whether `id` is `prefix` followed by a number in `lo..=hi`.
pub fn in_block(id: &str, prefix: &str, lo: u32, hi: u32) -> bool {
    id.strip_prefix(prefix).and_then(|n| n.parse::<u32>().ok()).is_some_and(|n| (lo..=hi).contains(&n))
}

/// One row of the source file receipt table.
#[derive(Clone, Debug)]
pub struct ReceiptRow {
    pub path: String,
    pub sha: String,
    pub commit: String,
    pub date: String,
    pub claim: String,
    pub node: String,
}

/// Receipt rows whose line starts with `prefix` (for example `"| normal_forms/"`,
/// or `"| "` for every row), in file order, without the header rows.
pub fn receipt_rows(prefix: &str) -> Vec<ReceiptRow> {
    let text = read(RECEIPT);
    let mut rows = Vec::new();
    for line in text.lines() {
        let line = line.trim_end_matches('\r');
        if !line.starts_with(prefix) || line.starts_with("| path ") || line.starts_with("| ---") {
            continue;
        }
        let cols: Vec<&str> = line.trim().trim_matches('|').split('|').map(str::trim).collect();
        assert_eq!(cols.len(), 6, "receipt row needs six columns: {line}");
        rows.push(ReceiptRow {
            path: cols[0].to_string(),
            sha: cols[1].to_string(),
            commit: cols[2].to_string(),
            date: cols[3].to_string(),
            claim: cols[4].to_string(),
            node: cols[5].to_string(),
        });
    }
    rows
}

/// path -> (sha256, commit) from one inventory tsv under 10_snf_retirement/inventory.
pub fn inventory(name: &str) -> std::collections::BTreeMap<String, (String, String)> {
    let text = read(&format!("dag/derivations/10_snf_retirement/inventory/{name}"));
    let mut out = std::collections::BTreeMap::new();
    for line in text.lines() {
        let line = line.trim_end_matches('\r');
        if line.is_empty() || line.starts_with("path") {
            continue;
        }
        let cols: Vec<&str> = line.split('\t').collect();
        assert!(cols.len() >= 3, "inventory row {line}");
        let prev = out.insert(cols[0].to_string(), (cols[1].to_string(), cols[2].to_string()));
        assert!(prev.is_none(), "duplicate inventory path {}", cols[0]);
    }
    out
}

/// The ledger section of `id`, from its `## id · ` heading to the next anchor or heading.
pub fn ledger_section<'a>(ledger: &'a str, id: &str) -> &'a str {
    let heading = format!("## {id} · ");
    let start = ledger.find(&heading).unwrap_or_else(|| panic!("ledger has no heading for {id}"));
    let rest = &ledger[start + heading.len()..];
    let end = [rest.find("\n<a id="), rest.find("\n## ")].into_iter().flatten().min().unwrap_or(rest.len());
    &rest[..end]
}

/// The atlas.md passage under `### {heading}` up to the next peer or parent.
pub fn atlas_section<'a>(atlas: &'a str, heading: &str) -> &'a str {
    let marker = format!("### {heading}");
    let mut offset = 0;
    let mut lines = atlas.split_inclusive('\n');
    let rest = lines
        .by_ref()
        .find_map(|line| {
            offset += line.len();
            (line.lines().next() == Some(marker.as_str())).then(|| &atlas[offset..])
        })
        .unwrap_or_else(|| panic!("atlas has no heading {heading}"));
    let end: usize = lines
        .take_while(|line| {
            !line.starts_with("# ") && !line.starts_with("## ") && !line.starts_with("### ")
        })
        .map(str::len)
        .sum();
    if end == rest.len() {
        return rest;
    }
    let section = &rest[..end];
    section
        .strip_suffix("\r\n")
        .or_else(|| section.strip_suffix('\n'))
        .unwrap_or(section)
}

/// First Claim Hygiene term, SNF banned word, or standalone uppercase ID in `text`.
/// A banned word inside a longer identifier (for example the source path
/// PrimitivePassage.lean) is not a standalone word and does not match.
pub fn snf_banned_word(text: &str) -> Option<String> {
    if let Some(term) = forbidden_term(text) {
        return Some(term);
    }
    if let Some((_, word)) = find_phrase(text, &SNF_BANNED) {
        return Some(word);
    }
    let chars: Vec<char> = text.chars().collect();
    for (i, w) in chars.windows(2).enumerate() {
        if w == ['I', 'D'] {
            let before = i > 0 && (is_word(chars[i - 1]) || chars[i - 1] == '-');
            let mut end = i + 2;
            if chars.get(end) == Some(&'s') {
                end += 1;
            }
            let after = chars.get(end).is_some_and(|c| is_word(*c) || *c == '-');
            if !before && !after {
                return Some(chars[i..end].iter().collect());
            }
        }
    }
    None
}

/// A trace of the removed branch sentence, if `text` has one.
pub fn branch_text(text: &str) -> Option<&'static str> {
    ["on this branch", "b5b912bc", "origin/main at"].into_iter().find(|needle| text.contains(needle))
}

/// Fails when retirement prose (a node title or statement, a ledger section, a link
/// note) has a banned word or a trace of the branch sentence.
pub fn assert_clean_prose(what: &str, text: &str) {
    assert!(snf_banned_word(text).is_none(), "{what} hits banned word {:?}", snf_banned_word(text));
    assert!(branch_text(text).is_none(), "{what} keeps branch text {:?}", branch_text(text));
}

/// Fails when a retirement document has a banned word. Documents may still describe
/// the branch history, so branch text is not checked here.
pub fn assert_clean_doc(what: &str, text: &str) {
    assert!(snf_banned_word(text).is_none(), "{what} hits banned word {:?}", snf_banned_word(text));
}

/// As `assert_clean_doc`, after removing each `allowed` source-verbatim quote from `text`.
pub fn assert_clean_doc_quoting(what: &str, text: &str, allowed: &[&str]) {
    let mut scrubbed = text.to_string();
    for quote in allowed {
        assert!(scrubbed.contains(quote), "{what} no longer quotes {quote}");
        scrubbed = scrubbed.replace(quote, " ");
    }
    assert_clean_doc(what, &scrubbed);
}

/// The sentence that closes the statement of an SNF obligation: the related node,
/// or that no Lean module in this repo states it.
pub fn closing_sentence(id: &str) -> &'static str {
    match id {
        "OWE-7605" => "Canonical severity join commutes for the seven registered terminals. Loss entries are sorted by the entire triple before chaining. The stable counterexample sort omits collapsed_image. Two actual rejected branches give images [0,1] and [1,0] on reversal, refuting commutativity of the ordered witnesses. Discharged by DER-37605.",
        "OWE-7107" => "Identifying the endpoints of an asserted pair gives a diagonal pair in the pushed relation. Discharged by DER-37107.",
        "OWE-7108" => "An identifying map sends the asserted pair to a diagonal pair, contradicting irreflexivity of the pushed relation. Discharged by DER-143.",
        "OWE-7110" => "An irreflexive relation on a subsingleton has no witnessed pair. Discharged by DER-103.",
        "OWE-7322" => "A support list containing both endpoints of a witnessed irreflexive relation has length at least two. Discharged by DER-37322.",
        "OWE-7603" => "At packet start the reserved prefix op< consumes all three characters and dispatches to the application branch for every suffix. The archived parser checks that prefix before its single-angle branch. Discharged by DER-37603.",
        "OWE-7100" => "With an active obstruction, distinct indices and the first index in bounds, two_rule gives a repair or a proposed singleton extension when repairs are exhausted. Discharged by DER-250.",
        "OWE-7101" => "unlicensed_fixture exhibits proposed extensions after funding, and proposal_not_execution leaves the state unchanged when the license is absent. Discharged by DER-250.",
        "OWE-7102" => "extension_resolves clears the pair when a live, licensed, funded state executes a valid separating column. Discharged by DER-250.",
        "OWE-7103" => "refusal_object_inert preserves the five object fields, refusal_not_terminal preserves the halt bit, and terminal_absorbing fixes every successor after halt. Discharged by DER-250.",
        "OWE-7302" => "d1_d0_of_declared_face gives zero integer circulation on the three arrows of a declared triangle whose endpoints match cyclically. Discharged by DER-10003.",
        "OWE-7115" => "equal_history_replay gives identical replay for equal event lists from a common state. Discharged by DER-16203.",
        "OWE-7109" => "irrefl_witness_ne and irrefl_iff_soundness give distinct endpoints for every witnessed pair of an irreflexive relation and the converse pairwise criterion. Discharged by DER-01.",
        "OWE-7300" | "OWE-7309" => {
            "DER-91 states the list-cell form of boundary-of-boundary cancellation in lean4/WitnessedDifference/GeneralBoundaryCancellation.lean; the contract statement stays open here until it is matched to that theorem."
        }
        _ => NO_LEAN,
    }
}

/// The related node a closing sentence names, with its `motivates_bridge` link.
pub fn related_node(id: &str) -> Option<&'static str> {
    match id {
        "OWE-7100" | "OWE-7101" | "OWE-7102" | "OWE-7103" | "OWE-7115" => Some("DER-250"),
        "OWE-7109" => Some("DER-01"),
        "OWE-7300" | "OWE-7309" => Some("DER-91"),
        "OWE-7302" => Some("DER-10003"),
        _ => None,
    }
}

/// Registered theorems that discharge this intake row on the stated terms.
fn matched_proof(id: &str) -> Option<(&'static str, &'static [&'static str])> {
    let result: (&str, &[&str]) = match id {
        "OWE-7605" => ("DER-37605", &["severity_join", "stable_key_tie"]),
        "OWE-7107" => ("DER-37107", &["identifying_collision"]),
        "OWE-7108" => ("DER-143", &["obstruction_under_irrefl"]),
        "OWE-7110" => ("DER-103", &["no_witness_on_subsingleton"]),
        "OWE-7322" => ("DER-37322", &["support_size_floor"]),
        "OWE-7603" => ("DER-37603", &["maximal_op_prefix"]),
        "OWE-7100" => ("DER-250", &["two_rule"]),
        "OWE-7101" => ("DER-250", &["unlicensed_fixture", "proposal_not_execution"]),
        "OWE-7102" => ("DER-250", &["extension_resolves"]),
        "OWE-7103" => ("DER-250", &["refusal_object_inert", "refusal_not_terminal", "terminal_absorbing"]),
        "OWE-7109" => ("DER-01", &["irrefl_witness_ne", "irrefl_iff_soundness"]),
        "OWE-7115" => ("DER-16203", &["equal_history_replay"]),
        "OWE-7302" => ("DER-10003", &["d1_d0_of_declared_face"]),
        _ => return None,
    };
    Some(result)
}

/// The m13 nodes of the normal_forms Rust port (DER-10051 through DER-10055) that link to
/// an SNF obligation by `motivates_bridge`. Each replays the obligation's contract against
/// pinned Python outputs and discharges nothing, so the closing sentence does not name them.
pub fn port_nodes(id: &str) -> &'static [&'static str] {
    match id {
        "OWE-7000" | "OWE-7004" | "OWE-7308" => &["DER-10051"],
        "OWE-7326" => &["DER-10051", "DER-10052"],
        "OWE-7109" | "OWE-7115" | "OWE-7118" => &["DER-10052"],
        "OWE-7325" => &["DER-10052", "DER-10054"],
        "OWE-7003" | "OWE-7006" | "OWE-7010" | "OWE-7600" | "OWE-7601" => &["DER-10053"],
        "OWE-7304" => &["DER-10054"],
        "OWE-7604" | "OWE-7605" | "OWE-7606" | "OWE-7607" | "OWE-7608" => &["DER-10055"],
        _ => &[],
    }
}

/// Checks shared by every SNF obligation node: OWED on layer 6, with the registered status, clean prose,
/// the intake admission from OWE-7999 (and not the older recovered-claim intake),
/// the B-INTAKE band, the closing sentence and its related-node link (plus the port-node
/// links of [`port_nodes`]), and a clean
/// ledger section that carries the statement.
pub fn check_owed_node(dag: &J, spine: &J, ledger: &str, id: &str, check: &str) {
    let n = node(dag, id);
    assert_eq!(n.g("bucket").as_str(), Some("OWED"), "{id}");
    let matched = matched_proof(id);
    let status = if matched.is_some() { "DISCHARGED_PROOF_OBLIGATION" } else { "OPEN_PROOF_OBLIGATION" };
    assert_eq!(n.g("status_detail").as_str(), Some(status), "{id}");
    assert_eq!(n.g("layer").as_str(), Some("6_OWED_BRIDGES"), "{id}");
    let title = n.g("title").as_str().unwrap_or("");
    let statement = n.g("statement").as_str().unwrap_or("");
    assert_clean_prose(&format!("{id} title"), title);
    assert_clean_prose(&format!("{id} statement"), statement);
    assert!(statement.contains("The declaration does not discharge the obligation."), "{id}");
    assert!(statement.ends_with(closing_sentence(id)), "{id} closing sentence: {statement}");
    let art = n.g("artifacts");
    assert!(strings(art.g("rust_checks")).iter().any(|c| c == check), "{id} rust check");
    assert!(art.g("lean_file").as_str().is_none(), "{id} must not name a Lean file");
    assert!(art.g("lean_module").as_str().is_none(), "{id} must not name a Lean module");
    assert_eq!(strings(n.g("holds_on")), vec![INTAKE_ADMISSION.to_string()], "{id} admissions");
    assert_eq!(strings(n.g("research_map_refs")), vec![INTAKE_REF.to_string()], "{id} research refs");
    let edges = dag.g("edges").items();
    let admission: Vec<&J> = edges
        .iter()
        .filter(|e| e.g("to").as_str() == Some(id) && e.g("kind").as_str() == Some("supplies_terms"))
        .collect();
    assert_eq!(admission.len(), 1, "{id} admission link count");
    assert_eq!(admission[0].g("from").as_str(), Some(INTAKE_HUB), "{id} admission source");
    let note = admission[0].g("note").as_str().unwrap_or("");
    assert!(!note.trim().is_empty(), "{id} admission note");
    assert_clean_prose(&format!("{id} admission note"), note);
    assert!(!edges.iter().any(|e| e.g("from").as_str() == Some("OWE-3000") && e.g("to").as_str() == Some(id)), "{id} still linked from OWE-3000");
    let mut bridges: Vec<&str> = edges
        .iter()
        .filter(|e| e.g("to").as_str() == Some(id) && e.g("kind").as_str() == Some("motivates_bridge"))
        .filter_map(|e| e.g("from").as_str())
        .filter(|from| !from.starts_with("OWE-"))
        .collect();
    bridges.sort_unstable();
    let related = related_node(id);
    let mut expect = port_nodes(id).to_vec();
    if related != matched.map(|(owner, _)| owner) {
        expect.extend(related);
    }
    expect.sort_unstable();
    assert_eq!(bridges, expect, "{id} related-node and port-node links");
    if let Some((owner, theorems)) = matched {
        let discharges: Vec<_> = edges.iter().filter(|e| {
            e.g("to").as_str() == Some(id) && e.g("kind").as_str() == Some("extends_to")
        }).collect();
        assert_eq!(discharges.len(), 1, "{id} discharge count");
        let link = discharges[0];
        assert_eq!(link.g("from").as_str(), Some(owner), "{id} discharge owner");
        let proof = node(dag, owner);
        assert_eq!(proof.g("bucket").as_str(), Some("DERIVED"), "{owner}");
        let art = proof.g("artifacts");
        let verified = strings(art.g("lean_theorems"));
        let receipt = parsed(art.g("receipt_json").as_str().expect("owner receipt"));
        assert_eq!(receipt.g("verified"), &J::Bool(true), "{owner} receipt");
        for &theorem in theorems {
            assert!(verified.iter().any(|t| t == theorem), "{owner} lacks {theorem}");
            assert!(!receipt.g("dependencies").g(theorem).is_null(), "{theorem} absent from receipt");
            assert!(link.g("note").as_str().unwrap().contains(theorem), "{id} link misses {theorem}");
        }
    }
    for e in edges.iter().filter(|e| e.g("to").as_str() == Some(id) || e.g("from").as_str() == Some(id)) {
        assert_clean_prose(&format!("{id} link note"), e.g("note").as_str().unwrap_or(""));
    }
    assert_eq!(spine.g("assignments").g(id).as_str(), Some("B-INTAKE"), "{id} band");
    let section = ledger_section(ledger, id);
    assert!(section.starts_with(title), "{id} ledger heading");
    let ledger_statement = statement
        .replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;");
    assert!(section.contains(&ledger_statement), "{id} ledger statement");
    assert!(section.contains(&format!("`{INTAKE_ADMISSION}` (from [{INTAKE_HUB}](#owe-7999))")), "{id} ledger admission");
    assert_clean_prose(&format!("{id} ledger section"), section);
}

/// The ids of the `proof_obligations:` block of a contract yaml.
pub fn obligation_ids(yaml: &str) -> Vec<String> {
    let mut ids = Vec::new();
    let mut in_block = false;
    for line in yaml.lines() {
        let line = line.trim_end_matches('\r');
        if line == "proof_obligations: []" {
            return ids;
        }
        if line == "proof_obligations:" {
            in_block = true;
            continue;
        }
        if !in_block {
            continue;
        }
        if let Some(rest) = line.strip_prefix("- id:") {
            ids.push(rest.trim().to_string());
        } else if line.starts_with(' ') || line.starts_with('-') || line.is_empty() {
            continue;
        } else {
            break;
        }
    }
    ids
}

/// The unfolded `key: value` fields under `- id: {id}` in a contract yaml.
pub fn obligation_fields(yaml: &str, id: &str) -> Vec<(String, String)> {
    let marker = format!("- id: {id}");
    let rest = yaml.split_once(&marker).unwrap_or_else(|| panic!("yaml has no {id}")).1;
    let mut out = Vec::new();
    for line in rest.lines() {
        let line = line.trim_end_matches('\r');
        if let Some(body) = line.strip_prefix("  ") {
            assert!(!body.starts_with(' ') && !body.is_empty(), "folded field: {line}");
            let (k, v) = body.split_once(':').unwrap_or_else(|| panic!("field {line}"));
            out.push((k.trim().to_string(), v.trim().to_string()));
        } else if line.trim().is_empty() {
            continue;
        } else {
            break;
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn atlas_section_accepts_both_line_endings_and_stops_at_the_next_heading() {
        for eol in ["\n", "\r\n"] {
            for next in ["## Next", "### Next"] {
                let atlas = ["# Atlas", "### Target extra", "decoy", "### Target", "kept", next, "excluded"].join(eol);
                assert_eq!(atlas_section(&atlas, "Target").trim(), "kept");
            }
        }
    }



    #[test]
    fn banned_words_match_whole_words_only() {
        assert_eq!(snf_banned_word("an oriented edge"), Some("edge".into()));
        assert_eq!(snf_banned_word("Primitive cells"), Some("Primitive".into()));
        assert_eq!(snf_banned_word("the GTOC map"), Some("GTOC".into()));
        assert_eq!(snf_banned_word("a foundational step"), Some("foundational".into()));
        assert_eq!(snf_banned_word("each ID and the IDs"), Some("ID".into()));
        assert_eq!(snf_banned_word("it proves"), Some("proves".into()));
        assert_eq!(snf_banned_word("lean4/Derivation/PrimitivePassage.lean"), None);
        assert_eq!(snf_banned_word("OWE-7000 and DER-01 and an id field and IDENTITY"), None);
        assert_eq!(snf_banned_word("knowledge and hedges"), None);
    }

    #[test]
    fn ledger_section_stops_at_the_next_anchor() {
        let ledger = "## A · one\n\nbody A\n\n<a id=\"b\"></a>\n\n## B · two\n\nbody B\n";
        assert_eq!(ledger_section(ledger, "A"), "one\n\nbody A\n");
        assert_eq!(ledger_section(ledger, "B"), "two\n\nbody B\n");
    }

    #[test]
    fn atlas_section_accepts_lf_and_crlf_headings() {
        let atlas = "## Chapter\n\n### Target appendix\n\nOther body\n\n### Target\n\nFirst line\nSecond line\n\n## Next chapter\n";
        let body = "\nFirst line\nSecond line\n";
        assert_eq!(atlas_section(atlas, "Target"), body);
        let atlas = atlas.replace('\n', "\r\n");
        assert_eq!(atlas_section(&atlas, "Target"), body.replace('\n', "\r\n"));
    }

    #[test]
    fn atlas_section_stops_at_an_immediately_adjacent_heading() {
        for ending in ["\n", "\r\n"] {
            for next in ["### Another section", "## Another chapter", "# Another part"] {
                let atlas = ["## Chapter", "### Empty", next, "Unrelated body"].join(ending);
                assert_eq!(atlas_section(&atlas, "Empty"), "");
            }
        }
    }
}
