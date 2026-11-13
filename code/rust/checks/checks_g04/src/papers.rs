//! The four derivation-paper generators. Each fills a fixed four-section template from a
//! table of per-paper fields and refuses to write when a forbidden claim word is present.
//! Ports of the former `scripts/author_m4_papers.py`,
//! `scripts/generate_wdp_derivation_papers.py`,
//! `scripts/generate_wdp_wave2_derivation_papers.py` and
//! `scripts/generate_all_missing_derivation_papers.py`.
//!
//! The per-paper tables and the templates are data files in this crate's `data/` directory
//! (extracted from the Python sources, not retyped). A generator overwrites the papers it
//! names under `dag/derivations/`; it does not check that the Lean modules, theorems or
//! test paths a table names exist, and the fixed template sentences are prose, not checks.
//! Every paper is rendered and checked before the first one is written.

use crate::hygiene::{capitalize, fill, lf, search, substitute, uuid5_dns};
use crate::pyjson::{self, J};
use std::collections::BTreeMap;
use std::path::Path;

pub struct Paper {
    /// Path relative to the repository root.
    pub rel_path: String,
    pub content: String,
}

pub fn write_papers(root: &Path, papers: &[Paper]) -> Result<(), String> {
    for p in papers {
        let path = root.join(&p.rel_path);
        if let Some(dir) = path.parent() {
            std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        }
        std::fs::write(&path, p.content.as_bytes()).map_err(|e| format!("{}: {e}", path.display()))?;
    }
    Ok(())
}

fn data(text: &str) -> J {
    pyjson::parse(text).expect("generator data file is JSON")
}

fn field(spec: &J, key: &str) -> Result<String, String> {
    spec.at(key).as_str().map(str::to_string).ok_or_else(|| format!("paper table entry has no string field {key:?}"))
}

fn yaml_list(items: &[String]) -> String {
    items.iter().map(|x| format!("  - \"{x}\"")).collect::<Vec<_>>().join("\n")
}

fn put_fields<'a>(values: &mut BTreeMap<&'a str, String>, spec: &J, keys: &[&'a str]) -> Result<(), String> {
    for &k in keys {
        values.insert(k, field(spec, k)?);
    }
    Ok(())
}

// ---------------------------------------------------------------- Milestone 4 papers

/// The forbidden patterns of the Milestone 4 generator, in its order; each group is one
/// pattern with its alternatives (`proves?` is `proves` or `prove`).
const M4_FORBIDDEN: [&[&str]; 20] = [
    &["proves", "prove"],
    &["proved"],
    &["proving"],
    &["guarantees", "guarantee"],
    &["mathematically verifies"],
    &["fundamentally"],
    &["true intelligence"],
    &["impossible"],
    &["universal"],
    &["flawless"],
    &["perfectly"],
    &["clearly"],
    &["obviously"],
    &["simply"],
    &["merely"],
    &["weaponized"],
    &["metaphysics"],
    &["ontology"],
    &["philosophy"],
    &["philosophical"],
];

/// The 24 Milestone 4 papers of `dag/derivations/03_finite_obstruction/`.
pub fn author_m4() -> Result<Vec<Paper>, String> {
    let table = data(include_str!("../data/author_m4_papers.json"));
    let template = lf(include_str!("../data/author_m4_template.txt"));
    let mut out = Vec::new();
    for p in table.at("papers").arr() {
        let (parents, children) = (p.at("parents").str_list(), p.at("children").str_list());
        let theorems = p.at("lean_theorems").str_list();
        let mut v: BTreeMap<&str, String> = BTreeMap::new();
        put_fields(
            &mut v,
            p,
            &[
                "id", "code", "title", "status", "uuid", "lean_module", "python_oracle", "callable", "context", "statement", "imports", "obligation",
                "supports", "not_supports", "narrowest", "next_test", "complexity", "falsification", "countermodel",
            ],
        )?;
        v.insert("parents_yaml", yaml_list(&parents));
        v.insert("children_yaml", if children.is_empty() { "  []".into() } else { yaml_list(&children) });
        v.insert("ledger_yaml", yaml_list(&p.at("ledger_rows").str_list()));
        v.insert("theorems_yaml", yaml_list(&theorems));
        v.insert("theorems_list", theorems.iter().map(|x| format!("- `{x}`")).collect::<Vec<_>>().join("\n"));
        v.insert("parents_md", if parents.is_empty() { "None (genesis)".into() } else { parents.join(", ") });
        v.insert("children_md", if children.is_empty() { "None (terminal node in this stage)".into() } else { children.join(", ") });
        v.insert("lean_path", field(p, "lean_module")?.replace('.', "/"));
        for tier in ["unit", "integration", "e2e", "mutation"] {
            let key = match tier {
                "unit" => "test_unit",
                "integration" => "test_integration",
                "e2e" => "test_e2e",
                _ => "test_mutation",
            };
            v.insert(key, field(p.at("test_tiers"), tier)?);
        }
        let content = fill(&template, &v)?;
        let filename = field(p, "filename")?;
        for group in M4_FORBIDDEN {
            if let Some(found) = search(&content, group) {
                return Err(format!("Hygiene violation in {filename}: found {found:?}"));
            }
        }
        out.push(Paper { rel_path: format!("dag/derivations/03_finite_obstruction/{filename}"), content });
    }
    Ok(out)
}

// ---------------------------------------------------------------- WDP wave 1 and wave 2

const WAVE_FORBIDDEN: [&str; 14] = [
    "proves", "guarantees", "mathematically verifies", "fundamentally", "true intelligence", "impossible", "universal", "flawless", "perfectly",
    "clearly", "obviously", "simply", "merely", "weaponized",
];

const WAVE_FIELDS: [&str; 20] = [
    "id", "code", "title", "status", "uuid", "ledger", "lean_mod", "py_mod", "py_fn", "unit_test", "ctx", "formal", "imports", "obligation",
    "supports", "does_not", "narrowest", "next_test", "complexity", "falsification",
];

/// The forbidden word found in a rendered wave paper, if any.
pub fn wave_forbidden_word(content: &str) -> Option<&'static str> {
    WAVE_FORBIDDEN.into_iter().find(|w| search(content, &[w]).is_some())
}

fn wave(table_text: &str, template_text: &str, second: bool) -> Result<Vec<Paper>, String> {
    let table = data(table_text);
    let template = lf(template_text);
    let mut out = Vec::new();
    for spec in table.at("papers").arr() {
        let lean_mod = field(spec, "lean_mod")?;
        let (parents, children) = (spec.at("parents").str_list(), spec.at("children").str_list());
        let theorems = spec.at("theorems").str_list();
        let mut v: BTreeMap<&str, String> = BTreeMap::new();
        put_fields(&mut v, spec, &WAVE_FIELDS)?;
        v.insert("negative_controls", field(spec, "negative_controls")?);
        let thm_yaml = theorems.iter().map(|t| format!("  - \"{lean_mod}.{t}\"")).collect::<Vec<_>>().join("\n");
        let thm_md = theorems.iter().map(|t| format!("- `{lean_mod}.{t}`")).collect::<Vec<_>>().join("\n");
        if second {
            let block = |items: &[String]| if items.is_empty() { " []".to_string() } else { format!("\n{}", yaml_list(items)) };
            v.insert("parents_str", block(&parents));
            v.insert("children_str", block(&children));
            v.insert("theorems_str", thm_yaml);
            v.insert("theorems_list_md", thm_md);
            v.insert("parents_md", if parents.is_empty() { "None (Initial)".into() } else { parents.join(", ") });
            v.insert("children_md", if children.is_empty() { "None (Terminal)".into() } else { children.join(", ") });
            v.insert("lean_path", lean_mod.replace('.', "/"));
        } else {
            v.insert("parents_yaml", yaml_list(&parents));
            v.insert("children_yaml", yaml_list(&children));
            v.insert("theorems_yaml", thm_yaml);
            v.insert("theorems_md", thm_md);
            v.insert("parents_join", parents.join(", "));
            v.insert("children_join", children.join(", "));
            v.insert("lean_last", lean_mod.rsplit('.').next().unwrap_or("").to_string());
        }
        let content = fill(&template, &v)?;
        let filename = field(spec, "filename")?;
        if let Some(word) = wave_forbidden_word(&content) {
            return Err(format!("Forbidden word '{word}' found in {filename}!"));
        }
        out.push(Paper { rel_path: format!("dag/derivations/06_wdp/{filename}"), content });
    }
    Ok(out)
}

/// The 36 WDP wave 1 papers of `dag/derivations/06_wdp/`.
pub fn wdp_wave1() -> Result<Vec<Paper>, String> {
    wave(include_str!("../data/wdp_wave1_papers.json"), include_str!("../data/wdp_wave1_template.txt"), false)
}

/// The 25 WDP wave 2 (canonical chapter) papers of `dag/derivations/06_wdp/`.
pub fn wdp_wave2() -> Result<Vec<Paper>, String> {
    wave(include_str!("../data/wdp_wave2_papers.json"), include_str!("../data/wdp_wave2_template.txt"), true)
}

// ---------------------------------------------------------------- DER-01..86 and TFQ-0679..0702

const SANITIZE: [(&str, &str); 29] = [
    ("proves", "establishes"),
    ("prove", "establish"),
    ("proved", "established"),
    ("proving", "establishing"),
    ("guarantees", "ensures under declared assumptions"),
    ("guarantee", "ensure under declared assumptions"),
    ("guaranteed", "ensured under declared assumptions"),
    ("guaranteeing", "ensuring under declared assumptions"),
    ("mathematically verifies", "checks in this formal model"),
    ("mathematically verify", "check in this formal model"),
    ("mathematically verified", "checked in this formal model"),
    ("mathematical verification", "formal model check"),
    ("fundamentally", "structurally"),
    ("true intelligence", "established"),
    ("impossible", "infeasible"),
    ("universal", "general"),
    ("flawless", "exact"),
    ("flawlessly", "exact"),
    ("perfectly", "exact"),
    ("clearly", "explicitly"),
    ("obviously", "explicitly"),
    ("simply", "directly"),
    ("merely", "solely"),
    ("weaponized", "instrumented"),
    ("metaphysics", "speculative framing"),
    ("metaphysical", "speculative"),
    ("ontology", "carrier typing"),
    ("philosophy", "methodology"),
    ("philosophical", "methodological"),
];

/// Replace each forbidden phrase by its fixed substitute (capitalised when the phrase was);
/// an error when a forbidden phrase remains afterwards.
pub fn sanitize_hygiene(text: &str) -> Result<String, String> {
    let alts: Vec<&str> = SANITIZE.iter().map(|(k, _)| *k).collect();
    let cleaned = substitute(text, &alts, |w| {
        let low = w.to_lowercase();
        let rep = SANITIZE.iter().find(|(k, _)| *k == low).map_or("established", |(_, r)| r);
        if w.chars().next().map_or(false, char::is_uppercase) {
            capitalize(rep)
        } else {
            rep.to_string()
        }
    });
    if search(&cleaned, &alts).is_some() {
        return Err(format!("Unresolved forbidden word in: {cleaned}"));
    }
    Ok(cleaned)
}

/// Lower case, runs of other characters to `_`, trimmed, at most 64 characters.
pub fn slugify(text: &str) -> String {
    let mut out = String::new();
    for c in text.to_lowercase().chars() {
        if c.is_ascii_lowercase() || c.is_ascii_digit() {
            out.push(c);
        } else if !out.ends_with('_') {
            out.push('_');
        }
    }
    let trimmed: String = out.trim_matches('_').chars().take(64).collect();
    trimmed.trim_matches('_').to_string()
}

struct Tiers {
    oracle: String,
    unit: String,
    integration: String,
    e2e: String,
    mutation: String,
}

fn tiers(spec: &J) -> Result<Tiers, String> {
    Ok(Tiers {
        oracle: field(spec, "python_oracle")?,
        unit: field(spec, "unit")?,
        integration: field(spec, "integration")?,
        e2e: field(spec, "e2e")?,
        mutation: field(spec, "mutation")?,
    })
}

struct Render<'a> {
    nid: &'a str,
    code: &'a str,
    title_slug: &'a str,
    title_human: String,
    stage: &'a str,
    parents: Vec<String>,
    children: Vec<String>,
    ledger_rows: Vec<String>,
    /// `None` only for the node without a Lean module (DER-20).
    lean: Option<(&'a str, String)>,
    lean_theorems: Vec<String>,
    tiers: &'a Tiers,
    statement: String,
    admissions: Vec<String>,
}

fn render_paper(template: &str, r: &Render) -> Result<String, String> {
    let t = r.tiers;
    let ticked = |items: &[String]| items.iter().map(|x| format!("`{x}`")).collect::<Vec<_>>().join(", ");
    let mut v: BTreeMap<&str, String> = BTreeMap::new();
    v.insert("nid", r.nid.into());
    v.insert("code", r.code.into());
    v.insert("title_slug", r.title_slug.into());
    v.insert("title_human", r.title_human.clone());
    v.insert("stage", r.stage.into());
    v.insert("status", "DERIVED".into());
    v.insert("node_uuid", uuid5_dns(&format!("omega_codex.{}", r.nid)));
    v.insert("parents_yaml", if r.parents.is_empty() { "  - \"OWE-01\"".into() } else { yaml_list(&r.parents) });
    v.insert("children_block", if r.children.is_empty() { "children: []".into() } else { format!("children:\n{}", yaml_list(&r.children)) });
    v.insert("ledger_yaml", yaml_list(&r.ledger_rows));
    v.insert("adm_str", if r.admissions.is_empty() { "`S0_lean_core_host`".into() } else { ticked(&r.admissions) });
    v.insert("python_oracle", t.oracle.clone());
    v.insert("unit_test", t.unit.clone());
    v.insert("integration_test", t.integration.clone());
    v.insert("e2e_test", t.e2e.clone());
    v.insert("mutation_test", t.mutation.clone());
    v.insert("statement", r.statement.clone());
    v.insert("parents_md", if r.parents.is_empty() { "`OWE-01`".into() } else { ticked(&r.parents) });
    v.insert("children_md", if r.children.is_empty() { "Terminal / leaf verification node in stage.".into() } else { ticked(&r.children) });
    let (oracle, unit) = (&t.oracle, &t.unit);
    match &r.lean {
        None => {
            let rec_rel = "migration_inventory.json";
            v.insert("lean_module", "NONE".into());
            v.insert("thms_block", "lean_theorems: []".into());
            v.insert("lean_rel", "NONE (Python-verified historical seed hash-manifest baseline)".into());
            v.insert("rec_rel", rec_rel.into());
            v.insert("thm_bullets", "- None (`lean_module: null` in `dag/derivation_dag.json`; classified as `NON_PERFECTED` in `dag/tripartite_correspondence_audit.json`).".into());
            v.insert(
                "axiom_section",
                "Node `DER-20` is a Python-verified historical archive hash-manifest baseline without a Lean 4 formalization (`lean_module: null` in `dag/derivation_dag.json`). Integrity is checked by `scripts/verify_genesis_record.py` against `migration_inventory.json` and `SHA256SUMS`.".into(),
            );
            v.insert("carrier_domain", "Finite historical archive manifest entries and SHA-256 cryptographic digests in `migration_inventory.json` and `SHA256SUMS`.".into());
            v.insert("governing_obligation", format!("Check the cryptographic hash-manifest baseline in `{oracle}` against `migration_inventory.json` and `SHA256SUMS`."));
            v.insert("supports_claim", format!("The archive manifest integrity checks in `{oracle}` across the 25 historical seed answers and 9 conversations."));
            v.insert(
                "narrow_claim",
                format!("In the Python manifest verification harness (`{oracle}`) and matching unit test suite (`{unit}`), all recorded seed archive SHA-256 digests match `migration_inventory.json`."),
            );
            v.insert(
                "falsification_boundary",
                format!("This baseline would be falsified by any SHA-256 digest mismatch or missing seed archive entry reported by `{oracle}` against `{rec_rel}`."),
            );
        }
        Some((module, rec_rel)) => {
            let lean_rel = format!("lean4/{}.lean", module.replace('.', "/"));
            let count = r.lean_theorems.len();
            v.insert("lean_module", module.to_string());
            v.insert("thms_block", format!("lean_theorems:\n{}", yaml_list(&r.lean_theorems)));
            v.insert("rec_rel", rec_rel.clone());
            v.insert("thm_bullets", r.lean_theorems.iter().map(|x| format!("- `{x}`")).collect::<Vec<_>>().join("\n"));
            v.insert(
                "axiom_section",
                format!("All declarations in `{module}` are compiled under Lean 4.33.0 core without Mathlib and audited via `#print axioms`. The allowed axiom footprint is restricted to `propext` and `Quot.sound`, with zero occurrences of `sorryAx` or `Classical.choice`."),
            );
            v.insert("carrier_domain", format!("Finite discrete types and exact integer or rational arithmetic over declared structures in `{module}`."));
            v.insert(
                "governing_obligation",
                format!("Establish and check the invariant declarations in `{module}` (`{lean_rel}`) with zero placeholders, zero `Classical.choice`, and exact correspondence against `{oracle}`."),
            );
            v.insert(
                "supports_claim",
                format!("The formal properties established by `{module}` (`{count}` checked declaration(s)) and the executable checks in `{oracle}` within the declared finite discrete model."),
            );
            v.insert(
                "narrow_claim",
                "In the constructive Lean 4.33.0 kernel (using at most `propext` and `Quot.sound`) and matching Python/Rust test harnesses, the stated finite-carrier relations hold across all tested configurations.".into(),
            );
            v.insert(
                "falsification_boundary",
                format!("This derivation would be falsified by exhibiting a finite carrier instance satisfying the declared premises of `{module}` for which the target invariant fails in `{oracle}`, or by a receipt hash mismatch in `{rec_rel}`."),
            );
            v.insert("lean_rel", lean_rel);
        }
    }
    sanitize_hygiene(&fill(template, &v)?)
}

fn read_json(root: &Path, rel: &str) -> Result<J, String> {
    let path = root.join(rel);
    let text = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    pyjson::parse(&text).map_err(|e| format!("{}: {e}", path.display()))
}

/// The DER-01..DER-86 papers (stage 01_pregenesis for DER-01..30 and DER-86, 06_wdp for the
/// rest) from the DAG at `root`, and the TFQ-0679..TFQ-0702 papers from the stored table.
///
/// The receipt path of a Lean module is read from the DAG's `lean_inventory`; the Python
/// original took it from the `RECEIPTS` table of `scripts/check_primitive_difference.py`,
/// which agreed with the inventory on every module the DAG lists.
pub fn all_missing(root: &Path) -> Result<Vec<Paper>, String> {
    let table = data(include_str!("../data/all_missing_derivation_papers.json"));
    let template = lf(include_str!("../data/all_missing_template.txt"));
    let dag = read_json(root, "dag/derivation_dag.json")?;
    let nodes = dag.at("nodes").arr();
    let node_by_id = |id: &str| nodes.iter().find(|n| n.at("id").as_str() == Some(id));
    let receipt_of = |module: &str| -> Result<String, String> {
        dag.at("lean_inventory")
            .arr()
            .iter()
            .find(|e| e.at("module").as_str() == Some(module))
            .and_then(|e| e.at("receipt").as_str())
            .map(str::to_string)
            .ok_or_else(|| format!("Lean module {module:?} has no receipt in the DAG lean_inventory"))
    };
    let mut parents_map: BTreeMap<&str, Vec<String>> = BTreeMap::new();
    let mut children_map: BTreeMap<&str, Vec<String>> = BTreeMap::new();
    for e in dag.at("edges").arr() {
        let (Some(u), Some(w)) = (e.at("from").as_str(), e.at("to").as_str()) else { continue };
        if node_by_id(u).is_some() && node_by_id(w).is_some() {
            let ps = parents_map.entry(w).or_default();
            if !ps.iter().any(|x| x == u) {
                ps.push(u.to_string());
            }
            let cs = children_map.entry(u).or_default();
            if !cs.iter().any(|x| x == w) {
                cs.push(w.to_string());
            }
        }
    }
    let default_tiers = Tiers {
        oracle: "scripts/verify_genesis_record.py".into(),
        unit: "code/python/tests/unit/test_genesis_and_sn_unit.py".into(),
        integration: "code/python/tests/integration/test_lean_receipt_replay.py".into(),
        e2e: "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py".into(),
        mutation: "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py".into(),
    };
    let mut out = Vec::new();

    // 1. DER-01 .. DER-86
    for num in 1..87 {
        let nid = format!("DER-{num:02}");
        let Some(node) = node_by_id(&nid) else { continue };
        let is_pregen = num <= 30 || num == 86;
        let stage = if is_pregen { "01_pregenesis" } else { "06_wdp" };
        let code = field(node, "code")?;
        let title_slug = slugify(&code);
        let arts = node.at("artifacts");
        let (raw_mod, raw_thms) = (arts.at("lean_module"), arts.at("lean_theorems"));
        let bound_tiers;
        let (lean, lean_theorems, node_tiers) = if nid == "DER-20" {
            if !raw_mod.is_null() {
                return Err(format!("Expected DER-20 lean_module to be None in DAG, got {}", pyjson::py_repr(raw_mod)));
            }
            (None, Vec::new(), &default_tiers)
        } else {
            let module = raw_mod.as_str().filter(|m| !m.is_empty()).ok_or_else(|| format!("Node {nid} is missing required lean_module in dag/derivation_dag.json"))?;
            if !matches!(raw_thms, J::Arr(a) if !a.is_empty()) {
                return Err(format!("Node {nid} is missing required lean_theorems in dag/derivation_dag.json"));
            }
            let binding = table
                .at("der_lean_module_bindings")
                .get(module)
                .ok_or_else(|| format!("Node {nid} lean_module {module:?} has no binding in DER_LEAN_MODULE_BINDINGS"))?;
            bound_tiers = tiers(binding)?;
            (Some((module, receipt_of(module)?)), raw_thms.str_list(), &bound_tiers)
        };
        let list_or = |key: &str, default: &str| match node.get(key) {
            Some(x) => x.str_list(),
            None => vec![default.to_string()],
        };
        let content = render_paper(
            &template,
            &Render {
                nid: &nid,
                code: &code,
                title_slug: &title_slug,
                title_human: sanitize_hygiene(&field(node, "title")?)?,
                stage,
                parents: parents_map.get(nid.as_str()).cloned().unwrap_or_default(),
                children: children_map.get(nid.as_str()).cloned().unwrap_or_default(),
                ledger_rows: list_or("research_map_refs", "N00"),
                lean,
                lean_theorems,
                tiers: node_tiers,
                statement: sanitize_hygiene(&field(node, "statement")?)?,
                admissions: list_or("unpriced_inputs_or_admissions", "S0_lean_core_host"),
            },
        )?;
        out.push(Paper { rel_path: format!("dag/derivations/{stage}/der_{num:02}_{title_slug}.md"), content });
    }

    // 2. TFQ-0679 .. TFQ-0702: the 24 separately registered Lean modules, chained per stage
    let specs = table.at("new_24_specs").arr();
    let ids_of = |stage: &str| -> Vec<String> { specs.iter().filter(|sp| sp.at("stage").as_str() == Some(stage)).filter_map(|sp| sp.at("id").as_str().map(str::to_string)).collect() };
    let (po_ids, wdp_ids) = (ids_of("03_finite_obstruction"), ids_of("06_wdp"));
    for spec in specs {
        let (nid, stage, module, title_slug) = (field(spec, "id")?, field(spec, "stage")?, field(spec, "lean_module")?, field(spec, "title_slug")?);
        let num = nid.split('-').nth(1).ok_or_else(|| format!("bad node id {nid}"))?;
        let rec_rel = receipt_of(&module)?;
        let rec = read_json(root, &rec_rel)?;
        let thm_names: Vec<String> = rec.at("dependencies").items().iter().map(|(k, _)| k.clone()).collect();
        let (ids, first_parent, ledger) = if stage == "03_finite_obstruction" { (&po_ids, "DER-09", "PO-EXT") } else { (&wdp_ids, "TFQ-0678", "WDP-EXT") };
        let idx = ids.iter().position(|x| *x == nid).ok_or_else(|| format!("{nid} is not in its stage list"))?;
        let stmt = format!(
            "{} Constructively formalized in Lean 4.33.0 module {module} across {} checked declaration(s): {}{}.",
            field(spec, "description")?,
            thm_names.len(),
            thm_names.iter().take(6).cloned().collect::<Vec<_>>().join(", "),
            if thm_names.len() > 6 { "..." } else { "" }
        );
        let spec_tiers = tiers(spec)?;
        let content = render_paper(
            &template,
            &Render {
                nid: &nid,
                code: &field(spec, "code")?,
                title_slug: &title_slug,
                title_human: title_slug.split('-').map(capitalize).collect::<Vec<_>>().join(" "),
                stage: &stage,
                parents: vec![if idx == 0 { first_parent.to_string() } else { ids[idx - 1].clone() }],
                children: ids.get(idx + 1).cloned().into_iter().collect(),
                ledger_rows: vec![format!("{ledger}-{:02}", idx + 1)],
                lean: Some((&module, rec_rel)),
                lean_theorems: thm_names,
                tiers: &spec_tiers,
                statement: stmt,
                admissions: vec!["S0_lean_core_host".into()],
            },
        )?;
        out.push(Paper { rel_path: format!("dag/derivations/{stage}/tfq_{num}_{}.md", slugify(&title_slug)), content });
    }
    Ok(out)
}
