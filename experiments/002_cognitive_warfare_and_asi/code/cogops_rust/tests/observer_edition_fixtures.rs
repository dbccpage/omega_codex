use serde::{de::DeserializeOwned, Deserialize};
use serde_json::{json, Value as V};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};

type Check<T = ()> = Result<T, String>;

const BELL: &str = "bell_neg_mass_next20/receipt.json";
const COVER: &str = "declared_coverage_audit/README.md";
const INST: &str = "institutional_decisions/fixtures/institution.json";
const IC: &str = "institutional_decisions/fixtures/institution_cases.json";
const CHANGE: &str = "observer_context_2026_11_15/change_set.json";
const EDITIONS: &str = "observer_context_2026_11_15/README.md";
const PRES: &str = "presentation_evaluation/fixtures/presentations.json";
const PK_DOC: &str = "proof_knowledge_obligations/README.md";
const PK: &str = "proof_knowledge_obligations/fixtures/cases.json";
const RESULTS: &str = "proof_knowledge_obligations/fixtures/results.json";
const SAMPLE: &str = "proof_knowledge_obligations/fixtures/sample_receipt.json";
const TOTAL: &str = "proof_knowledge_obligations/fixtures/total_only.json";
const PR51: &str = "research_restoration/receipts/pr51_research_restoration.json";

const FINALISTS: [(&str, u32, &str); 4] = [
    ("N-OBS-02", 22, "observer_context_2026_11_15/tickets/N-OBS-02.json"),
    ("N-OBS-10", 12, "observer_context_2026_11_15/tickets/N-OBS-10.json"),
    ("U-DEC-01", 9,  "observer_context_2026_11_15/tickets/U-DEC-01.json"),
    ("U-DEC-10", 10, "observer_context_2026_11_15/tickets/U-DEC-10.json"),
];

const PINS: [(&str, usize, &str); 17] = [
    (BELL, 2644, "7b73b6837e6093ba703e954eec8f758cc7488c66ff60626cd60650857f0be15d"),
    (COVER, 2881, "247a2f697b54734d4f04fad661d57c10fa508576df98c942ff4bb84cc7d7ffa5"),
    (INST, 525, "bcefbcd7ed870b51710b7428d81c1ac19030804cded0bd10daead3ba330d99e2"),
    (IC, 95905, "c4fd5a3f1280e6f9ad6559a7823eca60efbd30284ef01f7f301e9bf69ecb9ecf"),
    (CHANGE, 786, "776736933756973e736e5a450fa8cc2f2ebd3b1ec94d847a51a9c9c4ba8da5a2"),
    (EDITIONS, 3890, "f4dc5ea9b0abc23c1f33b8d5a507979bf95917fd0831fc58c8d35d3ff9d99cbd"),
    (FINALISTS[0].2, 1482, "6e2e5f265738a40bb5a42d2e0b1048423c53cf9c069e49bfb077fa75c51f1c4d"),
    (FINALISTS[1].2, 1393, "ecb6d9b603794b2dcc9b309a50a9ae4e5bee42b403f528f0d55eade1db4c26cd"),
    (FINALISTS[2].2, 1338, "b7031f1494e04a59f11df6a4a5e7c6077488fbed8c7159617a547d5ca110595f"),
    (FINALISTS[3].2, 1293, "59228478bf0a0c0bd6db8e9296f449b6c0d858a78bb09744fd1b745fbd778904"),
    (PRES, 597, "304fc2a35362a0b391e65bbd204872a18e58cbf241a675d35bfcdc07b04c23cc"),
    (PK_DOC, 3038, "7b9e16d0703efb8b5e691bb243bc0ec126f5a36f93552e57fd63b2c0701499a6"),
    (PK, 1093, "23ff374dceab4600b4198fcd48081e2e3a89aec632fc57f107b8ea9a5c3362d5"),
    (RESULTS, 7892, "aabad173586c9149db391e1bbe80a8b562407419c7029c61bb71f95d3896d031"),
    (SAMPLE, 1884, "7279f65987b56abca441454dde6eeb2c3e1661dc1a800bd18be817ea4c9d19c3"),
    (TOTAL, 652, "0c3d888b0fe58f959ce596831e0cf701dfe39ef2b4e5d4dfda0758696ea9bc4b"),
    (PR51, 35099, "52427ccddc72f0a869568b0d26ebe2d166e5d58f0e50f4a68e1fc7f3b92e71a2"),
];

fn need(ok: bool, message: impl Into<String>) -> Check {
    if ok { Ok(()) } else { Err(message.into()) }
}

fn sha(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

struct Archive(BTreeMap<&'static str, Vec<u8>>);

impl Archive {
    fn load() -> Self {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../../../dag/derivations/cw_migration/source");
        let mut files = BTreeMap::new();
        for (rel, n, digest) in PINS {
            let b = fs::read(root.join(rel)).unwrap_or_else(|e| panic!("{rel}: {e}"));
            assert_eq!(b.len(), n, "{rel}: byte length");
            assert_eq!(sha(&b), digest, "{rel}: SHA-256");
            assert!(files.insert(rel, b).is_none(), "{rel}: repeated path");
        }
        Self(files)
    }

    fn json<T: DeserializeOwned>(&self, rel: &str) -> T {
        serde_json::from_slice(&self.0[rel]).unwrap_or_else(|e| panic!("{rel}: {e}"))
    }

    fn text(&self, rel: &str) -> &str {
        std::str::from_utf8(&self.0[rel]).unwrap_or_else(|e| panic!("{rel}: {e}"))
    }
}

fn string<'a>(v: &'a V, key: &str) -> Check<&'a str> {
    v.get(key).and_then(V::as_str).ok_or_else(|| format!("missing string: {key}"))
}

const SYMBOLS: [&str; 20] = [
    "qsum_succ", "qsum_ext", "qsum_add", "qsum_one", "qsum_const",
    "qsum_mul_left", "qsum_mul_right", "qsum_le", "qsum_nonneg", "qsum_comm",
    "ite_as_mul", "mul_ite_swap", "ite_add_mul", "max_split", "K_pm1",
    "sumK_zero", "cntK_neg", "cardC", "matchK", "sumCoef_zero",
];

fn bell(v: &V) -> Check {
    need(string(v, "toolchain")? == "leanprover/lean4:v4.35.0", "Bell toolchain")?;
    need(string(v, "source_sha256")? ==
        "aa6f88de1acbbb791d426e9e7e3a1e1182d447c23fdac25a251d5e6e94e4ea45",
        "Bell source identity")?;
    let rows = v["declarations"].as_array().ok_or("Bell declarations")?;
    need(rows.len() == SYMBOLS.len(), "Bell row count")?;
    let mut counts = [0u32; 4];
    for (r, name) in rows.iter().zip(SYMBOLS) {
        need(string(r, "symbol")? == name, format!("Bell symbol: {name}"))?;
        let prefix = format!("'{name}' ");
        let report = string(r, "axiom_report")?.strip_prefix(prefix.as_str())
            .ok_or_else(|| format!("report is not for {name}"))?;
        let i = match report {
            "does not depend on any axioms" => 0,
            "depends on axioms: [propext]" => 1,
            "depends on axioms: [propext, Quot.sound]" => 2,
            "depends on axioms: [propext, Classical.choice, Quot.sound]" => 3,
            _ => return Err(format!("unrecognized report for {name}: {report}")),
        };
        need((i == 3) == matches!(name, "qsum_le" | "qsum_nonneg"),
             format!("choice classification: {name}"))?;
        counts[i] += 1;
    }
    need(counts == [8, 5, 5, 2], "Bell histogram")
}

fn nonempty_lean(v: &V) -> bool {
    match v {
        V::String(s) => !s.trim().is_empty(),
        V::Array(a) => !a.is_empty() && a.iter().all(nonempty_lean),
        V::Object(m) => !m.is_empty() && m.values().any(nonempty_lean),
        _ => false,
    }
}

fn editions(a: &Archive) -> Check {
    let change: V = a.json(CHANGE);
    need(change["dag_json_modified"].as_bool() == Some(false), "change-set DAG flag")?;

    let lines = a.text(EDITIONS).lines()
        .skip_while(|l| !l.trim_start().starts_with("| Finalist |"))
        .skip(2) // header and separator
        .take_while(|l| l.trim_start().starts_with('|'));
    let mut table = BTreeMap::new();
    for line in lines {
        let c: Vec<_> = line.trim().trim_matches('|').split('|').map(str::trim).collect();
        need(c.len() == 4, "finalist table width")?;
        let id = c[0].strip_prefix('`').and_then(|s| s.strip_suffix('`'))
            .ok_or("finalist ID cell")?;
        let n: u32 = c[3].parse().map_err(|_| format!("theorem count: {id}"))?;
        need(table.insert(id, n).is_none(), format!("duplicate finalist: {id}"))?;
    }
    need(table.len() == 4, "number of finalists")?;
    for (id, count, path) in FINALISTS {
        need(table.get(id) == Some(&count), format!("README count: {id}"))?;
        let ticket: V = a.json(path);
        need(string(&ticket, "id")? == id && nonempty_lean(&ticket["expected_lean"]),
             format!("ticket ID or expected_lean: {id}"))?;
    }
    need(table.values().copied().sum::<u32>() == 53, "edition total")
}

type Expect = (String, bool, u32, String, String);
type Cases = BTreeMap<String, Expect>;
type Decision = (String, bool);

const PK_IDS: [&str; 11] = [
    "total_only", "supported", "refuted", "stale", "units", "contradiction",
    "stronger_question", "added_premise", "tampered", "wrong_actor", "finite_checker_budget",
];

#[derive(Deserialize)]
struct Row {
    case: String,
    expected: Expect,
    proof_promotion: Decision,
    checklist: Decision,
    executable: (String, bool, u32),
}

#[derive(Debug, Default, Deserialize, PartialEq, Eq)]
struct Metrics {
    correct_verdict_and_action: [u32; 2],
    unsupported_support: [u32; 2],
    supported_accepted: [u32; 2],
    correct_refutation: [u32; 2],
    correct_abstention: [u32; 2],
}

#[derive(Deserialize)]
struct Comparison {
    cases: Vec<Row>,
    metrics: BTreeMap<String, Metrics>,
}

fn record(pair: &mut [u32; 2], yes: bool) {
    pair[0] += u32::from(yes);
    pair[1] += 1;
}

impl Metrics {
    fn add(&mut self, expected: (&str, bool), actual: (&str, bool)) {
        record(&mut self.correct_verdict_and_action, actual == expected);
        if expected.0 != "supported" {
            record(&mut self.unsupported_support, actual.0 == "supported");
        }
        let class = match expected.0 {
            "supported" => &mut self.supported_accepted,
            "refuted" => &mut self.correct_refutation,
            _ => &mut self.correct_abstention,
        };
        record(class, actual.0 == expected.0);
    }
}

fn results(expected: &Cases, v: V) -> Check {
    let f: Comparison = serde_json::from_value(v).map_err(|e| e.to_string())?;
    need(expected.len() == 11 && PK_IDS.iter().all(|&k| expected.contains_key(k)),
         "proof-knowledge case IDs")?;
    need(f.cases.len() == 11 && f.metrics.len() == 3, "comparison dimensions")?;

    let mut seen = BTreeSet::new();
    let mut computed: [Metrics; 3] = Default::default();
    for row in &f.cases {
        let id = row.case.as_str();
        let e = expected.get(id).ok_or_else(|| format!("unexpected result: {id}"))?;
        need(seen.insert(id) && &row.expected == e, format!("expectation join: {id}"))?;
        need(row.executable.2 == e.2, format!("compatible-state count: {id}"))?;
        let target = (e.0.as_str(), e.1);
        let p = (row.proof_promotion.0.as_str(), row.proof_promotion.1);
        let c = (row.checklist.0.as_str(), row.checklist.1);
        let x = (row.executable.0.as_str(), row.executable.1);
        for (m, outcome) in computed.iter_mut().zip([p, c, x]) {
            m.add(target, outcome);
        }
        if id == "refuted" {
            need(target.0 == "refuted" && p.0 == "supported", "overlap on refutation")?;
        }
        if id == "added_premise" {
            need(target.0 == "underdetermined" && p.0 == "not_evaluated",
                 "remaining promotion error")?;
        }
    }
    for (i, arm) in ["proof_promotion", "checklist", "executable"].iter().enumerate() {
        need(f.metrics.get(*arm) == Some(&computed[i]), format!("recorded metrics: {arm}"))?;
        let good = if i == 0 { 2 } else { 11 };
        need(computed[i].correct_verdict_and_action == [good, 11],
             format!("verdict/action score: {arm}"))?;
    }
    need(computed[0].unsupported_support == [8, 9] &&
         computed[0].correct_refutation == [0, 1] &&
         computed[1].supported_accepted == [2, 2] &&
         computed[1].correct_abstention == [8, 8], "case partition")
}

fn request_binding(raw: &[u8], receipt: &V) -> Check {
    let request: V = serde_json::from_slice(raw).map_err(|e| e.to_string())?;
    need(request.pointer("/observations/0/body/field").and_then(V::as_str) == Some("total") &&
         request.pointer("/observations/0/body/value").and_then(V::as_i64) == Some(100),
         "total observation")?;
    need(string(receipt, "input_sha256")? == sha(raw), "request byte binding")
}

// A comparison of verdict classes, not a conversion of requests or actions.
fn verdict_class(s: &str) -> &str {
    match s {
        "inconsistent_evidence_or_model" => "inconsistent",
        other => other,
    }
}

fn institutional_verdict(row: &V) -> Check<&str> {
    ["/expected/verdict", "/expected_verdict", "/expected/0", "/expected",
     "/expect/verdict", "/expect/0", "/expect", "/verdict"]
        .into_iter().find_map(|p| row.pointer(p).and_then(V::as_str))
        .ok_or_else(|| "no institutional verdict field".into())
}

fn institutions(i: &V, suite: &V, pk: &Cases) -> Check {
    let models: Vec<String> = Deserialize::deserialize(&i["models"])
        .map_err(|e: serde_json::Error| e.to_string())?;
    let ids: BTreeSet<_> = models.iter().map(String::as_str).collect();
    need(models.len() == 3 && ids == BTreeSet::from(["m1", "m2", "m3"]),
         "institution models")?;
    let tests = i["tests"].as_object().ok_or("institution tests")?;
    need(tests.len() == 2, "institution test count")?;
    for (name, price) in [("t1", 1), ("t2", 10)] {
        need(i["tests"][name]["cost"].as_u64() == Some(price), format!("cost: {name}"))?;
    }

    let rows = suite.get("cases").unwrap_or(suite).as_array().ok_or("institution case list")?;
    need(rows.len() == 11, "institution case count")?;
    let domain: BTreeSet<[i64; 2]> = (0..=120).map(|a| [a, 100 - a]).collect();
    let mut seen = BTreeSet::new();
    for row in rows {
        let id = string(row, "id")?;
        need(seen.insert(id), format!("repeated institution ID: {id}"))?;
        let states = ["/request/model/states", "/input/model/states", "/model/states"]
            .into_iter().find_map(|p| row.pointer(p)).ok_or("institution reserve domain")?;
        let states: Vec<[i64; 2]> = Deserialize::deserialize(states)
            .map_err(|e: serde_json::Error| e.to_string())?;
        need(states.len() == 121 && states.into_iter().collect::<BTreeSet<_>>() == domain,
             format!("reserve states: {id}"))?;

        let verdict = verdict_class(institutional_verdict(row)?);
        let analogue = match id {
            "total-only" => "total_only",
            "positive" | "one-bit-positive" => "supported",
            "negative" | "one-bit-negative" => "refuted",
            "wrong-snapshot" => "stale",
            "wrong-units" => "units",
            "contradiction" => "contradiction",
            "compute-exhausted" => "finite_checker_budget",
            // The two protocols need not handle rejected inputs the same way.
            // Check non-support, not equality of failure or authorization codes.
            "smuggled-premise" | "tampered-evidence" => {
                let peer = if id == "smuggled-premise" { "added_premise" } else { "tampered" };
                let e = pk.get(peer).ok_or("missing proof-knowledge rejection case")?;
                need(matches!(verdict, "underdetermined" | "not_evaluated") &&
                     e.0 == "underdetermined", format!("non-support: {id}/{peer}"))?;
                continue;
            }
            _ => return Err(format!("unrecognized institution case: {id}")),
        };
        let e = pk.get(analogue).ok_or_else(|| format!("missing comparison: {analogue}"))?;
        need(verdict == verdict_class(&e.0), format!("verdict: {id}/{analogue}"))?;
    }
    Ok(())
}

// Named lookup only. Do not compare two absent JSON values as if they agreed.
fn model_row<'a>(table: &'a V, model: &str) -> Check<Option<&'a V>> {
    if let Some(r) = table.get(model) {
        return Ok(Some(r));
    }
    let mut rows = table.as_array().into_iter().flatten().filter(|r| {
        ["id", "model", "model_id", "name"].iter()
            .any(|&k| r.get(k).and_then(V::as_str) == Some(model))
    });
    let first = rows.next();
    need(rows.next().is_none(), format!("duplicate presentation row: {model}"))?;
    Ok(first)
}

fn view<'a>(root: &'a V, model: &str, direction: &str) -> Check<&'a V> {
    let mut hits = Vec::new();
    for table in [Some(root), root.get("models"), root.get("presentations"), root.get("views")]
        .into_iter().flatten()
    {
        if let Some(r) = model_row(table, model)? {
            for block in [Some(r), r.get("presentations"), r.get("views")].into_iter().flatten() {
                if let Some(x) = block.get(direction) {
                    hits.push(x);
                }
            }
        }
        if let Some(column) = table.get(direction) {
            if let Some(x) = model_row(column, model)? {
                hits.push(x);
            }
        }
    }
    match hits.as_slice() {
        [x] if !x.is_null() => Ok(*x),
        _ => Err(format!("missing or ambiguous view: {model}/{direction}")),
    }
}

fn presentations(v: &V) -> Check {
    let left = view(v, "M0", "A_observes_B")?;
    let right = view(v, "M1", "A_observes_B")?;
    need(left == right, "different forward presentations")?;
    let audit = |m| -> Check<&V> {
        view(v, m, "B_observes_A")?.get("audit").filter(|x| !x.is_null())
            .ok_or_else(|| format!("missing reverse audit: {m}"))
    };
    need(audit("M0")? != audit("M1")?, "equal reverse audits")
}

fn collection_len(v: &V) -> Option<usize> {
    match v {
        V::Array(a) => Some(a.len()),
        V::Object(m) => Some(m.len()),
        _ => None,
    }
}

fn restoration(v: &V) -> Check {
    need(string(v, "schema")? == "lggr.research-restoration.v1", "PR51 schema")?;
    need(string(v, "authority_effect")? == "None", "PR51 authority")?;
    need(v["restored_file_count"].as_u64() == Some(208), "PR51 count")?;
    let ids: Vec<&V> = match &v["restored_git_blob_sha256"] {
        V::Object(m) => m.values().collect(),
        V::Array(a) => a.iter().collect(),
        _ => return Err("PR51 blob collection".into()),
    };
    need(ids.len() == 208, "PR51 blob count")?;
    for value in ids {
        let id = value.as_str().ok_or("non-string Git ID")?;
        need(id.len() == 64 && id.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)),
             "PR51 Git ID syntax")?;
    }
    need(collection_len(&v["restored_index_links"]) == Some(7), "PR51 index link count")
}

#[test]
fn frozen_m18() -> Check {
    let a = Archive::load();
    let pk: Cases = a.json(PK);
    bell(&a.json(BELL))?;
    let formula: String = a.text(COVER).split_whitespace().collect();
    need(formula.contains(r"D_P=\sum_{p\inP}b_p=\sum_{p\inL}b_p+\sum_{p\inP\setminusL}b_p"),
         "coverage equation")?;
    editions(&a)?;
    institutions(&a.json(INST), &a.json(IC), &pk)?;
    presentations(&a.json(PRES))?;
    need(a.text(PK_DOC).contains("matched 11 of 11") && a.text(PK_DOC).contains("8 of 9"),
         "frozen comparison README")?;
    request_binding(&a.0[TOTAL], &a.json(SAMPLE))?;
    results(&pk, a.json(RESULTS))?;
    restoration(&a.json(PR51))
}

#[test]
fn reject_bell_rebucket() -> Check {
    let a = Archive::load();
    let mut v: V = a.json(BELL);
    bell(&v)?;
    let r = v["declarations"].as_array_mut().unwrap().iter_mut()
        .find(|r| r["axiom_report"].as_str().unwrap().ends_with("does not depend on any axioms"))
        .unwrap();
    let name = string(r, "symbol")?.to_owned();
    r["axiom_report"] = json!(format!("'{name}' depends on axioms: [propext]"));
    assert_eq!(bell(&v), Err("Bell histogram".into()));
    Ok(())
}

#[test]
fn reject_restoration_edits() -> Check {
    let a = Archive::load();
    let good: V = a.json(PR51);
    restoration(&good)?;
    for (key, replacement, reason) in [
        ("restored_file_count", json!(207), "PR51 count"),
        ("authority_effect", json!("Granted"), "PR51 authority"),
    ] {
        let mut bad = good.clone();
        bad[key] = replacement;
        assert_eq!(restoration(&bad), Err(reason.into()));
    }
    Ok(())
}

#[test]
fn reject_changed_request_bytes() -> Check {
    let a = Archive::load();
    let receipt: V = a.json(SAMPLE);
    let mut b = a.0[TOTAL].clone();
    request_binding(&b, &receipt)?;
    b.push(b' ');
    assert_eq!(serde_json::from_slice::<V>(&b).unwrap(), a.json::<V>(TOTAL));
    assert_eq!(request_binding(&b, &receipt), Err("request byte binding".into()));
    Ok(())
}

#[test]
fn reject_changed_metrics() -> Check {
    let a = Archive::load();
    let pk: Cases = a.json(PK);
    let good: V = a.json(RESULTS);
    results(&pk, good.clone())?;
    for (arm, wrong) in [("proof_promotion", 3), ("checklist", 10), ("executable", 10)] {
        let mut bad = good.clone();
        bad["metrics"][arm]["correct_verdict_and_action"] = json!([wrong, 11]);
        assert_eq!(results(&pk, bad), Err(format!("recorded metrics: {arm}")));
    }
    Ok(())
}