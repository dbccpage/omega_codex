//! Regression tests for dag/tripartite_correspondence_audit.json and .md.
//!
//! These compare the stored audit with fixed expected figures and with the node
//! set of the DAG. They read what the audit records about each node (for
//! example `receipt_verified`); they do not recompute those fields.

use codex_check_common::{dag, dag_nodes, read_json, repo_path};
use checks_g09::textscan::first_whole_word_phrase;
use serde_json::{json, Value};
use std::collections::BTreeSet;

const JSON_PATH: &str = "dag/tripartite_correspondence_audit.json";
const MD_PATH: &str = "dag/tripartite_correspondence_audit.md";

const FORBIDDEN_PHRASES: [&str; 21] = [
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

fn audit() -> Value {
    assert!(repo_path(JSON_PATH).is_file(), "Missing JSON audit artifact at {JSON_PATH}");
    assert!(repo_path(MD_PATH).is_file(), "Missing Markdown audit artifact at {MD_PATH}");
    read_json(JSON_PATH).unwrap()
}

fn id_set(list: &Value) -> BTreeSet<String> {
    list.as_array().expect("a list").iter().map(|v| v.as_str().expect("an id").to_string()).collect()
}

#[test]
fn schema_and_summary_totals() {
    let audit = audit();
    assert_eq!(audit["schema_version"], "1.0.0");
    let summary = &audit["summary"];
    assert_eq!(summary["total_nodes"], 4164);
    assert_eq!(summary["perfected_count"], 780);
    assert_eq!(summary["conditionally_perfected_count"], 19);
    assert_eq!(summary["non_perfected_count"], 3365);
    assert_eq!(summary["bucket_counts"], json!({"DERIVED": 1463, "OWED": 2691, "IMAGINED": 10}));
    assert_eq!(summary["lean_formalized_total_theorems"], 21147);
    assert_eq!(summary["lean_formalized_total_modules"], 825);
    assert_eq!(summary["unique_rust_checks"], 660);
    assert_eq!(summary["facet_counts"]["gated_nodes"], 331);
    assert_eq!(summary["facet_counts"]["gated_execution_verified"], 192);
    assert_eq!(summary["facet_counts"]["gated_recorded_under_python"], 98);
    assert_eq!(summary["rust_verified"], true);
    // Source inventory at regeneration, including the imported Rust modules and standalone tests.
    assert_eq!(summary["rust_files_present"], 4374);
    assert_eq!(summary["rust_mechanized_nodes_count"], 460);
}

#[test]
fn node_set_parity_with_dag() {
    let audit = audit();
    let dag = dag().unwrap();
    let dag_ids: BTreeSet<String> = dag_nodes(&dag).iter().map(|n| n["id"].as_str().unwrap().to_string()).collect();
    let audit_ids: BTreeSet<String> =
        audit["nodes"].as_array().unwrap().iter().map(|n| n["id"].as_str().unwrap().to_string()).collect();
    assert_eq!(audit_ids, dag_ids);

    let perfected = id_set(&audit["perfected_nodes"]);
    let cond_perfected = id_set(&audit["conditionally_perfected_nodes"]);
    let non_perfected = id_set(&audit["non_perfected_nodes"]);

    assert_eq!(perfected.len(), 780);
    assert_eq!(cond_perfected.len(), 19);
    assert_eq!(non_perfected.len(), 3365);
    let union: BTreeSet<String> = perfected.iter().chain(&cond_perfected).chain(&non_perfected).cloned().collect();
    assert_eq!(union, dag_ids);
    assert!(perfected.is_disjoint(&cond_perfected));
    assert!(perfected.is_disjoint(&non_perfected));
    assert!(cond_perfected.is_disjoint(&non_perfected));
}

#[test]
fn conditional_nodes_exact_enumeration() {
    let expected: BTreeSet<String> =
        ["DER-12", "DER-22", "DER-23", "DER-82", "DER-9128", "DER-11301", "DER-12700", "DER-12701", "DER-12600", "DER-12601", "DER-12602", "DER-12703", "DER-12610", "DER-12710", "DER-14601", "DER-14700", "DER-14701", "DER-14702", "DER-14703"].iter().map(|s| s.to_string()).collect();
    assert_eq!(id_set(&audit()["conditionally_perfected_nodes"]), expected);
}

#[test]
fn non_perfected_derived_baseline() {
    let audit = audit();
    let derived_non_perfected: Vec<&str> = audit["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|n| n["bucket"] == "DERIVED" && n["classification"] == "NON_PERFECTED")
        .map(|n| n["id"].as_str().unwrap())
        .collect();
    // DER-20 is the custody record and DER-340 has Lean-artifact checks.
    // DER-363 is a Rust-only finite fixture. DER-800 through DER-812 have scoped Lean replay.
    // DER-9130 and DER-9131 use finite Rust reproductions.
    // DER-9700, DER-9701, DER-9707 and DER-9709 through DER-9718 have gated receipts
    // whose bound bytes differ from the current files, so the regenerated audit
    // records them as non-perfected.
    // DER-9704, DER-9706, DER-9719 and DER-9720 have Lean receipts and no Rust check.
    // DER-9705's gated suite pins a hash of lakefile.toml that the file no longer has, so its
    // receipt (re-pinned after the archive path rewrite, not re-run) is not a clean run.
    // DER-9702's gated suite needs --include-ignored, which the receipt recorder does not pass.
    // DER-9800 through DER-9818 share one booked-phase mutation receipt. Its bound
    // JSON hashes do not match the CRLF bytes in this checkout, so the audit records
    // GATED_RECEIPT_STALE. The git blobs of those files match origin/main.
    // DER-219's gated suite test_lggr_minimax_recovery pins code/rust/src/spine/information.rs, which
    // changed on main after the suite was recorded, so its receipt is not a clean run.
    // DER-38, DER-51, DER-114, DER-115, DER-208 and DER-214 bind the LGGR relocation
    // suites. Refreshing the lakefile pin changes those check files, so their gated
    // receipts are not a clean run.
    // DER-9327 through DER-9356, except the five with Rust checks, are H3 Lean modules with receipts and no Rust check.
    // DER-10050 is a Rust-only exactness checker (bqnf_exactness.rs) with no Lean module of its own.
    // DER-10051 through DER-10055 are the modules of the normal_forms Rust port, checked against
    // pinned Python outputs, with no Lean module.
    // DER-11300 and DER-11301 are the shift-sum and corner-holonomy derivations. The audit records
    // both as non-perfected; DER-11301 is still DERIVED_CONDITIONALLY on the open fold receipt.
    // In the LF checkout of 2026-11-17 the gated receipts of DER-9700, DER-9701, DER-9707, DER-9709
    // through DER-9718, DER-9800 through DER-9818, DER-9820 through DER-9824, DER-11100 and DER-11300
    // match their bound bytes, so the regenerated audit records them as perfected and DER-11301 as
    // conditionally perfected; a CRLF checkout records them GATED_RECEIPT_STALE.
    // DER-10601 (InstitutionsCore) is a cognitive-warfare source Lean module with a receipt and no
    // crate test that exercises a Rust twin of it.
    // DER-12702 (exact 6j fixtures) is Rust only, with no Lean module.
    // Re-recording the 37 clean gated suites restored 51 nodes to perfected and 2 (DER-188,
    // DER-191) to conditionally perfected.
    // DER-14100, DER-14101, DER-14102, DER-14200, DER-14201 and DER-14202 keep
    // historical mutation receipts bound to the previous FormerTwonessBoundary.lean
    // bytes. The regenerated audit records GATED_RECEIPT_STALE, so those six stay
    // non-perfected. The list below records the non-perfected DERIVED nodes.
    assert_eq!(
        derived_non_perfected,
        [
            "DER-04",
            "DER-05",
            "DER-07",
            "DER-08",
            "DER-10",
            "DER-13",
            "DER-14",
            "DER-19",
            "DER-20",
            "DER-24",
            "DER-38",
            "DER-51",
            "TFQ-0003",
            "DER-114",
            "DER-115",
            "DER-153",
            "DER-162",
            "DER-188",
            "DER-191",
            "DER-208",
            "DER-214",
            "DER-219",
            "DER-340",
            "DER-344",
            "DER-363",
            "DER-9101",
            "DER-9104",
            "DER-9105",
            "DER-9106",
            "DER-9107",
            "DER-9108",
            "DER-9109",
            "DER-9110",
            "DER-9111",
            "DER-9112",
            "DER-9113",
            "DER-9114",
            "DER-9115",
            "DER-9116",
            "DER-9117",
            "DER-9118",
            "DER-9119",
            "DER-9120",
            "DER-9121",
            "DER-9122",
            "DER-800",
            "DER-801",
            "DER-802",
            "DER-803",
            "DER-804",
            "DER-805",
            "DER-806",
            "DER-807",
            "DER-808",
            "DER-809",
            "DER-810",
            "DER-811",
            "DER-812",
            "DER-9127",
            "DER-9132",
            "DER-9130",
            "DER-9131",
            "DER-9141",
            "DER-9142",
            "DER-9143",
            "DER-9702",
            "DER-9703",
            "DER-9704",
            "DER-9705",
            "DER-9706",
            "DER-9719",
            "DER-9720",
            "DER-9327",
            "DER-9328",
            "DER-9329",
            "DER-9330",
            "DER-9331",
            "DER-9332",
            "DER-9333",
            "DER-9334",
            "DER-9335",
            "DER-9336",
            "DER-9337",
            "DER-9338",
            "DER-9339",
            "DER-9340",
            "DER-9341",
            "DER-9342",
            "DER-9343",
            "DER-9344",
            "DER-9345",
            "DER-9347",
            "DER-9348",
            "DER-9350",
            "DER-9351",
            "DER-9352",
            "DER-9356",
            "DER-10050",
            "DER-10051",
            "DER-10052",
            "DER-10053",
            "DER-10054",
            "DER-10055",
            "DER-10601",
            "DER-12702",
            "DER-14100",
            "DER-14101",
            "DER-14102",
            "DER-14200",
            "DER-14201",
            "DER-14202",
            "DER-16001",
            "DER-16002",
            "DER-16003",
            "DER-16004",
            "DER-16005",
            "DER-16006",
            "DER-16007",
            "DER-16008",
            "DER-16009",
            "DER-16010",
            "DER-16011",
            "DER-16012",
            "DER-16013",
            "DER-16014",
            "DER-16015",
            "DER-16016",
            "DER-16017",
            "DER-16018",
            "DER-16019",
            "DER-16020",
            "DER-16021",
            "DER-16022",
            "DER-16023",
            "DER-16024",
            "DER-16025",
            "DER-16026",
            "DER-16027",
            "DER-16028",
            "DER-16029",
            "DER-16030",
            "DER-16031",
            "DER-16032",
            "DER-16033",
            "DER-16034",
            "DER-16035",
            "DER-16036",
            "DER-16037",
            "DER-16038",
            "DER-10605",
            "DER-10606",
            "DER-10607",
            "DER-15100",
            "DER-15101",
            "DER-15102",
            "DER-10608",
            "DER-10609",
            "DER-16100",
            "DER-16101",
            "DER-16102",
            "DER-16103",
            "DER-16104",
            "DER-16105",
            "DER-16106",
            "DER-16108",
            "DER-16109",
            "DER-16110",
            "DER-16111",
            "DER-16112",
            "DER-16113",
            "DER-16114",
            "DER-16115",
            "DER-16116",
            "DER-16117",
            "DER-16118",
            "DER-16119",
            "DER-16120",
            "DER-16039",
            "DER-16040",
            "DER-16041",
            "DER-16200",
            "DER-16201",
            "DER-16202",
            "DER-16203",
            "DER-16204",
            "DER-16205",
            "DER-16206",
            "DER-16207",
            "DER-16208",
            "DER-16209",
            "DER-16210",
            "DER-16212",
            "DER-16213",
            "DER-16214",
            "DER-16215",
            "DER-16216",
            "DER-16218",
            "DER-16219",
            "DER-16220",
            "DER-16221",
            "DER-16222",
            "DER-16223",
            "DER-16224",
            "DER-16225",
            "DER-16226",
            "DER-16227",
            "DER-16228",
            "DER-16229",
            "DER-16230",
            "DER-16231",
            "DER-16232",
            "DER-16233",
            "DER-16234",
            "DER-16235",
            "DER-16236",
            "DER-16237",
            "DER-16238",
            "DER-16239",
            "DER-16300",
            "DER-16301",
            "DER-16302",
            "DER-16303",
            "DER-16304",
            "DER-16350",
            "DER-16305",
            "DER-16306",
            "DER-16307",
            "DER-16308",
            "DER-16309",
            "DER-16310",
            "DER-16312",
            "DER-16313",
            "DER-16314",
            "DER-16315",
            "DER-16316",
            "DER-16317",
            "DER-16318",
            "DER-16319",
            "DER-16320",
            "DER-16321",
            "DER-16322",
            "DER-16323",
            "DER-16324",
            "DER-16325",
            "DER-16326",
            "DER-16327",
            "DER-16328",
            "DER-16329",
            "DER-16330",
            "DER-16331",
            "DER-16332",
            "DER-16333",
            "DER-16334",
            "DER-16335",
            "DER-16336",
            "DER-16337",
            "DER-16338",
            "DER-16339",
            "DER-16340",
            "DER-16341",
            "DER-16342",
            "DER-16343",
            "DER-16344",
            "DER-16345",
            "DER-16346",
            "DER-16347",
            "DER-16348",
            "DER-16349",
            "DER-16351",
            "DER-16352",
            "DER-16353",
            "DER-16354",
            "DER-16355",
            "DER-16356",
            "DER-16357",
            "DER-16358",
            "DER-16359",
            "DER-16360",
            "DER-16361",
            "DER-16362",
            "DER-16363",
            "DER-16364",
            "DER-16365",
            "DER-16366",
            "DER-16367",
            "DER-16368",
            "DER-16369",
            "DER-16370",
            "DER-16371",
            "DER-16372",
            "DER-16373",
            "DER-16374",
            "DER-16375",
            "DER-16376",
            "DER-16377",
            "DER-16378",
            "DER-16379",
            "DER-16380",
            "DER-16381",
            "DER-16383",
            "DER-16384",
            "DER-16385",
            "DER-16386",
            "DER-16387",
            "DER-16388",
            "DER-16389",
            "DER-16390",
            "DER-16394",
            "DER-16395",
            "DER-16396",
            "DER-16397",
            "DER-16398",
            "DER-16399",
            "DER-16400",
            "DER-16401",
            "DER-16402",
            "DER-16403",
            "DER-16404",
            "DER-16405",
            "DER-16406",
            "DER-16407",
            "DER-16408",
            "DER-16409",
            "DER-16410",
            "DER-16411",
            "DER-16412",
            "DER-16413",
            "DER-16414",
            "DER-16415",
            "DER-16416",
            "DER-16417",
            "DER-16418",
            "DER-16419",
            "DER-16420",
            "DER-16421",
            "DER-16422",
            "DER-16423",
            "DER-16424",
            "DER-16425",
            "DER-16426",
            "DER-16427",
            "DER-16428",
            "DER-16429",
            "DER-16430",
            "DER-16431",
            "DER-16432",
            "DER-16433",
            "DER-16434",
            "DER-16435",
            "DER-16436",
            "DER-16437",
            "DER-16438",
            "DER-16439",
            "DER-16440",
            "DER-16441",
            "DER-16442",
            "DER-16443",
            "DER-16444",
            "DER-16445",
            "DER-16446",
            "DER-16447",
            "DER-16448",
            "DER-16449",
            "DER-16450",
            "DER-16451",
            "DER-16452",
            "DER-16453",
            "DER-16454",
            "DER-16455",
            "DER-16456",
            "DER-16457",
            "DER-16458",
            "DER-16459",
            "DER-16460",
            "DER-16461",
            "DER-16462",
            "DER-16463",
            "DER-16464",
            "DER-16465",
            "DER-16466",
            "DER-16467",
            "DER-16468",
            "DER-16469",
            "DER-16570",
            "DER-16571",
            "DER-16470",
            "DER-16471",
            "DER-16472",
            "DER-16473",
            "DER-16474",
            "DER-16475",
            "DER-16476",
            "DER-16477",
            "DER-16478",
            "DER-16479",
            "DER-16480",
            "DER-16481",
            "DER-16482",
            "DER-16483",
            "DER-16484",
            "DER-16485",
            "DER-16486",
            "DER-16487",
            "DER-16488",
            "DER-16489",
            "DER-16490",
            "DER-16491",
            "DER-16492",
            "DER-16493",
            "DER-16494",
            "DER-16495",
            "DER-16496",
            "DER-16497",
            "DER-16498",
            "DER-16499",
            "DER-16500",
            "DER-16501",
            "DER-16502",
            "DER-16503",
            "DER-16504",
            "DER-16505",
            "DER-16506",
            "DER-16600",
            "DER-16601",
            "DER-16602",
            "DER-16603",
            "DER-16604",
            "DER-16605",
            "DER-16606",
            "DER-16607",
            "DER-16608",
            "DER-16609",
            "DER-16610",
            "DER-16611",
            "DER-16612",
            "DER-16613",
            "DER-16614",
            "DER-16615",
            "DER-16616",
            "DER-16617",
            "DER-16700",
            "DER-16701",
            "DER-16702",
            "DER-16703",
            "DER-16704",
            "DER-16705",
            "DER-16706",
            "DER-16707",
            "DER-16708",
            "DER-16709",
            "DER-16710",
            "DER-16711",
            "DER-16712",
            "DER-16713",
            "DER-16714",
            "DER-16715",
            "DER-16716",
            "DER-16717",
            "DER-16718",
            "DER-16719",
            "DER-16720",
            "DER-16721",
            "DER-16722",
            "DER-16723",
            "DER-16724",
            "DER-16725",
            "DER-16726",
            "DER-16727",
            "DER-16728",
            "DER-16729",
            "DER-16730",
            "DER-16731",
            "DER-16732",
            "DER-16733",
            "DER-16734",
            "DER-16735",
            "DER-16736",
            "DER-16737",
            "DER-16738",
            "DER-16739",
            "DER-16740",
            "DER-16741",
            "DER-16742",
            "DER-16743",
            "DER-16744",
            "DER-16745",
            "DER-16746",
            "DER-16747",
            "DER-16748",
            "DER-16749",
            "DER-16750",
            "DER-16751",
            "DER-16752",
            "DER-16753",
            "DER-16754",
            "DER-16755",
            "DER-16756",
            "DER-16757",
            "DER-16758",
            "DER-16759",
            "DER-16760",
            "DER-16761",
            "DER-16762",
            "DER-16763",
            "DER-16764",
            "DER-16765",
            "DER-16766",
            "DER-16767",
            "DER-16768",
            "DER-16769",
            "DER-16770",
            "DER-16771",
            "DER-16772",
            "DER-16773",
            "DER-16774",
            "DER-16775",
            "DER-16776",
            "DER-16777",
            "DER-16778",
            "DER-16779",
            "DER-16780",
            "DER-16781",
            "DER-16782",
            "DER-16783",
            "DER-16520",
            "DER-16521",
            "DER-16522",
            "DER-16523",
            "DER-16524",
            "DER-16525",
            "DER-16526",
            "DER-16527",
            "DER-16528",
            "DER-16530",
            "DER-16531",
            "DER-16532",
            "DER-16533",
            "DER-16534",
            "DER-16535",
            "DER-16536",
            "DER-16537",
            "DER-16538",
            "DER-16539",
            "DER-16540",
            "DER-16541",
            "DER-16542",
            "DER-16543",
            "DER-16544",
            "DER-16545",
            "DER-16546",
            "DER-16547",
            "DER-16548",
            "DER-16549",
            "DER-16550",
            "DER-16551",
            "DER-16552",
            "DER-16553",
            "DER-16554",
            "DER-16555",
            "DER-16556",
            "DER-16557",
            "DER-16558",
            "DER-16559",
            "DER-16560",
            "DER-16561",
            "DER-16562",
            "DER-16563",
            "DER-16564",
            "DER-16565",
            "DER-16566",
            "DER-16567",
            "DER-16568",
            "DER-16569",
            "DER-24246",
            "DER-24247",
            "DER-24249",
            "DER-24250",
            "DER-24253",
            "DER-24254",
            "DER-24256",
            "DER-24257",
            "DER-24258",
            "DER-24259",
            "DER-24260",
            "DER-24263",
            "DER-24266",
            "DER-24368",
            "DER-24369",
            "DER-24370",
            "DER-24371",
            "DER-24372",
            "DER-24373",
            "DER-24374",
            "DER-24375",
            "DER-24376",
            "DER-24377",
            "DER-24591",
            "DER-24592",
            "DER-24593",
            "DER-24594",
            "DER-24633",
            "DER-24634",
            "DER-24635",
            "DER-24636",
            "DER-24637",
            "DER-24638",
            "DER-24639",
            "DER-24641",
            "DER-24642",
            "DER-24646",
            "DER-24647",
            "DER-24648",
            "DER-24651",
            "DER-24652",
            "DER-24656",
            "DER-24663",
            "DER-24664",
            "DER-24666",
            "DER-24667",
            "DER-24668",
            "DER-24669",
            "DER-24670",
            "DER-24671",
            "DER-16800",
            "DER-16801",
            "DER-16802",
            "DER-16803",
            "DER-16804",
            "DER-16805",
            "DER-16806",
            "DER-16807",
            "DER-16808",
            "DER-16810",
            "DER-16811",
            "DER-17040",
            "DER-17041",
            "DER-17042",
            "DER-17043",
            "DER-16784",
            "DER-16785",
            "DER-16786",
            "DER-16787",
            "DER-16788",
            "DER-16789",
            "DER-16790",
            "DER-16791",
            "DER-31678",
            "DER-31701",
            "DER-31683",
            "DER-32046",
            "DER-31730",
            "DER-31959",
            "DER-32242",
            "DER-31746",
            "DER-32062",
            "DER-31727",
            "DER-31708",
            "DER-31660",
            "DER-31772",
            "DER-31806",
            "DER-31829",
            "DER-31662",
            "DER-31760",
            "DER-32089",
        ]
    );
}

#[test]
fn perfected_nodes_have_all_facets_and_zero_bridge_dependencies() {
    let audit = audit();
    let perfected = id_set(&audit["perfected_nodes"]);
    let positive = |v: &Value| v.as_i64().is_some_and(|n| n > 0);
    let mut seen = 0;
    for node in audit["nodes"].as_array().unwrap() {
        let id = node["id"].as_str().unwrap();
        if !perfected.contains(id) {
            continue;
        }
        seen += 1;
        assert_eq!(node["classification"], "PERFECTED", "{id}");
        assert_eq!(node["is_perfected"], true, "{id}");
        assert_eq!(node["is_conditionally_perfected"], false, "{id}");
        assert_eq!(node["non_perfection_reasons"], json!([]), "{id}");

        let facets = &node["facets"];
        assert_eq!(facets["lean_4"]["status"], "VERIFIED", "{id}");
        assert!(positive(&facets["lean_4"]["theorems_count"]), "{id}");
        assert_eq!(facets["lean_4"]["receipt_verified"], true, "{id}");
        assert_eq!(facets["lean_4"]["zero_sorry"], true, "{id}");
        assert_eq!(facets["lean_4"]["zero_classical_choice"], true, "{id}");

        assert_eq!(facets["mechanization"]["status"], "PRESENT", "{id}");
        assert!(positive(&facets["mechanization"]["scripts_count"]), "{id}");
        assert_eq!(facets["mechanization"]["all_scripts_exist"], true, "{id}");

        assert_eq!(facets["prose"]["status"], "DOCUMENTED", "{id}");
        assert!(positive(&facets["prose"]["doc_files_count"]), "{id}");
        assert_eq!(facets["prose"]["all_docs_exist"], true, "{id}");

        let bridges = &node["admissions_and_bridges"];
        assert_eq!(bridges["open_bridge_dependencies"], json!([]), "{id}");
        assert!(bridges.get("priced_bridge_dependencies").is_none(), "{id}");
    }
    // Every listed id was found among the nodes, so the loop was not empty.
    assert_eq!(seen, perfected.len());
}

#[test]
fn checked_prices_still_supply_conditional_results() {
    let audit = audit();
    let nodes = audit["nodes"].as_array().unwrap();
    let find = |id: &str| nodes.iter().find(|n| n["id"] == id).unwrap();
    let price = find("OWE-47");
    assert_eq!(price["status_detail"], "PRICED_PROOF_OBLIGATION");
    assert_eq!(price["price_evidence"]["derivation"], "DER-14703");
    let model = find("DER-14703");
    assert_eq!(model["classification"], "CONDITIONALLY_PERFECTED");
    assert_eq!(model["admissions_and_bridges"]["priced_bridge_dependencies"], json!(["OWE-47"]));
}

#[test]
fn claim_hygiene_zero_forbidden_words() {
    for path in [JSON_PATH, MD_PATH] {
        let text = std::fs::read_to_string(repo_path(path)).unwrap();
        let hit = first_whole_word_phrase(&text, &FORBIDDEN_PHRASES);
        assert_eq!(hit, None, "Forbidden term found in {path}");
    }
}
