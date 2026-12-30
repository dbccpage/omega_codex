mod common;

use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

#[derive(Clone, Copy)]
struct Ports(&'static str, &'static str);

impl Ports {
    fn names(self) -> [&'static str; 3] {
        [self.0, self.1, self.1]
    }
}

const IP: Ports = Ports("InterventionPlanning.lean", "intervention_planning.rs");
const AQ: Ports = Ports("AdaptiveQueries.lean", "adaptive_queries.rs");
const LE: Ports = Ports("LatencyEndpoints.lean", "latency_endpoints.rs");
const CG: Ports = Ports(
    "CertifiedGuardedTransitionPlanner.lean",
    "certified_guarded_transition_planner.rs",
);
const PB: Ports = Ports("FinitePrefixBudget.lean", "prefix_budget.rs");
const GU: Ports = Ports("ReportFibers.lean", "guarded_updates.rs");

// (target family, number of referencing notes, historical cases at that target)
const GROUPS: [(Ports, usize, usize); 6] = [
    (IP, 11, 19),
    (AQ, 2, 8),
    (LE, 2, 28),
    (CG, 1, 5),
    (PB, 1, 2),
    (GU, 1, 3),
];

const ARCHIVED: [&str; 3] = [
    "../../../lean4/",
    "../../../code/rust/src/",
    "../../../code/rust/tests/",
];
const PORTED: [&str; 3] = [
    "lean4/CognitiveWarfare/Source",
    "experiments/002_cognitive_warfare_and_asi/code/cogops_rust",
    "experiments/002_cognitive_warfare_and_asi/code/cogops_rust/tests",
];
const PLANNER: &str = "certified_guarded_transition_planner";

#[derive(Clone, Copy)]
struct Pin {
    dir: &'static str,
    len: usize,
    sha: &'static str,
    ports: Ports,
}

const fn pin(dir: &'static str, len: usize, sha: &'static str, ports: Ports) -> Pin {
    Pin { dir, len, sha, ports }
}

const ROWS: [Pin; 18] = [
    pin("action_dependent_query_planning", 2990, "60c8c3de959e97846d0844b2bd114d43daf88b2a8aa128c21a7cb39bb382bcc3", IP),
    pin("adaptive_query_depth", 2497, "ee698ed60b63e478de687dcb1475febd700ac34ac05ef8e120062091aae86bf1", AQ),
    pin("certified_guarded_transition_planner", 4388, "4eff49dbc8fc682962f1a63acc9362bf737e153782c609b585c41572d1244865", CG),
    pin("coarsest_intervention_quotient", 2474, "01acfde7f7e5bec436b84a3015a94b46b3d13d8148dca733587ce143286c7fea", IP),
    pin("exact_intervention_quotient", 2469, "9973a4eaa5280cf290bc5ec5a85ab30914b23a3131a9b3bd28b6a710e1aa63b3", IP),
    pin("finite_prefix_budget", 1740, "176a0516767789e01439e574f4850f11899c32bce6065c60dfb2da27c61006fd", PB),
    pin("guarded_update_invariant", 2033, "490b72cc784066f93103d05601bd101bf92129159d72030295061f02e2276d62", GU),
    pin("intervention_abstraction", 3112, "b1cc06670274eb4f75c2d0cf5eedfc167ecc97c9fb510c5dc5ad3568c1a946eb", IP),
    pin("intervention_correction_window", 2745, "b54d72918ef2cc9b3dae68d8e35c46c740d916c8934d4d61087d4289049a3db8", IP),
    pin("intervention_cost_certificate", 3407, "16efdcf0754e4ae0d17d99d9eb6d1c1342c69bd04b749ca883d68c14118a9fdb", IP),
    pin("intervention_enclosure_deadline", 2511, "a10fbe3b7d04b6350acf0505706ea96e8707fbc55a301082ce51bc9792abb641", IP),
    pin("intervention_enclosure_threshold", 2725, "3eedaa919eee91eb93aa3f5cc21c84388eb389a221b8c90a621420311c40b7e5", IP),
    pin("intervention_enclosure_updates", 3050, "d26148bcb3da53838483a3cbd737522e5bad4654ca28553ab9746f482e0b54b6", IP),
    pin("intervention_refusal_certificate", 3161, "bb6d187a1fdfe9ea534dd09d05831f4df3d124bd9ba91342b8744160aadb50f2", IP),
    pin("intervention_transition_support", 2876, "7dda6dffc4b849d2d26d42a8409ae7605c706b486916ef299f2738b2ef69bccb", IP),
    pin("latency_detection_deadline", 3601, "0a0f79531853d236fad266b1a17cdb954d7c74d6723ddbe067a8c43f43a9ca2c", LE),
    pin("latency_endpoints", 2792, "400c967445262ff5ceb4a7271c1d761b51b57a4bf26232d3eb85e7a70f15d3f4", LE),
    pin("query_obstruction_witness", 2164, "5a323d020cc8e5176b75d99666c8eab24ed59e75de857f22b2580f72597255b4", AQ),
];

fn note_dir(dir: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../../dag/derivations/cw_migration/source")
        .join(dir)
}

fn read_note(p: Pin) -> Vec<u8> {
    let path = note_dir(p.dir).join("README.md");
    fs::read(&path).unwrap_or_else(|e| panic!("{}: {}", path.display(), e))
}

fn digest(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(64);
    for b in Sha256::digest(bytes).iter() {
        write!(&mut out, "{:02x}", b).expect("write to String");
    }
    out
}

#[derive(Debug, PartialEq, Eq)]
enum Reject {
    Length,
    Digest,
    Utf8,
    Heading,
    Link(usize), // 0 = Lean, 1 = Rust source, 2 = Rust test
    SidecarLink,
}

fn prose(text: &str) -> String {
    let mut out = String::new();
    let mut fence: Option<&str> = None;
    for line in text.lines() {
        let t = line.trim_start();
        if let Some(mark) = fence {
            if t.starts_with(mark) {
                fence = None;
            }
        } else if t.starts_with("```") {
            fence = Some("```");
        } else if t.starts_with("~~~") {
            fence = Some("~~~");
        } else {
            out.push_str(line);
            out.push('\n');
        }
    }
    out
}

// The pinned corpus uses inline [label](literal-destination) links for
// these roles. This extracts destinations, not filenames from labels,
// command lines, or arbitrary path substrings. It is not a Markdown renderer.
fn destinations(mut text: &str) -> Vec<&str> {
    let mut out = Vec::new();
    while let Some((before, right)) = text.split_once("](") {
        let Some((dest, after)) = right.split_once(')') else { break };
        if let Some((_, label)) = before.rsplit_once('[') {
            if !label.contains(']') {
                out.push(dest);
            }
        }
        text = after;
    }
    out
}

fn shape(p: Pin, text: &str) -> Result<[String; 3], Reject> {
    let body = prose(text);
    if !body.lines().any(|l| {
        l.strip_prefix("# ").is_some_and(|h| !h.trim().is_empty())
    }) {
        return Err(Reject::Heading);
    }

    let ds = destinations(&body);
    let names = p.ports.names();
    let mut got = [String::new(), String::new(), String::new()];
    for &d in &ds {
        for i in 0..3 {
            if let Some(name) = d.strip_prefix(ARCHIVED[i]) {
                if name != names[i] {
                    return Err(Reject::Link(i));
                }
                // Repeated links to the same target still give one note binding.
                got[i] = name.to_owned();
            }
        }
    }
    if let Some(i) = got.iter().position(|s| s.is_empty()) {
        return Err(Reject::Link(i));
    }
    if p.dir == PLANNER && !ds.contains(&"results.json") {
        return Err(Reject::SidecarLink);
    }
    Ok(got)
}

fn check(p: Pin, bytes: &[u8]) -> Result<[String; 3], Reject> {
    if bytes.len() != p.len {
        return Err(Reject::Length);
    }
    if digest(bytes) != p.sha {
        return Err(Reject::Digest);
    }
    shape(p, std::str::from_utf8(bytes).map_err(|_| Reject::Utf8)?)
}

#[test]
fn read_pinned_notes_and_check_ported_targets() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../..");
    let mut dirs = BTreeSet::new();
    let mut seen: [BTreeMap<String, usize>; 3] = Default::default();

    for p in ROWS {
        assert!(dirs.insert(p.dir), "duplicate note directory: {}", p.dir);
        let names = check(p, &read_note(p))
            .unwrap_or_else(|e| panic!("{}/README.md: {:?}", p.dir, e));
        for i in 0..3 {
            *seen[i].entry(names[i].clone()).or_default() += 1;
        }
    }
    assert_eq!(dirs.len(), 18);

    for i in 0..3 {
        let expected: BTreeMap<String, usize> = GROUPS.iter()
            .map(|&(p, notes, _)| (p.names()[i].to_owned(), notes))
            .collect();
        assert_eq!(expected.len(), 6);
        assert_eq!(seen[i], expected, "wrong partition for {}", PORTED[i]);
        assert_eq!(seen[i].values().copied().sum::<usize>(), 18);

        for name in seen[i].keys() {
            let path = match i {
                0 => common::ported_lean(&root, name)
                    .unwrap_or_else(|| panic!("not placed: {name}")),
                _ => root.join(PORTED[i]).join(name),
            };
            assert!(path.is_file(), "missing port: {}", path.display());
        }
    }
    let sidecar = note_dir(PLANNER).join("results.json");
    assert!(sidecar.is_file(), "missing sidecar: {}", sidecar.display());

    let historical = GROUPS.iter().map(|g| g.2).sum::<usize>();
    assert_eq!(historical, 65);
    assert_ne!(historical, dirs.len());
}

#[test]
fn equal_length_byte_corruption_fails_the_digest() {
    let p = ROWS[0];
    let mut bytes = read_note(p);
    check(p, &bytes).unwrap();
    bytes[0] ^= 1;
    assert_eq!(check(p, &bytes), Err(Reject::Digest));
}

#[test]
fn truncation_fails_the_length() {
    let p = ROWS[0];
    let mut bytes = read_note(p);
    check(p, &bytes).unwrap();
    bytes.pop().unwrap();
    assert_eq!(check(p, &bytes), Err(Reject::Length));
}

#[test]
fn wrong_destination_fails_each_link_role_independently_of_the_digest() {
    let p = ROWS[2];
    let bytes = read_note(p);
    check(p, &bytes).unwrap();
    let text = std::str::from_utf8(&bytes).unwrap();

    for (i, name) in p.ports.names().iter().copied().enumerate() {
        let old = format!("]({}{})", ARCHIVED[i], name);
        let wrong = format!("]({}X{})", ARCHIVED[i], &name[1..]);
        let changed = text.replace(old.as_str(), wrong.as_str());
        assert_ne!(changed.as_str(), text);
        assert_eq!(changed.len(), bytes.len());
        assert_eq!(check(p, changed.as_bytes()), Err(Reject::Digest));
        // Exercise the structural check too: a digest rejection alone would
        // not detect a regression that stopped inspecting destinations.
        assert_eq!(shape(p, &changed), Err(Reject::Link(i)));
    }
}

