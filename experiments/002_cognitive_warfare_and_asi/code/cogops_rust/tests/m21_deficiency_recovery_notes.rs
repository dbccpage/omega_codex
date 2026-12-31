mod common;

use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

const B: &str = "BoundedLoss.lean";
const W: &str = "WeightedProfileDefect.lean";
const C: &str = "deficiency_lp/compression.rs";
const BL: &str = "bounded_loss.rs";
const E: &str = "deficiency_lp/support_erasure.rs";
const LP: &str = "deficiency_lp.rs";
const D: &str = "deficiency_lp/decision.rs";
const LF: &str = "deficiency_lp/least_favorable.rs";
const SX: &str = "deficiency_lp/simplex.rs";
const LAT: &str = "latency_endpoints.rs";
const TASK: &str = "task_compression.rs";

const LEAN_PREFIX: &str = "../../../lean4/";
const SRC_PREFIX: &str = "../../../code/rust/src/";
const TEST_PREFIX: &str = "../../../code/rust/tests/";

struct Note {
    dir: &'static str,
    len: usize,
    sha: &'static str,
    lean: &'static str,
    src: &'static [&'static str],
    test: &'static str,
}

const fn note(
    dir: &'static str, len: usize, sha: &'static str, lean: &'static str,
    src: &'static [&'static str], test: &'static str,
) -> Note {
    Note { dir, len, sha, lean, src, test }
}

const NOTES: &[Note] = &[
    note("balanced_erasure_recovery", 2947, "ecaf59bb792cbfc68f6a1d9f7f815c03297cf957cb3fc3a199aa201c1077d64b", B, &[C], TASK),
    note("binary_report_deficiency", 5030, "6b643a83b4bb56b06e7c8075648b6ab838be2944e627a663eb5176f2a0d5bfc8", B, &[C], TASK),
    note("bounded_loss_variation", 1762, "0e50c7820ccfa982d53c647d82c2ee243841d0e99a96614cdf6bf0d08963fa4c", B, &[BL], BL),
    note("cross_fiber_dual_bound", 2409, "840e9c1c914ede230f034bfde03f704d3477faf41b02038f55f90023cc6c8792", B, &[C], TASK),
    note("deficiency_composition", 2423, "8d7cdff355f9576ce576c9af922599c15cc211a556c18798b1ca6c759b86a9e7", B, &[BL], "deficiency_composition.rs"),
    note("deficiency_decision", 3851, "680648c7650b42e22e507a44f4ba86481b65a1e13ab996c329c225d71b4ee346", B, &[D], "deficiency_decision.rs"),
    note("deficiency_event_certificates", 3087, "6ca9495346f300e9d92e191c2952a5d9a95637e1ad62aff502759d93cf64fd35", B, &[BL], "deficiency.rs"),
    note("deficiency_lp_certificates", 3003, "15c2bf67018a12810ef83184808111337807717e63adb7e2a3e892c3779bd46d", B, &[LP], LP),
    note("deficiency_primal_certificate", 2557, "47767bbc2f2f9eebade5c4871169e920d4d350d3cedb3d7cb0adaf8bfc242587", B, &[BL], "primal_slacks.rs"),
    note("deficiency_simplex", 2922, "0cb2cf4480929796b7e0362177673b801a8efac9d3d9c0c56fc80afd2ef44ac0", B, &[SX], "deficiency_simplex.rs"),
    note("least_favorable_erasure", 2599, "6258c18d3019e241b398817488011895fc6e8897d9ec7697d5e6cc7addbca855", B, &[E], TASK),
    note("least_favorable_prior", 3449, "ee88b5f715b085b91f73b03145524a8155c38ccc4be55feffc2e13e507ef1127", B, &[LF], "least_favorable.rs"),
    note("minimax_erasure_layers", 3345, "f86e215587b9e27a8438b54b33f79d40342b92a0a0366e45213427064b7c6af0", B, &[E], TASK),
    note("minimax_fiber_recovery", 3473, "9c98cb50db186bebeda83b49a47b527a5710057d93abebabec69291f4fc503d0", B, &[C], TASK),
    note("point_fiber_deficiency", 2395, "5248f6c3887650bb47dd732b126ac8e4e7dd2dd0f7cbf7bb6a1bb959c596d07e", B, &[C], TASK),
    note("priced_recovery_certificate", 3066, "fa8db6f7888f0429de274295b12d4f96e86edbe96dc5310363878ec33495dd1f", B, &[C], TASK),
    note("priced_recovery_columns", 3168, "269fee288292be07e951a6fa873d988f8a23bd18f500246912b47645f810dd31", B, &[C], TASK),
    note("prior_erasure_marginals", 3292, "ef7d2be18ab9c5eceb5d830f3a637b94ea7e3a7bc3b0462c6786b36ba4cdfb6d", B, &[E], TASK),
    note("prior_fiber_recovery", 2398, "441dd58590f79c8f3721718179bab7481ad7b5caad9c9d1e5fe80dc458ddb568", B, &[C], TASK),
    note("prior_point_fiber_deficiency", 2477, "73948037d8be6f0bc9afdd189d24dee4ce646bdd345bbd37a3799d9bf4e4016a", B, &[C], TASK),
    note("prior_support_erasure", 2731, "d5da30e40862191826c5b708462484356698e8bd6a0ce3f64c083f8c4f87db76", B, &[E], TASK),
    note("prior_weighted_deficiency", 3419, "2eb67e5a94a97e1a920ebcc0e481f653276572595bb8853e2a1ce13f24639405", B, &[LP, D], "prior_deficiency.rs"),
    note("recovery_directional_perturbation", 3085, "b287e41737f245aaee620ed12f584ec6fae7ab40d11fbf85c746994e0d1dead8", B, &[C], TASK),
    note("recovery_optimal_segment", 3137, "5fb792d752d8331292a1eddc51c82b44d402c9f4612226e1be7eea84468c0e6d", B, &[C], TASK),
    note("recovery_optimality_conditions", 3358, "256ff1acf4099d022d5c253431dd3f25c7a0a3778e1eb84a13b5fc2c00cad1e4", B, &[C], TASK),
    note("recovery_perturbation_bounds", 3185, "f1a7965116b9b9a41e0e3b6b16f56fd1615e5ae07478692bb56df335ebf6a1b6", B, &[C], TASK),
    note("recovery_prior_certificate", 2163, "1f98434d7f32d75de3530da06c2933123939401657ae0d47da956396e6d10df8", B, &[C], TASK),
    note("report_classification_deficiency", 3962, "6c267b4c9ee6a8fe0c8cbb42c78f63e825014d5a82045470c181d11222b1540e", B, &[C], TASK),
    note("report_recovery_lower_bound", 2430, "7b1f55aceeedcbf844476458908a13d81f8a07fd51ff530d65fd8a98d940f74a", B, &[C], TASK),
    note("report_recovery_upper_bound", 2673, "152690ed6bfa5b1baa9b509e7c0d6bd05484283b1a886e2a3f396b5731375690", B, &[C], TASK),
    note("stochastic_risk_transfer", 2980, "a4de72a6cff81fff7efe4541ac24f5ed0ad0f048367260c1c733e547f3e6f762", B, &[BL], BL),
    note("strongest_pair_recovery_bound", 2760, "75cdb5666b72ca4c8e5e0a053859064a75164322fd8e075ede6bfdd476b3fa17", B, &[C], TASK),
    note("task_compression_deficiency", 2656, "529dd941d062a8aab30aefb8726483fb96f6af4e07aa2356b6de4b83d2affcb5", B, &[C], TASK),
    note("uniform_support_erasure", 3122, "8134d0d1112b0fdd2df3b4f855c841861d937356898aafa36f31bc8ac7eab3d4", B, &[E], TASK),
    note("weighted_profile_defect", 2916, "c25abdfd3b4659982df6f6ca185fad9209ccbc3a867a58ccc9e1a40cc75d9d27", W, &[LAT], LAT),
];

// (linked test target, README occurrences, cases in the 2026-11-17 record).
const SUITES: &[(&str, usize, usize)] = &[
    (TASK, 24, 39), (LAT, 1, 28), (BL, 2, 7), ("deficiency_simplex.rs", 1, 4),
    ("deficiency.rs", 1, 3), ("deficiency_composition.rs", 1, 3),
    ("deficiency_decision.rs", 1, 3), (LP, 1, 3), ("least_favorable.rs", 1, 3),
    ("primal_slacks.rs", 1, 3), ("prior_deficiency.rs", 1, 3),
];

fn root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(4).unwrap()
}

fn read(n: &Note) -> Vec<u8> {
    let p = root().join("dag/derivations/cw_migration/source").join(n.dir).join("README.md");
    fs::read(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()))
}

#[derive(Debug, PartialEq, Eq)]
enum Error { Length, Hash, Utf8, Heading, Syntax, LeanLinks, SourceLinks, TestLinks }

#[derive(Debug, Default)]
struct Links<'a> { lean: Vec<&'a str>, src: Vec<&'a str>, tests: Vec<&'a str> }

fn length(n: &Note, data: &[u8]) -> Result<(), Error> {
    if data.len() == n.len { Ok(()) } else { Err(Error::Length) }
}

fn hash(n: &Note, data: &[u8]) -> Result<(), Error> {
    if format!("{:x}", Sha256::digest(data)) == n.sha { Ok(()) } else { Err(Error::Hash) }
}

// Recognize the literal inline-destination notation of this collection. Do not
// count filenames in commands, follow old relative paths, or deduplicate links.
fn bindings<'a>(n: &Note, data: &'a [u8]) -> Result<Links<'a>, Error> {
    let text = std::str::from_utf8(data).map_err(|_| Error::Utf8)?;
    let mut found = Links::default();
    let mut heading = false;
    let mut fence: Option<u8> = None;
    for line in text.lines() {
        let start = line.trim_start();
        if start.starts_with("~~~") || start.starts_with("```") {
            let mark = start.as_bytes()[0];
            if fence == Some(mark) { fence = None; }
            else if fence.is_none() { fence = Some(mark); }
            continue;
        }
        if fence.is_some() { continue; }
        if let Some(title) = line.strip_prefix("# ") {
            heading |= !title.trim().is_empty();
        }
        for (at, _) in line.match_indices("](") {
            let tail = &line[at + 2..];
            let (out, rest) = if let Some(r) = tail.strip_prefix(LEAN_PREFIX) {
                (&mut found.lean, r)
            } else if let Some(r) = tail.strip_prefix(SRC_PREFIX) {
                (&mut found.src, r)
            } else if let Some(r) = tail.strip_prefix(TEST_PREFIX) {
                (&mut found.tests, r)
            } else {
                continue;
            };
            let (_, label) = line[..at].rsplit_once('[').ok_or(Error::Syntax)?;
            if label.is_empty() || label.contains(']') { return Err(Error::Syntax); }
            let (rel, _) = rest.split_once(')').ok_or(Error::Syntax)?;
            out.push(rel);
        }
    }
    if !heading { return Err(Error::Heading); }
    if found.lean.as_slice() != [n.lean] { return Err(Error::LeanLinks); }
    if found.tests.as_slice() != [n.test] { return Err(Error::TestLinks); }
    found.src.sort_unstable();
    let mut expected = n.src.to_vec();
    expected.sort_unstable();
    if found.src != expected { return Err(Error::SourceLinks); }
    Ok(found)
}

type Counts = BTreeMap<String, usize>;

fn add(counts: &mut Counts, items: &[&str]) {
    for &s in items { *counts.entry(s.to_owned()).or_default() += 1; }
}

fn counts(items: &[(&str, usize)]) -> Counts {
    items.iter().map(|&(s, n)| (s.to_owned(), n)).collect()
}

#[test]
fn read_and_bind_m21() {
    let mut dirs = BTreeSet::new();
    let (mut lean, mut src, mut tests) = (Counts::new(), Counts::new(), Counts::new());
    let (mut owed, mut multi) = (Vec::new(), Vec::new());
    for n in NOTES {
        assert!(dirs.insert(n.dir), "duplicate note {}", n.dir);
        let data = read(n);
        length(n, &data).unwrap_or_else(|e| panic!("{}: {e:?}", n.dir));
        hash(n, &data).unwrap_or_else(|e| panic!("{}: {e:?}", n.dir));
        let links = bindings(n, &data).unwrap_or_else(|e| panic!("{}: {e:?}", n.dir));
        add(&mut lean, &links.lean);
        add(&mut src, &links.src);
        add(&mut tests, &links.tests);
        if links.lean.as_slice() == [W] { owed.push(n.dir); }
        if links.src.len() != 1 {
            assert_eq!(links.src, vec![LP, D]); // lexical order: '.' before '/'
            multi.push(n.dir);
        }
    }
    assert_eq!(dirs.len(), 35);
    assert_eq!(lean, counts(&[(B, 34), (W, 1)]));
    assert_eq!(owed, ["weighted_profile_defect"]);
    assert_eq!(multi, ["prior_weighted_deficiency"]);
    assert_eq!(src, counts(&[(C,19), (BL,5), (E,5), (LP,2), (D,2), (LF,1), (SX,1), (LAT,1)]));
    assert_eq!((src.len(), src.values().sum::<usize>()), (8, 36));

    let expected: Counts = SUITES.iter().map(|&(s, n, _)| (s.to_owned(), n)).collect();
    assert_eq!(tests, expected);
    assert_eq!((tests.len(), tests.values().sum::<usize>()), (11, 35));
    assert_eq!(SUITES.iter().map(|&(_, _, old)| old).sum::<usize>(), 99);

    let root = root();
    assert!(common::ported_lean(&root, "BoundedLoss.lean").is_some_and(|p| p.is_file()));
    assert!(common::ported_lean(&root, "WeightedProfileDefect.lean").is_none());
    assert!(!root.join("lean4/CognitiveWarfare/Source/WeightedProfileDefect.lean").exists());
    // Distinguish genuine absence from a dangling link or a metadata error.
    assert!(matches!(
        fs::symlink_metadata(root.join("lean4/CognitiveWarfare/Source/WeightedProfileDefect.lean")),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound
    ));
    for f in src.keys() {
        assert!(root.join("experiments/002_cognitive_warfare_and_asi/code/cogops_rust").join(f).is_file(), "source: {f}");
    }
    for f in tests.keys() {
        assert!(root.join("experiments/002_cognitive_warfare_and_asi/code/cogops_rust/tests").join(f).is_file(), "test: {f}");
    }
}

#[test]
fn corrupt_byte_and_truncation() {
    let n = &NOTES[0];
    let good = read(n);
    length(n, &good).unwrap();
    hash(n, &good).unwrap();
    bindings(n, &good).unwrap();

    let mut corrupt = good.clone();
    corrupt[0] = 0xff;
    assert_eq!(length(n, &corrupt), Ok(()));
    assert_eq!(hash(n, &corrupt), Err(Error::Hash));
    assert_eq!(bindings(n, &corrupt).unwrap_err(), Error::Utf8);
    // A cut is rejected by the byte count even without hashing or parsing.
    assert_eq!(length(n, &good[..good.len() - 1]), Err(Error::Length));
}

#[test]
fn changed_or_duplicated_link_without_hash_gate() {
    let n = NOTES.iter().find(|n| n.dir == "prior_weighted_deficiency").unwrap();
    let good = read(n);
    bindings(n, &good).unwrap();
    let text = std::str::from_utf8(&good).unwrap();
    let needle = format!("]({SRC_PREFIX}{D})");
    assert_eq!(text.matches(needle.as_str()).count(), 1);

    let changed = text.replacen(needle.as_str(), &needle.replace("decision.rs", "decisiox.rs"), 1);
    assert_eq!(length(n, changed.as_bytes()), Ok(()));
    assert_eq!(bindings(n, changed.as_bytes()).unwrap_err(), Error::SourceLinks);

    // Still two targets; both are real ported files; the multiset is now wrong.
    let repeated = text.replacen(needle.as_str(), &format!("]({SRC_PREFIX}{LP})"), 1);
    assert_eq!(bindings(n, repeated.as_bytes()).unwrap_err(), Error::SourceLinks);
}
