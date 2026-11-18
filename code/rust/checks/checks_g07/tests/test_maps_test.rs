//! Checks for DER-12200 (`OmegaCodex.ReadoutDescent`, Rust checker
//! `omega_codex_kernels::presentation::maps_test`, runner `checks_g07::run_maps_test`).
//!
//! What is compared with what:
//! - both receipts on disk against a fresh run, byte for byte;
//! - every descent outcome against an independent all-pairs scan written here, and every
//!   refuting pair against the tables (equal report, unequal readout);
//! - every compression-existence outcome (n <= 12, all m, d) against enumeration of the
//!   step-commuting maps, which are `x -> x + c mod m` for some offset c;
//! - the general Lean statement `mod_descends_iff_general` (d | m or n <= m) on every claim;
//! - refusals: no negative control, empty terms, ragged tables, unbound claims;
//! - a flipped expectation is reported as a disagreement, and a tiny budget gives
//!   `Unresolved`, never a pass;
//! - every Lean name a claim is bound to occurs as a declaration in the Lean module
//!   (a binding check only; it supplies no verdict).

use checks_g07::run_maps_test::{receipt, render, BUDGET, EXISTS_MAX, N_MAX, RECEIPTS};
use omega_codex_kernels::presentation::maps_test::{
    cyc, run, validate, zmod_packet, Claim, ClaimKind, Expect, Outcome, Packet, Witness, ZMOD_MODULE,
};
use std::path::PathBuf;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../..")
}

#[test]
fn receipts_on_disk_match_a_fresh_run() {
    for (path, general) in RECEIPTS {
        let on_disk = std::fs::read_to_string(repo_root().join(path)).expect("receipt present");
        assert_eq!(on_disk, render(&receipt(general)), "{path} is stale: rerun run_maps_test --write-all");
    }
}

#[test]
fn no_disagreement_and_pinned_counts() {
    for (_, general) in RECEIPTS {
        let v = receipt(general);
        assert_eq!(v["disagreements"].as_array().unwrap().len(), 0);
        assert_eq!(v["off_terms_control_descends_although_d_does_not_divide_m"].as_array().unwrap().len(), 216);
    }
    let v = receipt(true);
    assert_eq!(v["claims"], 5673);
    assert_eq!(v["counts"]["descent / expect holds / outcome holds"], 1120);
    assert_eq!(v["counts"]["descent / expect refuted / outcome refuted"], 3780);
    assert_eq!(v["counts"]["some_compression_exists / expect no_prediction / outcome holds"], 43);
    let v = receipt(false);
    assert_eq!(v["counts"]["descent / expect no_prediction / outcome holds"], 917);
    assert_eq!(v["retained_counterexamples_expected_or_found_refuted"].as_array().unwrap().len(), 259);
}

/// Independent descent by all pairs: q(x) = q(y) => r(x) = r(y).
fn descends_by_pairs(n: usize, m: usize, d: usize) -> bool {
    (0..n).all(|x| (0..n).all(|y| x % m != y % m || x % d == y % d))
}

#[test]
fn descent_outcomes_match_an_independent_scan_and_the_general_theorem() {
    let p = zmod_packet(N_MAX, EXISTS_MAX, BUDGET, true);
    let reports = run(&p).unwrap();
    let mut seen = 0;
    for (c, r) in p.claims.iter().zip(reports.iter()) {
        let ClaimKind::Descent { map } = c.kind else { continue };
        let f = &p.maps[map];
        let (n, m) = (p.pres[f.from].size, p.pres[f.to].size);
        let d = c.id.rsplit("d=").next().unwrap().parse::<usize>().unwrap();
        let scan = descends_by_pairs(n, m, d);
        assert_eq!(scan, m % d == 0 || n <= m, "general theorem at n={n} m={m} d={d}");
        match &r.outcome {
            Outcome::Holds { rbar, .. } => {
                assert!(scan, "{}", c.id);
                for x in 0..n {
                    assert_eq!(rbar[x % m], Some((x % d) as u64), "r = rbar . q at {}", c.id);
                }
            }
            Outcome::Refuted(Witness::DescentPair { x, y, q, rx, ry }) => {
                assert!(!scan, "{}", c.id);
                assert_eq!((x % m, y % m), (*q, *q));
                assert_eq!(((x % d) as u64, (y % d) as u64), (*rx, *ry));
                assert_ne!(rx, ry);
            }
            other => panic!("{}: {other:?}", c.id),
        }
        seen += 1;
    }
    assert_eq!(seen, (1..=N_MAX).map(|n| n * n).sum::<usize>());
}

#[test]
fn existence_matches_offset_enumeration() {
    for n in 1..=EXISTS_MAX {
        for m in 1..=n {
            for d in 1..=n {
                let (src, tgt) = (cyc(n, d as u64), cyc(m, d as u64));
                let by_offsets = (0..m).any(|c| {
                    let f: Vec<usize> = (0..n).map(|x| (x + c) % m).collect();
                    (0..n).all(|x| f[(x + 1) % n] == (f[x] + 1) % m && f[x] % d == x % d)
                });
                let p = Packet {
                    family: "one pair".into(),
                    terms: vec!["finite tables".into()],
                    pres: vec![src, tgt],
                    maps: vec![],
                    claims: vec![
                        Claim {
                            id: "e".into(),
                            kind: ClaimKind::ExistsCompression { from: 0, to: 1 },
                            expect: Expect::NoPrediction,
                            lean_module: ZMOD_MODULE.into(),
                            lean_theorem: "compression_exists_iff".into(),
                        },
                        Claim {
                            id: "control".into(),
                            kind: ClaimKind::ExistsCompression { from: 0, to: 0 },
                            expect: Expect::Refuted,
                            lean_module: ZMOD_MODULE.into(),
                            lean_theorem: "compression_exists_iff".into(),
                        },
                    ],
                    budget_per_claim: BUDGET,
                };
                let r = run(&p).unwrap();
                let found = matches!(r[0].outcome, Outcome::Holds { .. });
                assert_eq!(found, by_offsets, "n={n} m={m} d={d}");
                if n % m == 0 && n % d == 0 {
                    assert_eq!(found, m % d == 0, "compression_exists_iff at n={n} m={m} d={d}");
                }
                // The identity is always a compression, so the mis-stated control is caught.
                assert_eq!(r[1].agrees, Some(false));
            }
        }
    }
}

fn small_packet() -> Packet {
    zmod_packet(4, 4, BUDGET, true)
}

#[test]
fn refusals() {
    assert!(validate(&small_packet()).is_ok());
    let mut p = small_packet();
    for c in p.claims.iter_mut() {
        if c.expect == Expect::Refuted {
            c.expect = Expect::NoPrediction;
        }
    }
    assert!(validate(&p).unwrap_err().contains("negative control"));
    let mut p = small_packet();
    p.terms.clear();
    assert!(validate(&p).is_err());
    let mut p = small_packet();
    p.pres[0].obs.pop();
    assert!(validate(&p).is_err());
    let mut p = small_packet();
    p.maps[0].table[0] = 99;
    assert!(validate(&p).is_err());
    let mut p = small_packet();
    p.claims[0].lean_theorem = " ".into();
    assert!(validate(&p).unwrap_err().contains("source binding"));
    assert!(run(&p).is_err());
}

#[test]
fn flipped_expectation_is_a_disagreement() {
    let mut p = small_packet();
    let i = p.claims.iter().position(|c| c.expect == Expect::Holds).unwrap();
    p.claims[i].expect = Expect::Refuted;
    let r = run(&p).unwrap();
    assert_eq!(r[i].agrees, Some(false));
    assert_eq!(r.iter().filter(|x| x.agrees == Some(false)).count(), 1);
}

#[test]
fn tiny_budget_is_unresolved_not_a_pass() {
    let mut p = small_packet();
    p.budget_per_claim = 3;
    let r = run(&p).unwrap();
    let big = r.iter().filter(|x| matches!(x.outcome, Outcome::Unresolved { .. })).count();
    assert!(big > 0);
    for x in &r {
        if matches!(x.outcome, Outcome::Unresolved { .. }) {
            assert_ne!(x.agrees, Some(true));
        }
    }
}

#[test]
fn lean_bindings_name_declarations_in_the_module() {
    let lean = std::fs::read_to_string(repo_root().join("lean4/OmegaCodex/ReadoutDescent.lean")).unwrap();
    let p = zmod_packet(N_MAX, EXISTS_MAX, BUDGET, true);
    let mut names: Vec<&str> = p.claims.iter().map(|c| c.lean_theorem.as_str()).collect();
    names.sort();
    names.dedup();
    assert_eq!(names.len(), 5);
    for name in names {
        let decl = [format!("theorem {name} "), format!("def {name} ")];
        assert!(decl.iter().any(|d| lean.contains(d.as_str())), "{name} not declared");
    }
    assert!(p.claims.iter().all(|c| c.lean_module == "OmegaCodex.ReadoutDescent"));
}
