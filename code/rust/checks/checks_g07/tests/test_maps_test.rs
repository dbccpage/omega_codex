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
        let d = c.params["d"] as usize;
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
                let (src, tgt) = (cyc(n, d as u64).unwrap(), cyc(m, d as u64).unwrap());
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
                            params: Default::default(),
                            kind: ClaimKind::ExistsCompression { from: 0, to: 1 },
                            expect: Expect::NoPrediction,
                            lean_module: ZMOD_MODULE.into(),
                            lean_theorem: "compression_exists_iff".into(),
                        },
                        Claim {
                            id: "control".into(),
                            params: Default::default(),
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
    let lean = std::fs::read_to_string(repo_root().join("fm/lean/Math/OmegaCodex/ReadoutDescent.lean")).unwrap();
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

// ---- DER-12201: histograms, Z[x]/(Φ_p) and F_l ----

use checks_g07::run_maps_test::{hist_receipt, HIST_L_MAX, HIST_RECEIPT};
use omega_codex_kernels::presentation::maps_test::{ev_mod, histogram_packet, histograms, phi_mod, HIST_MODULE};

#[test]
fn histogram_receipt_on_disk_matches_a_fresh_run() {
    let on_disk = std::fs::read_to_string(repo_root().join(HIST_RECEIPT)).expect("receipt present");
    assert_eq!(on_disk, render(&hist_receipt()), "{HIST_RECEIPT} is stale: rerun run_maps_test --write-all");
    let v = hist_receipt();
    assert_eq!(v["disagreements"].as_array().unwrap().len(), 0);
    assert_eq!(v["counts"]["flat along ev / expect refuted / outcome refuted"], 1);
    assert_eq!(v["counts"]["ev along nf / expect refuted / outcome refuted"], 858);
    assert_eq!(v["counts"]["ev along nf / expect holds / outcome holds"], 36);
    assert_eq!(v["flat_holds_along_ev_within_bound"].as_array().unwrap().len(), 8);
}

/// Independent check of every histogram claim: equal reports by direct evaluation, Flat by
/// direct comparison, nf by direct subtraction; no carrier tables from the packet.
#[test]
fn histogram_outcomes_match_direct_evaluation() {
    let p = histogram_packet(HIST_L_MAX, BUDGET);
    let r = run(&p).unwrap();
    let flat = |c: &[u64]| c.iter().all(|&x| x == c[0]);
    let nf = |c: &[u64]| -> Vec<i64> { c.iter().map(|&x| x as i64 - *c.last().unwrap() as i64).collect() };
    for (c, rep) in p.claims.iter().zip(r.iter()) {
        let ph = c.params["p"] as usize;
        let hs = histograms(ph, c.params["k"]);
        let holds = matches!(rep.outcome, Outcome::Holds { .. });
        if c.id.starts_with("flat along nf") {
            let ok = hs.iter().all(|a| hs.iter().all(|b| nf(a) != nf(b) || flat(a) == flat(b)));
            assert!(ok && holds, "{}", c.id);
        } else if c.id.starts_with("ev along nf") {
            let (l, z) = (c.params["l"], c.params["z"]);
            let ok = hs.iter().all(|a| hs.iter().all(|b| nf(a) != nf(b) || ev_mod(a, z, l) == ev_mod(b, z, l)));
            assert_eq!(ok, holds, "{}", c.id);
            assert_eq!(ok, phi_mod(ph, z, l) == Some(0), "ev_factors_iff_root at {}", c.id);
        } else {
            let (l, z) = (c.params["l"], c.params["z"]);
            assert_eq!(phi_mod(ph, z, l), Some(0));
            let ok = hs.iter().all(|a| hs.iter().all(|b| ev_mod(a, z, l) != ev_mod(b, z, l) || flat(a) == flat(b)));
            assert_eq!(ok, holds, "{}", c.id);
            if let Outcome::Refuted(Witness::DescentPair { x, y, .. }) = rep.outcome {
                assert_eq!(ev_mod(&hs[x], z, l), ev_mod(&hs[y], z, l));
                assert_ne!(flat(&hs[x]), flat(&hs[y]));
            }
        }
        assert_eq!(c.lean_module, HIST_MODULE);
    }
    // PR #293's pair itself: (0,0,0,2,3) and 0 at z = 3 in F_11.
    assert_eq!(ev_mod(&[0, 0, 0, 2, 3], 3, 11), Some(0));
    assert_eq!(phi_mod(5, 3, 11), Some(0));
}

#[test]
fn histogram_lean_bindings_name_declarations() {
    let lean = std::fs::read_to_string(repo_root().join("fm/lean/OmegaCodex/HistogramDescent.lean")).unwrap();
    let p = histogram_packet(HIST_L_MAX, BUDGET);
    let mut names: Vec<&str> = p.claims.iter().map(|c| c.lean_theorem.as_str()).collect();
    names.sort();
    names.dedup();
    assert_eq!(names, ["ev_factors_iff_root", "flat_descends_nf", "flat_not_descends_f11", "reduction_loses_the_fibre"]);
    for name in names {
        assert!(lean.contains(&format!("theorem {name} ")), "{name} not declared");
    }
}

#[test]
fn helpers_refuse_a_zero_modulus() {
    use omega_codex_kernels::presentation::maps_test::reduction;
    assert_eq!(cyc(0, 3), None);
    assert_eq!(cyc(4, 0), None);
    assert_eq!(reduction(4, 0), None);
    assert_eq!(reduction(4, 2), Some(vec![0, 1, 0, 1]));
    assert_eq!(phi_mod(5, 3, 0), None);
    assert_eq!(ev_mod(&[1, 2], 3, 0), None);
    assert_eq!(phi_mod(5, 3, 1u64 << 33), None);
    // z larger than l is reduced first: 14 = 3 mod 11
    assert_eq!(phi_mod(5, 14, 11), Some(0));
}

#[test]
fn every_claim_carries_its_parameters() {
    for c in &zmod_packet(N_MAX, EXISTS_MAX, BUDGET, true).claims {
        let (n, m, d) = (c.params["n"], c.params["m"], c.params["d"]);
        assert!(c.id.ends_with(&format!("n={n} m={m} d={d}")), "{}", c.id);
    }
    for c in &histogram_packet(HIST_L_MAX, BUDGET).claims {
        assert!(c.id.contains(&format!("p={}", c.params["p"])), "{}", c.id);
        if let Some(l) = c.params.get("l") {
            assert!(c.id.contains(&format!("l={l} z={}", c.params["z"])), "{}", c.id);
        }
    }
}

// ---- DER-12202: existence of a compression off the terms (run 004) ----

use checks_g07::run_maps_test::{exists_receipt, EXISTS_N_MAX, EXISTS_RECEIPT};
use omega_codex_kernels::presentation::maps_test::zmod_exists_packet;

#[test]
fn exists_receipt_on_disk_matches_a_fresh_run_and_pinned_counts() {
    let v = exists_receipt();
    let on_disk = std::fs::read_to_string(repo_root().join(EXISTS_RECEIPT)).expect("receipt present");
    assert_eq!(on_disk, render(&v), "{EXISTS_RECEIPT} is stale: rerun run_maps_test --write-all");
    assert_eq!(v["claims"], 4900);
    assert_eq!(v["disagreements"].as_array().unwrap().len(), 0);
    assert_eq!(v["counts"]["m does not divide n / expect refuted / outcome refuted"], 3704);
    assert_eq!(v["counts"]["m | n, m < n, d does not divide m / expect refuted / outcome refuted"], 777);
    assert_eq!(v["counts"]["m | n, d | m / expect holds / outcome holds"], 203);
    assert_eq!(v["counts"]["m = n, d does not divide m / expect holds / outcome holds"], 216);
    let found = v["first_compression_found_with_d_not_dividing_m"].as_array().unwrap();
    assert_eq!(found.len(), 216);
    assert!(found.iter().all(|s| s.as_str().unwrap().ends_with(": the identity")));
}

/// Independent existence: a step-commuting map is `x -> x + c mod m` (it is fixed by f(0)),
/// and it must commute at the wrap `n - 1 -> 0` and keep the readout.
fn exists_by_offsets(n: usize, m: usize, d: usize) -> bool {
    (0..m).any(|c| {
        let f: Vec<usize> = (0..n).map(|x| (x + c) % m).collect();
        (0..n).all(|x| f[(x + 1) % n] == (f[x] + 1) % m && f[x] % d == x % d)
    })
}

#[test]
fn run_004_matches_offset_enumeration_and_the_general_theorem() {
    let p = zmod_exists_packet(EXISTS_N_MAX, BUDGET);
    let reports = run(&p).unwrap();
    assert_eq!(p.claims.len(), (1..=EXISTS_N_MAX).map(|n| n * n).sum::<usize>());
    for (c, r) in p.claims.iter().zip(reports.iter()) {
        let (n, m, d) = (c.params["n"] as usize, c.params["m"] as usize, c.params["d"] as usize);
        let by_offsets = exists_by_offsets(n, m, d);
        assert_eq!(by_offsets, n % m == 0 && (m % d == 0 || m == n), "general theorem at {}", c.id);
        match &r.outcome {
            Outcome::Holds { found, .. } => {
                assert!(by_offsets, "{}", c.id);
                for x in 0..n {
                    assert_eq!(found[(x + 1) % n], (found[x] + 1) % m, "action square at {}", c.id);
                    assert_eq!(found[x] % d, x % d, "observer square at {}", c.id);
                }
            }
            Outcome::Refuted(Witness::NoCarrierMap { .. }) => assert!(!by_offsets, "{}", c.id),
            other => panic!("{}: {other:?}", c.id),
        }
        assert_eq!(r.agrees, Some(true), "{}", c.id);
    }
}

#[test]
fn run_004_binding_and_parameters() {
    let lean = std::fs::read_to_string(repo_root().join("fm/lean/Math/OmegaCodex/ReadoutDescent.lean")).unwrap();
    assert!(lean.contains("theorem compression_exists_iff_general "));
    for c in &zmod_exists_packet(EXISTS_N_MAX, BUDGET).claims {
        assert_eq!(c.lean_theorem, "compression_exists_iff_general");
        let (n, m, d) = (c.params["n"], c.params["m"], c.params["d"]);
        assert!(c.id.ends_with(&format!("n={n} m={m} d={d}")), "{}", c.id);
    }
}
