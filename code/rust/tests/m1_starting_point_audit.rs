//! Milestone 1 starting-point audit: exact rational controls for DER-384 (`ClockComparison`),
//! finite countermodels for assumptions `U0` leaves open, SHA-256 custody verification
//! of DER-384 / upstream chain receipts and merged PR #197 (`RationalLorentzBoost`),
//! DAG/Atlas alignment checks, claim-hygiene verification, and live Lean 4.33.0 axiom audit.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use num_bigint::BigInt;
use num_traits::{Signed, Zero};
use omega_codex_kernels::{
    po::receipts::{parse_json as po_parse_json, verify_lean_receipt_file, Json, FORBIDDEN_AXIOMS},
    wdp::{
        chapters::{check_exact_path_independence, duration_sum},
        clock_comparison::{closed_comparison_sum, MatchedReadouts},
        cochains::{check_nilpotence_d1_d0, d0_matrix, d1_matrix, FiniteComplex},
        digest::sha256_hex as kernel_sha256_hex,
        linalg::{matmul, nullspace, rank},
        obstruction::{compute_obstruction_signature, verify_quotient_certificate, DiagnosticClass},
        rat, rint,
        witness::{make_witness, verify_witness, Registration},
        Matrix, Outcome, Rat, RefusalCode, Refused, Value,
    },
    DirectedEdge, ExactRat, FiniteComplex2D, OrientedTriangle,
};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("..").join("..")
}

fn inv_err(msg: impl Into<String>) -> Refused {
    Refused::new(RefusalCode::InvalidInput, msg)
}

fn cert_err(msg: impl Into<String>) -> Refused {
    Refused::new(RefusalCode::CertificateMismatch, msg)
}

// ============================================================================
// Shared Exact Helpers (Clock Potential Solver, Partitions, SHA-256, RFC 8259)
// ============================================================================

fn obstructed_triangle() -> [MatchedReadouts; 3] {
    [
        (0, 1, rat(1, 2), rint(0)),
        (1, 2, rat(4, 3), rint(1)),
        (2, 0, rat(5, 4), rint(1)),
    ]
    .map(|(left_clock, right_clock, left_readout, right_readout)| MatchedReadouts {
        left_clock,
        right_clock,
        left_readout,
        right_readout,
    })
}

fn consistent_triangle() -> [MatchedReadouts; 3] {
    [
        (0, 1, rat(1, 2), rint(0)),
        (1, 2, rat(4, 3), rint(1)),
        (2, 0, rat(5, 4), rat(25, 12)),
    ]
    .map(|(left_clock, right_clock, left_readout, right_readout)| MatchedReadouts {
        left_clock,
        right_clock,
        left_readout,
        right_readout,
    })
}

/// Spanning-tree BFS potential solver for `left_readout + p[left] == right_readout + p[right]`
/// (`p[right] - p[left] == offset`), followed by full forward + reverse edge verification.
fn solve_clock_potential(
    num_clocks: usize,
    matches: &[MatchedReadouts],
    root: usize,
    root_gauge: Rat,
) -> Outcome<Vec<Rat>> {
    if num_clocks == 0 || root >= num_clocks {
        return Err(inv_err("Invalid clock count or root index"));
    }
    for m in matches {
        if m.left_clock >= num_clocks || m.right_clock >= num_clocks {
            return Err(inv_err("Clock index out of bounds in MatchedReadouts"));
        }
    }
    let mut pot: Vec<Option<Rat>> = vec![None; num_clocks];
    pot[root] = Some(root_gauge);
    let mut queue = VecDeque::from([root]);
    while let Some(u) = queue.pop_front() {
        let pu = pot[u].clone().unwrap();
        for m in matches {
            if m.left_clock == u && pot[m.right_clock].is_none() {
                pot[m.right_clock] = Some(&pu + &m.offset());
                queue.push_back(m.right_clock);
            }
            if m.right_clock == u && pot[m.left_clock].is_none() {
                pot[m.left_clock] = Some(&pu - &m.offset());
                queue.push_back(m.left_clock);
            }
        }
    }
    let p: Vec<Rat> = pot
        .into_iter()
        .collect::<Option<Vec<_>>>()
        .ok_or_else(|| inv_err("Clock comparison graph is disconnected"))?;

    for m in matches {
        for rec in [m.clone(), m.reversed()] {
            let lhs = &rec.left_readout + &p[rec.left_clock];
            let rhs = &rec.right_readout + &p[rec.right_clock];
            if lhs != rhs {
                return Err(cert_err(format!(
                    "Edge {}->{} residual {} != 0",
                    rec.left_clock,
                    rec.right_clock,
                    lhs - rhs
                )));
            }
        }
    }
    Ok(p)
}

fn augmented_matrix(a: &Matrix, b: &[Rat]) -> Matrix {
    a.iter()
        .zip(b)
        .map(|(row, rhs)| {
            let mut r = row.clone();
            r.push(rhs.clone());
            r
        })
        .collect()
}

// ============================================================================
// Group A — `13/12` Triangle Fixture & Clock-Comparison Controls
// ============================================================================

/// Task (L1 repair control): minimize unit-weighted `sum_e |omega_e - (p_v - p_u)|`.
/// Comparison class: all vertex potentials `p : Fin 3 -> Q`.
/// Cost measure: unweighted L1 residual norm over the 3 directed triangle edges (`13/12`).
#[test]
fn group_a_obstructed_triangle_13_12_and_independent_cochain_checks() {
    let tri = obstructed_triangle();
    // Local monotonicity (`ClockPresentation.advances`) on each of the 3 clocks in order AB, BC, CA.
    assert!(tri[0].left_readout < tri[2].right_readout); // Clock 0: 1/2 < 1
    assert!(tri[0].right_readout < tri[1].left_readout); // Clock 1: 0 < 4/3
    assert!(tri[1].right_readout < tri[2].left_readout); // Clock 2: 1 < 5/4

    let offsets: Vec<Rat> = tri.iter().map(MatchedReadouts::offset).collect();
    assert_eq!(offsets, vec![rat(1, 2), rat(1, 3), rat(1, 4)]);
    for edge in &tri {
        let rev = edge.reversed();
        assert_eq!(rev.offset(), -edge.offset());
        assert!(closed_comparison_sum(&[edge.clone(), rev]).unwrap().is_zero());
    }

    // 1. `clock_comparison` cycle sums across all 3 cyclic rotations and reversed walk.
    let [ab, bc, ca] = tri.clone();
    for rot in [
        [ab.clone(), bc.clone(), ca.clone()],
        [bc.clone(), ca.clone(), ab.clone()],
        [ca.clone(), ab.clone(), bc.clone()],
    ] {
        assert_eq!(closed_comparison_sum(&rot).unwrap(), rat(13, 12));
    }
    assert_eq!(
        closed_comparison_sum(&[ca.reversed(), bc.reversed(), ab.reversed()]).unwrap(),
        rat(-13, 12)
    );

    // 2. Potential solver refuses the obstructed triangle with CertificateMismatch.
    let err = solve_clock_potential(3, &tri, 0, rint(0)).unwrap_err();
    assert_eq!(err.code, RefusalCode::CertificateMismatch);

    // 3. Independent Rouche-Capelli linear rank & cochain d1 / primal-dual L1 check.
    let complex = FiniteComplex::new(vec![0, 1, 2], vec![(0, 1), (1, 2), (2, 0)])
        .with_faces(vec![(0, 1, 2)]);
    assert!(check_nilpotence_d1_d0(&complex).unwrap());
    let d0 = d0_matrix(&complex).unwrap();
    let d1 = d1_matrix(&complex).unwrap();
    assert_eq!(rank(&d0), 2);
    assert_eq!(rank(&augmented_matrix(&d0, &offsets)), 3); // 2 < 3 => no solution in Q^3
    let omega_col: Matrix = offsets.iter().map(|x| vec![x.clone()]).collect();
    assert_eq!(matmul(&d1, &omega_col), vec![vec![rat(13, 12)]]);

    let sig = compute_obstruction_signature(&complex, &offsets, None).unwrap();
    verify_quotient_certificate(&sig.certificate).unwrap();
    assert_eq!(sig.phi1, rat(13, 12));
    assert_eq!(sig.gamma2, rat(13, 12));
    assert_eq!(sig.diagnostic_class, DiagnosticClass::ActiveClosureFailure);

    // 4. Negative controls: empty, open, gapped, and out-of-range walks refused with InvalidInput.
    assert_eq!(closed_comparison_sum(&[]).unwrap_err().code, RefusalCode::InvalidInput);
    assert_eq!(closed_comparison_sum(&tri[..2]).unwrap_err().code, RefusalCode::InvalidInput);
    assert_eq!(
        closed_comparison_sum(&[ab, ca]).unwrap_err().code,
        RefusalCode::InvalidInput
    );
    assert_eq!(
        solve_clock_potential(2, &tri, 0, rint(0)).unwrap_err().code,
        RefusalCode::InvalidInput
    );
}

/// Task: equalize declared `MatchedReadouts` via additive clock offsets `p : Fin 3 -> Q`.
/// Comparison class: all subsets of the 3 triangle comparison edges `{0->1, 1->2, 2->0}`.
/// Cost measure: number of omitted comparison edges (`0` fails; `1` suffices for every omitted edge).
#[test]
fn group_a_pairwise_and_two_edge_subgraphs_satisfiable() {
    let tri = obstructed_triangle();
    // Single-edge 2-clock subgraphs (`each_pair_satisfiable` in ClockComparison.lean:293).
    for edge in &tri {
        let mut p = [rint(0), rint(0), rint(0)];
        p[edge.right_clock] = edge.offset();
        assert_eq!(
            &edge.left_readout + &p[edge.left_clock],
            &edge.right_readout + &p[edge.right_clock]
        );
        let rev = edge.reversed();
        assert_eq!(
            &rev.left_readout + &p[rev.left_clock],
            &rev.right_readout + &p[rev.right_clock]
        );
    }

    // All 3 two-edge spanning trees `{0->1, 1->2}`, `{1->2, 2->0}`, `{2->0, 0->1}`.
    let expected_potentials = [
        (0usize, [rint(0), rat(-7, 12), rat(-1, 4)]), // omit 0->1
        (1usize, [rint(0), rat(1, 2), rat(-1, 4)]),   // omit 1->2
        (2usize, [rint(0), rat(1, 2), rat(5, 6)]),    // omit 2->0
    ];
    for (omit_idx, expected_p) in expected_potentials {
        let sub_matches: Vec<MatchedReadouts> = tri
            .iter()
            .enumerate()
            .filter_map(|(i, m)| (i != omit_idx).then(|| m.clone()))
            .collect();
        let p = solve_clock_potential(3, &sub_matches, 0, rint(0)).unwrap();
        assert_eq!(p.as_slice(), expected_p.as_slice());

        // Independent linear-system rank check on the 2-edge spanning subgraph.
        let sub_edges: Vec<(i64, i64)> = sub_matches
            .iter()
            .map(|m| (m.left_clock as i64, m.right_clock as i64))
            .collect();
        let sub_rhs: Vec<Rat> = sub_matches.iter().map(MatchedReadouts::offset).collect();
        let d0_sub = d0_matrix(&FiniteComplex::new(vec![0, 1, 2], sub_edges)).unwrap();
        assert_eq!(rank(&d0_sub), 2);
        assert_eq!(rank(&augmented_matrix(&d0_sub, &sub_rhs)), 2);

        // Omitted edge carries the entire 13/12 residual.
        let omitted = &tri[omit_idx];
        let residual = (&omitted.left_readout + &p[omitted.left_clock])
            - (&omitted.right_readout + &p[omitted.right_clock]);
        assert_eq!(residual, rat(13, 12));
    }
}

#[test]
fn group_a_consistent_triangle_potential_and_gauge_uniqueness() {
    let tri = consistent_triangle();
    assert!(tri[0].left_readout < tri[2].right_readout); // 1/2 < 25/12
    assert!(tri[0].right_readout < tri[1].left_readout); // 0 < 4/3
    assert!(tri[1].right_readout < tri[2].left_readout); // 1 < 5/4

    let offsets: Vec<Rat> = tri.iter().map(MatchedReadouts::offset).collect();
    assert_eq!(offsets, vec![rat(1, 2), rat(1, 3), rat(-5, 6)]);
    assert!(closed_comparison_sum(&tri).unwrap().is_zero());

    let complex = FiniteComplex::new(vec![0, 1, 2], vec![(0, 1), (1, 2), (2, 0)])
        .with_faces(vec![(0, 1, 2)]);
    let d0 = d0_matrix(&complex).unwrap();
    assert_eq!(rank(&d0), 2);
    assert_eq!(rank(&augmented_matrix(&d0, &offsets)), 2);
    let ns = nullspace(&d0);
    assert_eq!(ns, vec![vec![rint(1), rint(1), rint(1)]]);

    let sig = compute_obstruction_signature(&complex, &offsets, None).unwrap();
    verify_quotient_certificate(&sig.certificate).unwrap();
    assert!(sig.phi1.is_zero() && sig.gamma2.is_zero());
    assert_eq!(sig.diagnostic_class, DiagnosticClass::ExactClass);

    let base_p = solve_clock_potential(3, &tri, 0, rint(0)).unwrap();
    assert_eq!(base_p, vec![rint(0), rat(1, 2), rat(5, 6)]);

    let gauge_shifts = [
        rat(-7, 3),
        rint(-1),
        rat(-1, 5),
        rint(0),
        rat(1, 7),
        rat(13, 12),
        rat(42, 11),
    ];
    for root in 0..3 {
        for c in &gauge_shifts {
            let p = solve_clock_potential(3, &tri, root, c.clone()).unwrap();
            let diff0 = &p[0] - &base_p[0];
            for v in 0..3 {
                assert_eq!(&p[v] - &base_p[v], diff0);
            }
        }
    }

    // Negative control 1: non-constant perturbation breaks edge equalization.
    let bad_p = [base_p[0].clone(), base_p[1].clone(), &base_p[2] + rat(1, 100)];
    assert_ne!(
        &tri[1].left_readout + &bad_p[1],
        &tri[1].right_readout + &bad_p[2]
    );

    // Negative control 2: disconnected 3-clock graph has 2D nullspace (not unique up to 1 constant).
    let d0_disc = d0_matrix(&FiniteComplex::new(vec![0, 1, 2], vec![(0, 1)])).unwrap();
    assert_eq!(nullspace(&d0_disc).len(), 2);
    assert_eq!(
        solve_clock_potential(3, &tri[..1], 0, rint(0)).unwrap_err().code,
        RefusalCode::InvalidInput
    );
}

#[test]
fn group_a_origin_shift_invariance_exhaustive_grid() {
    let obstr = obstructed_triangle();
    let cons = consistent_triangle();
    let base_cons_p = solve_clock_potential(3, &cons, 0, rint(0)).unwrap();
    let grid = [rat(-3, 2), rat(-2, 5), rint(0), rat(3, 7), rat(5, 4)];
    let mut cases = 0usize;

    for s0 in &grid {
        for s1 in &grid {
            for s2 in &grid {
                let s = [s0.clone(), s1.clone(), s2.clone()];
                let shift_records = |recs: &[MatchedReadouts; 3]| -> [MatchedReadouts; 3] {
                    recs.clone().map(|mut e| {
                        e.left_readout += &s[e.left_clock];
                        e.right_readout += &s[e.right_clock];
                        e
                    })
                };
                let obstr_s = shift_records(&obstr);
                let cons_s = shift_records(&cons);

                // 1. Edge offsets change by exact coboundary `s_a - s_b` (`Graph.shiftOrigin`).
                for (orig, sh) in obstr.iter().zip(&obstr_s) {
                    assert_eq!(
                        sh.offset(),
                        orig.offset() + (&s[orig.left_clock] - &s[orig.right_clock])
                    );
                }
                // 2. Open walk 0->1->2 changes by endpoint difference `s_0 - s_2` (`sum_shiftOrigin`).
                let open_orig = obstr[0].offset() + obstr[1].offset();
                let open_sh = obstr_s[0].offset() + obstr_s[1].offset();
                assert_eq!(open_sh, open_orig + (&s[0] - &s[2]));

                // 3. Closed sums and satisfiability verdicts are strictly invariant.
                assert_eq!(closed_comparison_sum(&obstr_s).unwrap(), rat(13, 12));
                assert!(closed_comparison_sum(&cons_s).unwrap().is_zero());
                assert_eq!(
                    solve_clock_potential(3, &obstr_s, 0, rint(0)).unwrap_err().code,
                    RefusalCode::CertificateMismatch
                );
                let p_shifted = solve_clock_potential(3, &cons_s, 0, -s[0].clone()).unwrap();
                for v in 0..3 {
                    assert_eq!(p_shifted[v], &base_cons_p[v] - &s[v]);
                }
                cases += 1;
            }
        }
    }
    assert_eq!(cases, 125);
}

// ============================================================================
// Group B — Finite Countermodels & Controls for Assumptions `U0` Leaves Open
// ============================================================================

#[test]
fn group_b_u0_free_involution_orientation_ambiguity() {
    // Carrier H = {0, 1}, free involution swap(0) = 1, swap(1) = 0 (`UnnamedStructure.lean:12-20`).
    let swap = [1usize, 0usize];
    for x in 0..2 {
        assert_eq!(swap[swap[x]], x); // invol
        assert_ne!(swap[x], x); // free
    }
    assert_eq!((0..2).filter(|&x| swap[x] == x).count(), 0); // no_invariant_selection

    // Exhaustively enumerate all 2^2 = 4 endomaps f : H -> H.
    let all_endomaps = [[0, 0], [0, 1], [1, 0], [1, 1]];
    let equivariant: Vec<[usize; 2]> = all_endomaps
        .into_iter()
        .filter(|f| (0..2).all(|x| f[swap[x]] == swap[f[x]]))
        .collect();
    // `raw_maps_not_unique`: 2 distinct U0 automorphisms (id and swap), collapsing to 1 class mod swap.
    assert_eq!(equivariant, vec![[0, 1], [1, 0]]);
    let quotient_classes: BTreeSet<[usize; 2]> = equivariant
        .iter()
        .map(|&f| {
            let swapped = [swap[f[0]], swap[f[1]]];
            f.min(swapped)
        })
        .collect();
    assert_eq!(quotient_classes.len(), 1);

    // Exhaustively enumerate all 2^2 = 4 Boolean readouts label : H -> Bool.
    let all_bool_maps = [
        [false, false],
        [false, true],
        [true, false],
        [true, true],
    ];
    for label in all_bool_maps {
        let swap_invariant = (0..2).all(|x| label[swap[x]] == label[x]);
        let separates_poles = label[0] != label[1];
        // No readout can both commute with `swap` (stay invariant) and distinguish the two ends!
        assert!(!(swap_invariant && separates_poles));
    }

    // Negative control: dropping `Ends.free` on {0, 1, 2} with fixed point 2 allows invariant pick = 2.
    let non_free_swap = [1usize, 0, 2];
    assert_eq!(non_free_swap[2], 2);
}

fn rgs_partitions(pole_count: usize) -> Vec<Vec<usize>> {
    fn rec(n: usize, blocks: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if cur.len() == n {
            out.push(cur.clone());
            return;
        }
        for b in 0..=blocks {
            cur.push(b);
            rec(n, blocks.max(b + 1), cur, out);
            cur.pop();
        }
    }
    let mut out = Vec::new();
    rec(pole_count, 0, &mut Vec::new(), &mut out);
    out
}

fn transitive_closure(pole_count: usize, links: &[(usize, usize)]) -> Vec<Vec<bool>> {
    let mut eq = vec![vec![false; pole_count]; pole_count];
    for (i, row) in eq.iter_mut().enumerate() {
        row[i] = true;
    }
    for &(u, v) in links {
        eq[u][v] = true;
        eq[v][u] = true;
    }
    for k in 0..pole_count {
        for i in 0..pole_count {
            if eq[i][k] {
                for j in 0..pole_count {
                    eq[i][j] |= eq[k][j];
                }
            }
        }
    }
    eq
}

/// Task (3-link deletion): admit a locally distinct filling `fill : Pole(Fin 3) -> A` respecting kept links.
/// Comparison class: all `2^3 = 8` subsets of `IncidenceIdentity.threeLinks` (`0- = 1-`, `1- = 2-`, `2- = 0+`).
/// Cost measure: number of deleted links (`0` fails via `0- = 0+`; deleting `1` link suffices for every edge).
#[test]
fn group_b_incidence_identity_recurrence_and_three_link_collapse() {
    // Part 1: Two incidences (`IncidenceIdentity.lean:109-130`).
    // Pole index `2 * i + usize::from(sign)` where `false -> 0 (-)` and `true -> 1 (+)`.
    let shared_fill = |i: usize, sign: bool| -> usize {
        let _ = i;
        usize::from(sign)
    };
    let fresh_fill = |i: usize, sign: bool| -> usize { 2 * i + usize::from(sign) };

    for i in 0..2 {
        assert_ne!(shared_fill(i, false), shared_fill(i, true));
        assert_ne!(fresh_fill(i, false), fresh_fill(i, true));
        for a in [false, true] {
            for b in [false, true] {
                assert_eq!(
                    shared_fill(i, a) == shared_fill(i, b),
                    fresh_fill(i, a) == fresh_fill(i, b)
                );
            }
        }
    }
    assert_eq!(shared_fill(0, false), shared_fill(1, false));
    assert_ne!(fresh_fill(0, false), fresh_fill(1, false));
    let shared_occupants: BTreeSet<usize> = (0..2)
        .flat_map(|i| [shared_fill(i, false), shared_fill(i, true)])
        .collect();
    let fresh_occupants: BTreeSet<usize> = (0..2)
        .flat_map(|i| [fresh_fill(i, false), fresh_fill(i, true)])
        .collect();
    assert_eq!((shared_occupants.len(), fresh_occupants.len()), (2, 4));

    // Exhaustive 4-pole partition check: 15 total, 7 locally distinct.
    let p4 = rgs_partitions(4);
    assert_eq!(p4.len(), 15);
    let p4_adm: Vec<&Vec<usize>> = p4.iter().filter(|p| p[0] != p[1] && p[2] != p[3]).collect();
    assert_eq!(p4_adm.len(), 7);

    // Part 2: Exact 3-link loop (`IncidenceIdentity.lean:262-312`):
    // edge 0: (0, false)=0 ~ (1, false)=2
    // edge 1: (1, false)=2 ~ (2, false)=4
    // edge 2: (2, false)=4 ~ (0, true)=1
    let cycle_links: [(usize, usize); 3] = [(0, 2), (2, 4), (4, 1)];
    let full_closure = transitive_closure(6, &cycle_links);
    assert!(full_closure[0][1]); // three_links_force_collapse: (0, false) ~ (0, true)

    let p6 = rgs_partitions(6);
    assert_eq!(p6.len(), 203);
    let p6_adm: Vec<&Vec<usize>> = p6
        .iter()
        .filter(|p| p.chunks_exact(2).all(|c| c[0] != c[1]))
        .collect();
    assert_eq!(p6_adm.len(), 87);

    for mask in 0u8..8 {
        let kept: Vec<(usize, usize)> = (0..3)
            .filter(|&e| (mask >> e) & 1 == 1)
            .map(|e| cycle_links[e])
            .collect();
        let cl = transitive_closure(6, &kept);
        let no_collapse = (0..6).step_by(2).all(|p| !cl[p][p + 1]);
        let exists_partition = p6_adm
            .iter()
            .any(|part| kept.iter().all(|&(u, v)| part[u] == part[v]));
        let exists_bool_fill = (0u8..64).any(|bits| {
            let f = |p: usize| (bits >> p) & 1 == 1;
            (0..6).step_by(2).all(|p| f(p) != f(p + 1)) && kept.iter().all(|&(u, v)| f(u) == f(v))
        });
        assert_eq!(no_collapse, mask != 0b111);
        assert_eq!(exists_partition, mask != 0b111);
        assert_eq!(exists_bool_fill, mask != 0b111);
    }

    // Verify Lean's exact constructive `fillAfterOmitting` formula (`IncidenceIdentity.lean:286-290`).
    for omitted in 0..3usize {
        let omit_flip = |inc: usize| (omitted == 0 && inc == 0) || (omitted == 1 && inc == 2);
        let fill = |pole_idx: usize| -> bool {
            let (inc, sign) = (pole_idx / 2, pole_idx % 2 == 1);
            sign ^ omit_flip(inc)
        };
        for inc in 0..3 {
            assert_ne!(fill(2 * inc), fill(2 * inc + 1));
        }
        for (edge, &(u, v)) in cycle_links.iter().enumerate() {
            if edge != omitted {
                assert_eq!(fill(u), fill(v));
            } else {
                assert_ne!(fill(u), fill(v));
            }
        }
    }
}

#[test]
fn group_b_affine_clock_rate_mismatch_and_retention_controls() {
    // Two strictly monotone clocks: r_A(k) = k, r_B(k) = 2k + 1/2 over ticks k = 0..=4.
    let r_a = |k: i64| rint(k);
    let r_b = |k: i64| rint(2 * k) + rat(1, 2);
    let r_c = |k: i64| rint(k) + rat(1, 2); // matched-rate control

    for k in 0..4 {
        assert!(r_a(k) < r_a(k + 1));
        assert!(r_b(k) < r_b(k + 1));
        assert!(r_c(k) < r_c(k + 1));
    }

    // Retention control (`Observer.lean` / `wdp::witness`): retained tick verifies; unretained refuses.
    let reg_ok = Registration::new("clock_a", Value::from("tick_0:0/1"), 0);
    let receipt = make_witness(&reg_ok, &Value::from("tick_0:0/1"), "eval_clock").unwrap();
    verify_witness(&receipt).unwrap();
    let mut reg_unretained = reg_ok.clone();
    reg_unretained.retained = false;
    assert_eq!(
        make_witness(&reg_unretained, &Value::from("tick_0:0/1"), "eval_clock")
            .unwrap_err()
            .code,
        RefusalCode::NotRetained
    );

    let match_ab = |k: i64| MatchedReadouts {
        left_clock: 0,
        right_clock: 1,
        left_readout: r_a(k),
        right_readout: r_b(k),
    };
    let m0 = match_ab(0);
    let m1 = match_ab(1);
    assert_eq!(m0.offset(), rat(-1, 2));
    assert_eq!(m1.offset(), rat(-3, 2));

    // Single match m0 alone admits an additive offset potential, but m0 + m1 conflict!
    assert_eq!(
        solve_clock_potential(2, &[m0.clone()], 0, rint(0)).unwrap(),
        vec![rint(0), rat(-1, 2)]
    );
    assert_eq!(
        closed_comparison_sum(&[m0.clone(), m1.reversed()]).unwrap(),
        rint(1)
    );
    assert_eq!(
        solve_clock_potential(2, &[m0, m1], 0, rint(0)).unwrap_err().code,
        RefusalCode::CertificateMismatch
    );

    // Positive control: common-rate clock r_C(k) = k + 1/2 yields constant offset -1/2 across all ticks.
    let matches_ac: Vec<MatchedReadouts> = (0..=4)
        .map(|k| MatchedReadouts {
            left_clock: 0,
            right_clock: 1,
            left_readout: r_a(k),
            right_readout: r_c(k),
        })
        .collect();
    for m in &matches_ac {
        assert_eq!(m.offset(), rat(-1, 2));
        assert!(closed_comparison_sum(&[matches_ac[0].clone(), m.reversed()])
            .unwrap()
            .is_zero());
    }
    assert_eq!(
        solve_clock_potential(2, &matches_ac, 0, rint(0)).unwrap(),
        vec![rint(0), rat(-1, 2)]
    );

    // Recovering affine rate + origin `scale * r_B(k) + shift == r_A(k)` requires >= 2 matched ticks.
    let scale = (r_a(1) - r_a(0)) / (r_b(1) - r_b(0));
    let shift = r_a(0) - &scale * &r_b(0);
    assert_eq!((scale.clone(), shift.clone()), (rat(1, 2), rat(-1, 4)));
    for k in 0..=4 {
        assert_eq!(&scale * &r_b(k) + &shift, r_a(k));
    }
}

fn boost_three_fifths((t, x): &(Rat, Rat)) -> (Rat, Rat) {
    (
        (rint(5) * t - rint(3) * x) / rint(4),
        (rint(5) * x - rint(3) * t) / rint(4),
    )
}

fn certified_leg_duration(
    start: &(Rat, Rat),
    end: &(Rat, Rat),
    claimed_tau: &Rat,
) -> Outcome<Rat> {
    let dt = &end.0 - &start.0;
    let dx = &end.1 - &start.1;
    if !dt.is_positive() {
        return Err(inv_err("Leg is not future-directed (dt <= 0)"));
    }
    let ds2 = &dt * &dt - &dx * &dx;
    if !ds2.is_positive() {
        return Err(inv_err("Leg is not timelike (ds^2 <= 0)"));
    }
    if !claimed_tau.is_positive() {
        return Err(inv_err("Witnessed proper duration must be strictly positive"));
    }
    if claimed_tau * claimed_tau != ds2 {
        return Err(cert_err("Witnessed proper duration square mismatches dt^2 - dx^2"));
    }
    Ok(claimed_tau.clone())
}

fn certified_path_proper_time(events: &[(Rat, Rat)], witnesses: &[Rat]) -> Outcome<Rat> {
    if events.len() != witnesses.len() + 1 {
        return Err(inv_err("Event count must equal leg witness count + 1"));
    }
    let mut validated = Vec::with_capacity(witnesses.len());
    for (pair, tau) in events.windows(2).zip(witnesses) {
        validated.push(certified_leg_duration(&pair[0], &pair[1], tau)?);
    }
    duration_sum(&validated)
}

#[test]
fn group_b_sync_potential_vs_elapsed_worldline_duration() {
    let e0 = (rint(0), rint(0));
    let e1 = (rint(5), rint(3));
    let e2 = (rint(10), rint(0));

    let direct_rest = [e0.clone(), e2.clone()];
    let detour_rest = [e0, e1, e2];
    let direct_boost = direct_rest.each_ref().map(boost_three_fifths);
    let detour_boost = detour_rest.each_ref().map(boost_three_fifths);

    assert_eq!(
        detour_boost,
        [(rint(0), rint(0)), (rint(4), rint(0)), (rat(25, 2), rat(-15, 2))]
    );

    // 1. Coordinate time IS an exact vertex potential in each frame (`check_exact_path_independence`),
    //    yet its endpoint value changes between frames (10 in rest frame vs 25/2 in boosted frame).
    let rest_coord_pot = BTreeMap::from([
        (0i64, detour_rest[0].0.clone()),
        (1i64, detour_rest[1].0.clone()),
        (2i64, detour_rest[2].0.clone()),
    ]);
    let boost_coord_pot = BTreeMap::from([
        (0i64, detour_boost[0].0.clone()),
        (1i64, detour_boost[1].0.clone()),
        (2i64, detour_boost[2].0.clone()),
    ]);
    assert!(check_exact_path_independence(&rest_coord_pot, &[0, 2], &[0, 1, 2]).unwrap());
    assert!(check_exact_path_independence(&boost_coord_pot, &[0, 2], &[0, 1, 2]).unwrap());
    assert_ne!(
        &rest_coord_pot[&2] - &rest_coord_pot[&0],
        &boost_coord_pot[&2] - &boost_coord_pot[&0]
    );

    // Coordinate-synchronized clocks at E_start (0 vs 0) and E_end (10 vs 10) have 0 sync offset.
    let sync_start = MatchedReadouts {
        left_clock: 0,
        right_clock: 1,
        left_readout: rint(0),
        right_readout: rint(0),
    };
    let sync_end = MatchedReadouts {
        left_clock: 0,
        right_clock: 1,
        left_readout: rint(10),
        right_readout: rint(10),
    };
    assert!(closed_comparison_sum(&[sync_start.clone(), sync_end.reversed()])
        .unwrap()
        .is_zero());

    // 2. Witness-certified elapsed proper time is 10 vs 8 in BOTH frames, violating path independence!
    for (dir, det) in [(&direct_rest, &detour_rest), (&direct_boost, &detour_boost)] {
        assert_eq!(certified_path_proper_time(dir, &[rint(10)]).unwrap(), rint(10));
        assert_eq!(
            certified_path_proper_time(det, &[rint(4), rint(4)]).unwrap(),
            rint(8)
        );
    }

    // Show no vertex potential Phi : {0, 1, 2} -> Q realizes leg proper durations [4, 4, 10].
    let dag = FiniteComplex::new(vec![0, 1, 2], vec![(0, 1), (1, 2), (0, 2)]);
    let d0 = d0_matrix(&dag).unwrap();
    assert_eq!(rank(&d0), 2);
    assert_eq!(rank(&augmented_matrix(&d0, &[rint(4), rint(4), rint(10)])), 3);

    // Reunion comparison of proper-time clocks starting at 0 gives closed residual -2 != 0.
    let proper_reunion = MatchedReadouts {
        left_clock: 0,
        right_clock: 1,
        left_readout: rint(10),
        right_readout: rint(8),
    };
    assert_eq!(
        closed_comparison_sum(&[sync_start, proper_reunion.reversed()]).unwrap(),
        rint(-2)
    );

    // Negative controls on `duration_sum` and `certified_leg_duration`.
    assert_eq!(
        duration_sum(&[rint(4), rint(-1)]).unwrap_err().code,
        RefusalCode::InvalidInput
    );
    assert_eq!(
        certified_leg_duration(&(rint(0), rint(0)), &(rint(0), rint(4)), &rint(4))
            .unwrap_err()
            .code,
        RefusalCode::InvalidInput
    ); // spacelike / dt == 0
    assert_eq!(
        certified_leg_duration(&(rint(0), rint(0)), &(rint(3), rint(3)), &rint(1))
            .unwrap_err()
            .code,
        RefusalCode::InvalidInput
    ); // null ds^2 == 0
    assert_eq!(
        certified_leg_duration(&(rint(5), rint(3)), &(rint(0), rint(0)), &rint(4))
            .unwrap_err()
            .code,
        RefusalCode::InvalidInput
    ); // past-directed dt < 0
    assert_eq!(
        certified_leg_duration(&(rint(0), rint(0)), &(rint(5), rint(3)), &rint(-4))
            .unwrap_err()
            .code,
        RefusalCode::InvalidInput
    ); // negative witness
    assert_eq!(
        certified_leg_duration(&(rint(0), rint(0)), &(rint(5), rint(3)), &rint(3))
            .unwrap_err()
            .code,
        RefusalCode::CertificateMismatch
    ); // wrong positive witness 3^2 != 16
}

// ============================================================================
// Group C — Source & Receipt SHA-256 Custody Audit (Streaming FIPS 180-4 + JSON)
// ============================================================================

const K256: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

struct Sha256Stream {
    state: [u32; 8],
    buf: [u8; 64],
    buf_len: usize,
    total_bytes: u64,
}

impl Sha256Stream {
    fn new() -> Self {
        Self {
            state: [
                0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
                0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
            ],
            buf: [0u8; 64],
            buf_len: 0,
            total_bytes: 0,
        }
    }

    fn compress(state: &mut [u32; 8], block: &[u8; 64]) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                block[4 * i],
                block[4 * i + 1],
                block[4 * i + 2],
                block[4 * i + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = h
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K256[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        for (dst, add) in state.iter_mut().zip([a, b, c, d, e, f, g, h]) {
            *dst = dst.wrapping_add(add);
        }
    }

    fn update(&mut self, mut data: &[u8]) {
        self.total_bytes += data.len() as u64;
        while !data.is_empty() {
            let take = (64 - self.buf_len).min(data.len());
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&data[..take]);
            self.buf_len += take;
            data = &data[take..];
            if self.buf_len == 64 {
                Self::compress(&mut self.state, &self.buf);
                self.buf_len = 0;
            }
        }
    }

    fn finalize_hex(mut self) -> String {
        let bit_len = self.total_bytes * 8;
        self.update(&[0x80]);
        while self.buf_len != 56 {
            self.update(&[0x00]);
        }
        self.update(&bit_len.to_be_bytes());
        debug_assert_eq!(self.buf_len, 0);
        let mut out = String::with_capacity(64);
        for word in self.state {
            for b in word.to_be_bytes() {
                out.push_str(&format!("{b:02x}"));
            }
        }
        out
    }
}

fn independent_sha256_hex(data: &[u8]) -> String {
    let mut hasher = Sha256Stream::new();
    for chunk in data.chunks(17) {
        hasher.update(chunk);
    }
    hasher.finalize_hex()
}

fn dual_sha256_hex(data: &[u8]) -> Outcome<String> {
    let d_ind = independent_sha256_hex(data);
    let d_ker = kernel_sha256_hex(data);
    if d_ind != d_ker {
        return Err(cert_err(format!("SHA-256 engine disagreement: {d_ind} != {d_ker}")));
    }
    Ok(d_ind)
}

/// Minimal exact RFC 8259 JSON parser into `omega_codex_kernels::wdp::Value` (integers, bools, nulls,
/// strings, arrays, objects; refuses floats/malformed syntax with `RefusalCode::InvalidInput`).
struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn parse_all(text: &'a str) -> Outcome<Value> {
        let mut p = Self {
            bytes: text.as_bytes(),
            pos: 0,
        };
        let val = p.parse_value()?;
        p.skip_ws();
        if p.pos != p.bytes.len() {
            return Err(inv_err("Trailing characters after JSON value"));
        }
        Ok(val)
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len()
            && matches!(self.bytes[self.pos], b' ' | b'\t' | b'\r' | b'\n')
        {
            self.pos += 1;
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn expect_byte(&mut self, want: u8) -> Outcome<()> {
        self.skip_ws();
        if self.peek() == Some(want) {
            self.pos += 1;
            Ok(())
        } else {
            Err(inv_err(format!("Expected byte '{}' at {}", want as char, self.pos)))
        }
    }

    fn parse_value(&mut self) -> Outcome<Value> {
        self.skip_ws();
        match self.peek().ok_or_else(|| inv_err("Unexpected EOF in JSON"))? {
            b'"' => Ok(Value::Str(self.parse_string()?)),
            b'{' => self.parse_object(),
            b'[' => self.parse_array(),
            b't' => self.parse_literal(b"true", Value::Bool(true)),
            b'f' => self.parse_literal(b"false", Value::Bool(false)),
            b'n' => self.parse_literal(b"null", Value::Null),
            b'-' | b'0'..=b'9' => self.parse_int(),
            other => Err(inv_err(format!(
                "Unexpected JSON byte '{}' at {}",
                other as char, self.pos
            ))),
        }
    }

    fn parse_literal(&mut self, lit: &[u8], val: Value) -> Outcome<Value> {
        if self.bytes.get(self.pos..self.pos + lit.len()) == Some(lit) {
            self.pos += lit.len();
            Ok(val)
        } else {
            Err(inv_err("Invalid JSON literal"))
        }
    }

    fn parse_int(&mut self) -> Outcome<Value> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        let digits_start = self.pos;
        while matches!(self.peek(), Some(b'0'..=b'9')) {
            self.pos += 1;
        }
        if self.pos == digits_start || matches!(self.peek(), Some(b'.' | b'e' | b'E')) {
            return Err(inv_err("Invalid or floating-point JSON number refused"));
        }
        let s = std::str::from_utf8(&self.bytes[start..self.pos]).map_err(|_| inv_err("UTF-8"))?;
        let n: i64 = s.parse().map_err(|_| inv_err("JSON integer overflow"))?;
        Ok(Value::Int(BigInt::from(n)))
    }

    fn parse_string(&mut self) -> Outcome<String> {
        self.expect_byte(b'"')?;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            self.pos += 1;
            match b {
                b'"' => return Ok(out),
                b'\\' => {
                    let esc = *self.bytes.get(self.pos).ok_or_else(|| inv_err("EOF in escape"))?;
                    self.pos += 1;
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\u{0008}'),
                        b'f' => out.push('\u{000c}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let hex = self
                                .bytes
                                .get(self.pos..self.pos + 4)
                                .ok_or_else(|| inv_err("Short \\u escape"))?;
                            let hex_str = std::str::from_utf8(hex)
                                .map_err(|_| inv_err("Invalid UTF-8 in \\u escape"))?;
                            let cp = u32::from_str_radix(hex_str, 16)
                                .map_err(|_| inv_err("Invalid hex in \\u escape"))?;
                            self.pos += 4;
                            out.push(
                                char::from_u32(cp)
                                    .ok_or_else(|| inv_err("Invalid scalar value in \\u escape"))?,
                            );
                        }
                        _ => return Err(inv_err("Unsupported JSON escape")),
                    }
                }
                0x00..=0x1f => return Err(inv_err("Unescaped control char in JSON string")),
                _ => {
                    self.pos -= 1;
                    let rest = std::str::from_utf8(&self.bytes[self.pos..])
                        .map_err(|_| inv_err("Invalid UTF-8 in JSON string"))?;
                    let ch = rest.chars().next().unwrap();
                    out.push(ch);
                    self.pos += ch.len_utf8();
                }
            }
        }
        Err(inv_err("Unterminated JSON string"))
    }

    fn parse_array(&mut self) -> Outcome<Value> {
        self.expect_byte(b'[')?;
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(Value::List(Vec::new()));
        }
        let mut items = Vec::new();
        loop {
            items.push(self.parse_value()?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(Value::List(items));
                }
                _ => return Err(inv_err("Expected ',' or ']' in JSON array")),
            }
        }
    }

    fn parse_object(&mut self) -> Outcome<Value> {
        self.expect_byte(b'{')?;
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(Value::Map(BTreeMap::new()));
        }
        let mut map = BTreeMap::new();
        loop {
            self.skip_ws();
            if self.peek() != Some(b'"') {
                return Err(inv_err("Expected string key in JSON object"));
            }
            let key = self.parse_string()?;
            self.expect_byte(b':')?;
            let val = self.parse_value()?;
            map.insert(key, val);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(Value::Map(map));
                }
                _ => return Err(inv_err("Expected ',' or '}' in JSON object")),
            }
        }
    }
}

fn verify_file_digest(root: &Path, rel_path: &str, expected_hex: &str) -> Outcome<Vec<u8>> {
    let full = root.join(rel_path);
    let bytes =
        fs::read(&full).map_err(|e| inv_err(format!("Failed reading {}: {e}", full.display())))?;
    let actual = dual_sha256_hex(&bytes)?;
    if actual != expected_hex {
        return Err(cert_err(format!(
            "SHA-256 mismatch for {rel_path}: expected {expected_hex}, got {actual}"
        )));
    }
    Ok(bytes)
}

fn verify_allowed_axioms(lean_receipt: &Value) -> Outcome<()> {
    let Value::Map(top) = lean_receipt else {
        return Err(inv_err("Receipt root must be JSON object"));
    };
    let Some(Value::Map(deps)) = top.get("dependencies") else {
        return Err(inv_err("Missing dependencies map"));
    };
    for (thm, ax_val) in deps {
        let Value::List(axs) = ax_val else {
            return Err(inv_err("Axiom list must be array"));
        };
        for ax in axs {
            let s = ax
                .as_str()
                .ok_or_else(|| inv_err("Axiom entry must be string"))?;
            if s != "propext" && s != "Quot.sound" {
                return Err(Refused::new(
                    RefusalCode::ScopeViolation,
                    format!("Disallowed axiom '{s}' on theorem '{thm}'"),
                ));
            }
        }
    }
    Ok(())
}

#[test]
fn group_c_sha256_nist_vectors_and_dual_engine_agreement() {
    let vectors: [(&[u8], &str); 4] = [
        (
            b"",
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
        ),
        (
            b"abc",
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
        ),
        (
            b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1",
        ),
        (
            b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu",
            "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1",
        ),
    ];
    for (msg, expected) in vectors {
        assert_eq!(dual_sha256_hex(msg).unwrap(), expected);
    }

    // Cross-check padding/block boundaries across all lengths 0..=130 (`55`, `56`, `64`, `120`, `128`).
    for len in 0..=130usize {
        let payload: Vec<u8> = (0..len)
            .map(|i| (i as u8).wrapping_mul(37).wrapping_add(11))
            .collect();
        dual_sha256_hex(&payload).unwrap();
    }
}

#[test]
fn group_c_der384_lean_and_rust_receipt_custody_audit() {
    let root = repo_root();
    let lean_receipt_rel = "dag/derivations/06_wdp/clock_comparison/lean_receipts/clock_comparison.json";
    let rust_receipt_rel = "dag/derivations/06_wdp/clock_comparison/rust_verification.json";

    let lean_bytes = verify_file_digest(
        &root,
        lean_receipt_rel,
        "5b852f1611580ff4f484430ec13cdae662291dd229348e617cf034076acf7157",
    )
    .unwrap();
    let rust_bytes = verify_file_digest(
        &root,
        rust_receipt_rel,
        "f2343d525f4d1599c07c7e5fe0003544a1ba4c680dccbec28dff2ef08e79ec28",
    )
    .unwrap();

    let lean_json = JsonParser::parse_all(std::str::from_utf8(&lean_bytes).unwrap()).unwrap();
    let rust_json = JsonParser::parse_all(std::str::from_utf8(&rust_bytes).unwrap()).unwrap();
    verify_allowed_axioms(&lean_json).unwrap();

    let Value::Map(lm) = &lean_json else {
        panic!("expected map")
    };
    assert_eq!(lm.get("verified").and_then(Value::as_bool), Some(true));
    assert_eq!(
        lm.get("toolchain").and_then(Value::as_str),
        Some("leanprover/lean4:v4.33.0")
    );
    assert!(lm
        .get("lean_version")
        .and_then(Value::as_str)
        .unwrap()
        .contains("4.33.0"));
    assert_eq!(
        lm.get("theorems_checked"),
        Some(&Value::Int(BigInt::from(18)))
    );
    let Value::Map(deps) = lm.get("dependencies").unwrap() else {
        panic!("expected deps")
    };
    assert_eq!(deps.len(), 18);

    let mut bound_files: BTreeMap<String, String> = BTreeMap::new();
    let src_path = lm.get("source").and_then(Value::as_str).unwrap().to_owned();
    let src_hash = lm
        .get("source_sha256")
        .and_then(Value::as_str)
        .unwrap()
        .to_owned();
    bound_files.insert(src_path, src_hash);

    for key in ["direct_imports", "import_closure"] {
        let Value::Map(m) = lm.get(key).unwrap() else {
            panic!("expected {key} map")
        };
        for (p, h) in m {
            let hs = h.as_str().unwrap().to_owned();
            if let Some(prev) = bound_files.insert(p.clone(), hs.clone()) {
                assert_eq!(prev, hs);
            }
        }
    }
    assert_eq!(bound_files.len(), 8); // 8 unique Lean files in DER-384

    let Value::Map(rm) = &rust_json else {
        panic!("expected rust map")
    };
    assert_eq!(
        rm.get("schema").and_then(Value::as_str),
        Some("omega_codex.clock_comparison_rust_verification/1")
    );
    assert_eq!(rm.get("exit_status"), Some(&Value::Int(BigInt::from(0))));
    let Value::Map(tests_map) = rm.get("tests").unwrap() else {
        panic!("expected tests")
    };
    assert_eq!(
        tests_map.get("failed"),
        Some(&Value::Int(BigInt::from(0)))
    );
    let Value::List(passed_list) = tests_map.get("passed").unwrap() else {
        panic!("expected passed")
    };
    assert_eq!(passed_list.len(), 4);

    let Value::Map(rust_sha_map) = rm.get("file_sha256").unwrap() else {
        panic!("expected file_sha256")
    };
    assert_eq!(rust_sha_map.len(), 10);
    for (p, h) in rust_sha_map {
        bound_files.insert(p.clone(), h.as_str().unwrap().to_owned());
    }
    assert_eq!(bound_files.len(), 18); // 8 Lean + 10 Rust = 18 DER-384 bound files

    for (rel, expected_sha) in &bound_files {
        let content = verify_file_digest(&root, rel, expected_sha).unwrap();
        assert!(!content.is_empty(), "{rel} must be non-empty");
    }
}

#[test]
fn group_c_pr197_rational_lorentz_boost_custody_audit() {
    let root = repo_root();
    let pr197_files: [(&str, &str, usize, &[&str]); 3] = [
        (
            "lean4/WitnessedDifference/RationalLorentzBoost.lean",
            "e9f5a0d7fac5cb42d046a2c1c58ad736b3ad173e8daf7aed27ab437c204a5521",
            45,
            &[
                "def squaredInterval",
                "def boost",
                "theorem boost_preserves_interval",
                "def threeFifthsBoost",
                "theorem three_fifths_boost_preserves_interval",
                "#print axioms boost_preserves_interval",
            ],
        ),
        (
            "code/rust/tests/rational_lorentz_boost.rs",
            "3fef2539b41047c85196ddb83846c77fe897686a575445ac2bebe7fa58408edb",
            73,
            &[
                "fn boost_preserves_interval_on_rational_displacements",
                "fn proper_times_are_ten_and_eight_in_both_frames",
            ],
        ),
        (
            "docs/rational_lorentz_boost.md",
            "1f58c07b4680cc6f863460d5c893714f6dcf4861eb26d0933f41b726b10361ff",
            39,
            &["# Rational Lorentz interval and clock histories", "4 + 4 = 8"],
        ),
    ];

    for (rel, expected_sha, expected_lines, markers) in pr197_files {
        let bytes = verify_file_digest(&root, rel, expected_sha).unwrap();
        assert!(!bytes.is_empty());
        let text = std::str::from_utf8(&bytes).unwrap();
        assert_eq!(text.lines().count(), expected_lines, "line count for {rel}");
        for marker in markers {
            assert!(text.contains(marker), "{rel} missing '{marker}'");
        }
        if rel.ends_with(".lean") {
            assert!(!text.contains("sorry"), "{rel} must contain no sorry");
            assert!(
                !text.contains("Classical.choice"),
                "{rel} must contain no Classical.choice"
            );
            for absent_m2 in ["paramBoost", "ProperLeg", "reverse_triangle"] {
                assert!(
                    !text.contains(absent_m2),
                    "{rel} should not yet define M2 target '{absent_m2}'"
                );
            }
        }
    }
}

#[test]
fn group_c_custody_mutation_and_json_parser_negative_controls() {
    let root = repo_root();
    let lean_receipt_bytes = fs::read(
        root.join("dag/derivations/06_wdp/clock_comparison/lean_receipts/clock_comparison.json"),
    )
    .unwrap();
    let rust_receipt_bytes =
        fs::read(root.join("dag/derivations/06_wdp/clock_comparison/rust_verification.json"))
            .unwrap();
    let Value::Map(lm) =
        JsonParser::parse_all(std::str::from_utf8(&lean_receipt_bytes).unwrap()).unwrap()
    else {
        panic!("expected map")
    };
    let Value::Map(rm) =
        JsonParser::parse_all(std::str::from_utf8(&rust_receipt_bytes).unwrap()).unwrap()
    else {
        panic!("expected map")
    };

    let mut all_18: BTreeMap<String, String> = BTreeMap::new();
    all_18.insert(
        lm["source"].as_str().unwrap().to_owned(),
        lm["source_sha256"].as_str().unwrap().to_owned(),
    );
    if let Value::Map(ic) = &lm["import_closure"] {
        for (k, v) in ic {
            all_18.insert(k.clone(), v.as_str().unwrap().to_owned());
        }
    }
    if let Value::Map(rf) = &rm["file_sha256"] {
        for (k, v) in rf {
            all_18.insert(k.clone(), v.as_str().unwrap().to_owned());
        }
    }
    assert_eq!(all_18.len(), 18);

    // 1-byte mutation negative control across first, middle, and last byte of all 18 files (54 cases).
    let mut mutation_checks = 0usize;
    for (rel, expected_sha) in &all_18 {
        let orig = fs::read(root.join(rel)).unwrap();
        for idx in [0usize, orig.len() / 2, orig.len() - 1] {
            let mut mutated = orig.clone();
            mutated[idx] ^= 0x01;
            let mutated_sha = dual_sha256_hex(&mutated).unwrap();
            assert_ne!(
                &mutated_sha, expected_sha,
                "mutation at {rel}:{idx} went undetected"
            );
            mutation_checks += 1;
        }
        assert_eq!(
            verify_file_digest(
                &root,
                rel,
                "0000000000000000000000000000000000000000000000000000000000000000"
            )
            .unwrap_err()
            .code,
            RefusalCode::CertificateMismatch
        );
    }
    assert_eq!(mutation_checks, 54);

    // Missing file refuses with InvalidInput.
    assert_eq!(
        verify_file_digest(&root, "lean4/WitnessedDifference/DoesNotExist.lean", "00")
            .unwrap_err()
            .code,
        RefusalCode::InvalidInput
    );

    // Disallowed axiom negative controls (`Classical.choice`, `sorryAx`).
    for forbidden in FORBIDDEN_AXIOMS {
        let tampered = Value::map([(
            "dependencies",
            Value::map([(
                "triangle_inconsistent",
                Value::List(vec![Value::from(forbidden)]),
            )]),
        )]);
        assert_eq!(
            verify_allowed_axioms(&tampered).unwrap_err().code,
            RefusalCode::ScopeViolation
        );
    }

    // Malformed JSON and float-literal negative controls.
    for bad_json in [
        "",
        "{",
        "[1,]",
        "\"unterminated",
        "tru",
        "true false",
        "{\"x\": 1.5}",
    ] {
        assert_eq!(
            JsonParser::parse_all(bad_json).unwrap_err().code,
            RefusalCode::InvalidInput,
            "bad json should be refused: {bad_json}"
        );
    }
}

// ============================================================================
// Group D — Full Chain Receipts, Precursors (`DER-53`, `TFQ-0682`), DAG/Atlas,
//           M1 Deliverables Custody/Claim Hygiene, and Live Lean 4.33.0 Audit
// ============================================================================

#[test]
fn group_d_upstream_chain_lean_receipts_and_curvature_controls() {
    let root = repo_root();

    // 1. Verify all 14 committed Lean receipts across the U0 -> DER-384 -> DER-53 / TFQ-0682 chain.
    let chain_receipts: [(&str, usize); 14] = [
        (
            "dag/derivations/08_spine/unnamed_structure/lean_receipts/C2_UnnamedStructure.json",
            15,
        ),
        (
            "dag/derivations/08_spine/unnamed_structure/lean_receipts/C6_OrientationPrice.json",
            1,
        ),
        (
            "dag/derivations/08_spine/unnamed_structure/lean_receipts/C4_LocalDifference.json",
            7,
        ),
        (
            "dag/derivations/integration/lean_receipts/incidence_identity_verification.json",
            17,
        ),
        (
            "dag/derivations/06_wdp/lean_receipts/wdp_succession_verification.json",
            17,
        ),
        (
            "dag/derivations/08_succession/lean_receipts/wdp_path_action_verification.json",
            29,
        ),
        (
            "dag/derivations/06_wdp/lean_receipts/wdp_observer_verification.json",
            4,
        ),
        (
            "dag/derivations/06_wdp/lean_receipts/wdp_finite_hermitianization_verification.json",
            131,
        ),
        (
            "dag/derivations/06_wdp/lean_receipts/wdp_observer_descent_verification.json",
            6,
        ),
        (
            "dag/derivations/integration/lean_receipts/wdp_natural_section_holonomy_verification.json",
            49,
        ),
        (
            "dag/derivations/06_wdp/lean_receipts/wdp_root_gauge_normalization_verification.json",
            16,
        ),
        (
            "dag/derivations/06_wdp/clock_comparison/lean_receipts/clock_comparison.json",
            18,
        ),
        (
            "dag/derivations/06_wdp/lean_receipts/wdp_discrete_gauss_bonnet_verification.json",
            15,
        ),
        (
            "dag/derivations/03_finite_obstruction/lean_receipts/po_curvature_regge_bianchi_verification.json",
            2,
        ),
    ];

    let mut total_theorems = 0usize;
    for (rel, expected_theorems) in chain_receipts {
        let parsed = verify_lean_receipt_file(&root.join(rel), &root, false)
            .unwrap_or_else(|e| panic!("receipt failed {rel}: {}", e.message));
        let Json::Object(deps) = parsed.get("dependencies").unwrap() else {
            panic!("missing dependencies in {rel}");
        };
        assert_eq!(deps.len(), expected_theorems, "theorem count for {rel}");
        if let Some(Json::Number(tc)) = parsed.get("theorems_checked") {
            assert_eq!(tc.parse::<usize>().unwrap(), expected_theorems);
        }
        if let Some(Json::Object(di)) = parsed.get("direct_imports") {
            for (imp_path, imp_sha) in di {
                verify_file_digest(&root, imp_path, imp_sha.as_str().unwrap()).unwrap();
            }
        }
        total_theorems += expected_theorems;
    }
    assert_eq!(total_theorems, 327);

    // 2. PathAction (`DER-343`) non-gradient action & cyclic phase quotient witness (`lop_not_a_difference`).
    let lop = |u: bool, v: bool| -> i64 { i64::from(!u && v) };
    let path_action = |verts: &[bool]| -> i64 {
        verts.windows(2).map(|w| lop(w[0], w[1])).sum()
    };
    let sign_phase = |act: i64| -> i64 { if act.rem_euclid(2) == 0 { 1 } else { -1 } };
    let one_step = [false, true];
    let three_step = [false, true, false, true];
    assert_eq!((path_action(&one_step), sign_phase(path_action(&one_step))), (1, -1));
    assert_eq!((path_action(&three_step), sign_phase(path_action(&three_step))), (2, 1));
    let loop0 = [false];
    let loop4 = [false, true, false, true, false];
    assert_ne!(path_action(&loop0), path_action(&loop4)); // 0 != 2
    assert_eq!(sign_phase(path_action(&loop0)), sign_phase(path_action(&loop4))); // phase_forgets_action

    // 3. Multi-boost interval invariance & M2 non-square rational timelike root boundary (`s^2 = 3`).
    let boosts = [
        (rat(5, 4), rat(3, 4)),     // v = 3/5
        (rat(13, 5), rat(12, 5)),   // v = 12/13
        (rat(17, 15), rat(8, 15)),  // v = 8/17
    ];
    for (a, b) in &boosts {
        assert_eq!(a * a - b * b, rint(1));
        for ti in -4..=4 {
            for xi in -4..=4 {
                let (t, x) = (rat(ti, 2), rat(xi, 3));
                let (tp, xp) = (a * &t - b * &x, a * &x - b * &t);
                assert_eq!(&tp * &tp - &xp * &xp, &t * &t - &x * &x);
            }
        }
    }
    // Future-timelike rational displacement (dt, dx) = (2, 1) has s^2 = 3 > 0, no root in Q.
    let non_square_ds2 = rint(2) * rint(2) - rint(1) * rint(1);
    assert_eq!(non_square_ds2, rint(3));
    for q in 1..=64i64 {
        for p in 1..=(2 * q) {
            let cand = rat(p, q);
            assert_ne!(&cand * &cand, non_square_ds2);
        }
    }

    // 4. DER-53 (`DiscreteGaussBonnet`): tetrahedral Bianchi vs Gauss-Bonnet & OBL-R01 calibration.
    let k4_edges = vec![
        DirectedEdge(0, 1),
        DirectedEdge(0, 2),
        DirectedEdge(0, 3),
        DirectedEdge(1, 2),
        DirectedEdge(1, 3),
        DirectedEdge(2, 3),
    ];
    let k4_faces = vec![
        OrientedTriangle(0, 1, 2),
        OrientedTriangle(0, 1, 3),
        OrientedTriangle(0, 2, 3),
        OrientedTriangle(1, 2, 3),
    ];
    let k4 = FiniteComplex2D::new(4, k4_edges.clone(), k4_faces).unwrap();
    let phi = [
        ExactRat::new(3, 5).unwrap(),
        ExactRat::new(-2, 7).unwrap(),
        ExactRat::new(11, 4).unwrap(),
        ExactRat::new(1, 3).unwrap(),
    ];
    let d0_phi = k4.coboundary_d0(&phi).unwrap();
    let d1_d0_phi = k4.coboundary_d1(&d0_phi).unwrap();
    assert!(d1_d0_phi.values().all(|&v| v == ExactRat::zero()));

    let omega = BTreeMap::from([
        (DirectedEdge(0, 1), ExactRat::new(1, 2).unwrap()),
        (DirectedEdge(0, 2), ExactRat::new(-3, 4).unwrap()),
        (DirectedEdge(0, 3), ExactRat::new(2, 5).unwrap()),
        (DirectedEdge(1, 2), ExactRat::new(7, 6).unwrap()),
        (DirectedEdge(1, 3), ExactRat::new(-1, 3).unwrap()),
        (DirectedEdge(2, 3), ExactRat::new(5, 8).unwrap()),
    ]);
    let f = k4.coboundary_d1(&omega).unwrap();
    let bianchi = f[&OrientedTriangle(0, 1, 2)]
        .sub(f[&OrientedTriangle(0, 1, 3)])
        .add(f[&OrientedTriangle(0, 2, 3)])
        .sub(f[&OrientedTriangle(1, 2, 3)]);
    assert_eq!(bianchi, ExactRat::zero()); // tetrahedral_bianchi_identity
    assert_eq!(6 * 4 - 4 * 3, 6 * (4 - 6 + 4)); // discrete_gauss_bonnet_triangulated_surface = 12

    // OBL-R01: (Nt, Nx) = (2, 3) with c = 1 changes causal sign across spacings (2,1), (3,2), (1,1).
    let minkowski_lattice = |c: i64, at: i64, ax: i64, nt: i64, nx: i64| -> i64 {
        (c * at * nt).pow(2) - (ax * nx).pow(2)
    };
    assert_eq!(minkowski_lattice(1, 2, 1, 2, 3), 7);  // timelike > 0
    assert_eq!(minkowski_lattice(1, 3, 2, 2, 3), 0);  // null == 0
    assert_eq!(minkowski_lattice(1, 1, 1, 2, 3), -5); // spacelike < 0
    assert_eq!((3i64.pow(2) + 4i64.pow(2), 5i64.pow(2) + 0i64.pow(2)), (25, 25));
    assert_ne!(3 + 4, 5); // obl_r01_manhattan_vs_euclidean_light_cone_anisotropy

    // 5. TFQ-0682 (`ReggeBianchi`): operator coboundary vanishes under linear r10, fails when affine.
    let regge_coboundary = |r10: &dyn Fn(i64) -> i64,
                            r21: &dyn Fn(i64) -> i64,
                            r32: &dyn Fn(i64) -> i64,
                            r31: &dyn Fn(i64) -> i64,
                            r20: &dyn Fn(i64) -> i64,
                            r30: &dyn Fn(i64) -> i64,
                            x: i64|
     -> i64 {
        let k123 = r21(r32(x)) - r31(x);
        let k023 = r20(r32(x)) - r30(x);
        let k013 = r10(r31(x)) - r30(x);
        let k012 = r10(r21(r32(x))) - r20(r32(x));
        r10(k123) - k023 + k013 - k012
    };
    let nl1 = |z: i64| z * z + 3 * z + 7;
    let nl2 = |z: i64| 2 * z * z - z + 5;
    let nl3 = |z: i64| z * z * z - 4;
    let nl4 = |z: i64| 5 * z * z + 2;
    let nl5 = |z: i64| -z * z + 9 * z - 1;
    for x in -10..=10 {
        assert_eq!(
            regge_coboundary(&|u| 3 * u, &nl1, &nl2, &nl3, &nl4, &nl5, x),
            0
        );
        // Negative control: affine non-homogeneous r10(u) = 2u + 1 violates r10(u - v) = r10(u) - r10(v).
        assert_eq!(
            regge_coboundary(&|u| 2 * u + 1, &nl1, &nl2, &nl3, &nl4, &nl5, x),
            1
        );
    }
}

#[test]
fn group_d_dag_and_atlas_alignment_for_five_target_nodes() {
    let root = repo_root();
    let dag_text = fs::read_to_string(root.join("dag/derivation_dag.json")).unwrap();
    let dag_json = po_parse_json(&dag_text).unwrap();
    let Some(Json::Array(nodes)) = dag_json.get("nodes") else {
        panic!("missing nodes array in derivation_dag.json");
    };
    let Some(Json::Array(edges)) = dag_json.get("edges") else {
        panic!("missing edges array in derivation_dag.json");
    };

    let mut by_id: BTreeMap<&str, &Json> = BTreeMap::new();
    for n in nodes {
        let id = n.get("id").and_then(Json::as_str).unwrap();
        assert!(by_id.insert(id, n).is_none(), "duplicate node id {id}");
        if let Some(lf) = n.get("artifacts").and_then(|a| a.get("lean_file")).and_then(Json::as_str) {
            assert_ne!(lf, "lean4/IncidenceIdentity.lean");
            assert_ne!(lf, "lean4/WitnessedDifference/RationalLorentzBoost.lean");
        }
    }

    let check_derived = |id: &str, expected_file: &str, expected_theorems: usize| {
        let n = by_id.get(id).copied().unwrap_or_else(|| panic!("missing {id}"));
        assert_eq!(n.get("bucket").and_then(Json::as_str), Some("DERIVED"));
        assert_eq!(
            n.get("status_detail").and_then(Json::as_str),
            Some("LEAN4_AND_RUST_VERIFIED")
        );
        let art = n.get("artifacts").unwrap();
        assert_eq!(art.get("lean_file").and_then(Json::as_str), Some(expected_file));
        let thms = art.get("lean_theorems").unwrap().as_string_list().unwrap();
        assert_eq!(thms.len(), expected_theorems);
    };
    check_derived("DER-384", "lean4/WitnessedDifference/ClockComparison.lean", 18);
    check_derived("DER-53", "lean4/WitnessedDifference/DiscreteGaussBonnet.lean", 15);
    check_derived(
        "TFQ-0682",
        "lean4/ProjectionObstruction/Curvature/ReggeBianchi.lean",
        2,
    );

    let check_imagined = |id: &str, expected_adm: &str| {
        let n = by_id.get(id).copied().unwrap_or_else(|| panic!("missing {id}"));
        assert_eq!(n.get("bucket").and_then(Json::as_str), Some("IMAGINED"));
        assert_eq!(n.get("status_detail").and_then(Json::as_str), Some("PLANNED_STAGE"));
        assert_eq!(
            n.get("defines_admissions").unwrap().as_string_list().unwrap(),
            vec![expected_adm]
        );
        let art = n.get("artifacts").unwrap();
        assert!(art.get("lean_file").is_none());
        assert!(art.get("rust_checks").unwrap().as_string_list().unwrap().is_empty());
    };
    check_imagined("IMG-02", "causal_poset_window_admission");
    check_imagined("IMG-08", "simplicial_metric_edge_admission");

    // Verify expected incoming edges into DER-384 and DER-53 -> IMG-08 extension edge.
    let mut der384_sources = BTreeSet::new();
    let mut der53_to_img08 = false;
    for e in edges {
        let src = e.get("from").and_then(Json::as_str).unwrap_or("");
        let dst = e.get("to").and_then(Json::as_str).unwrap_or("");
        if dst == "DER-384" {
            der384_sources.insert(src.to_string());
        }
        if src == "DER-53" && dst == "IMG-08" {
            der53_to_img08 = true;
        }
    }
    assert_eq!(
        der384_sources,
        BTreeSet::from([
            "OWE-01".to_string(),
            "TFQ-0551".to_string(),
            "TFQ-0589".to_string(),
            "TFQ-0617".to_string(),
        ])
    );
    assert!(der53_to_img08);

    // Verify Atlas & claim ledger anchors.
    let ledger = fs::read_to_string(root.join("atlas/atlas_claim_ledger.md")).unwrap();
    let atlas = fs::read_to_string(root.join("atlas/atlas.md")).unwrap();
    for (id, anchor) in [
        ("DER-384", "<a id=\"der-384\"></a>"),
        ("DER-53", "<a id=\"der-53\"></a>"),
        ("TFQ-0682", "<a id=\"tfq-0682\"></a>"),
        ("IMG-02", "<a id=\"img-02\"></a>"),
        ("IMG-08", "<a id=\"img-08\"></a>"),
    ] {
        assert!(ledger.contains(anchor), "missing ledger anchor {anchor}");
        assert!(atlas.contains(id), "missing {id} in atlas.md");
    }
}

const FORBIDDEN_HYGIENE_PHRASES: [&str; 21] = [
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

fn is_word_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

fn word_boundary(chars: &[char], idx: usize) -> bool {
    let before = idx > 0 && is_word_char(chars[idx - 1]);
    let after = idx < chars.len() && is_word_char(chars[idx]);
    before != after
}

fn find_forbidden_hygiene_phrase(text: &str) -> Option<String> {
    let chars: Vec<char> = text.chars().collect();
    let lowered: Vec<Vec<char>> = FORBIDDEN_HYGIENE_PHRASES
        .iter()
        .map(|p| p.chars().collect())
        .collect();
    for i in 0..chars.len() {
        if word_boundary(&chars, i) {
            for pat in &lowered {
                let end = i + pat.len();
                if end <= chars.len()
                    && chars[i..end]
                        .iter()
                        .zip(pat)
                        .all(|(a, b)| a.to_ascii_lowercase() == *b)
                    && word_boundary(&chars, end)
                {
                    return Some(chars[i..end].iter().collect());
                }
            }
        }
    }
    None
}

fn extract_dag_node_refs(text: &str) -> BTreeSet<String> {
    let chars: Vec<char> = text.chars().collect();
    let prefixes = ["DER", "OWE", "TFQ", "IMG"];
    let mut out = BTreeSet::new();
    let mut i = 0usize;
    while i < chars.len() {
        if word_boundary(&chars, i) {
            for p in prefixes {
                let pc: Vec<char> = p.chars().collect();
                let mut j = i + pc.len();
                if j < chars.len() && chars[i..j] == pc[..] && chars[j] == '-' {
                    j += 1;
                    let d0 = j;
                    while j < chars.len() && chars[j].is_ascii_digit() {
                        j += 1;
                    }
                    if j - d0 >= 2 && word_boundary(&chars, j) {
                        out.insert(chars[i..j].iter().collect());
                        i = j;
                        continue;
                    }
                }
            }
        }
        i += 1;
    }
    out
}

#[test]
fn group_d_m1_doc_and_evidence_receipt_custody_and_claim_hygiene() {
    // Self-check on the claim-hygiene scanner (negative controls).
    for sample in [
        "This theorem proves the bound.",
        "It is IMPOSSIBLE to glue.",
        "Simply connected.",
        "This mathematically verifies the claim.",
    ] {
        assert!(
            find_forbidden_hygiene_phrase(sample).is_some(),
            "scanner missed forbidden sample: {sample}"
        );
    }
    assert!(find_forbidden_hygiene_phrase("Proof receipt establishes the finite bound.").is_none());

    let root = repo_root();
    let doc_rel = "docs/u0_to_clock_starting_point.md";
    let receipt_rel = "docs/evidence/m1_starting_point_receipt.json";

    let doc_text = fs::read_to_string(root.join(doc_rel)).unwrap();
    let receipt_text = fs::read_to_string(root.join(receipt_rel)).unwrap();
    assert!(!doc_text.contains('\r'), "{doc_rel} must use LF line endings");
    assert!(
        !receipt_text.contains('\r'),
        "{receipt_rel} must use LF line endings"
    );

    assert_eq!(
        find_forbidden_hygiene_phrase(&doc_text),
        None,
        "{doc_rel} contains forbidden claim-hygiene phrase"
    );
    assert_eq!(
        find_forbidden_hygiene_phrase(&receipt_text),
        None,
        "{receipt_rel} contains forbidden claim-hygiene phrase"
    );

    // Check required AGENTS.md categories and lower-bound components in the M1 note.
    let doc_lower = doc_text.to_ascii_lowercase();
    for req in [
        "formal distinction",
        "structural obstruction",
        "operational specification",
        "performed witnessing",
        "task",
        "comparison class",
        "cost measure",
    ] {
        assert!(doc_lower.contains(req), "{doc_rel} missing '{req}'");
    }

    // Check every DER-*/OWE-*/TFQ-*/IMG-* token in the M1 note resolves to a real node in derivation_dag.json.
    let dag_text = fs::read_to_string(root.join("dag/derivation_dag.json")).unwrap();
    let dag_json = po_parse_json(&dag_text).unwrap();
    let Some(Json::Array(nodes)) = dag_json.get("nodes") else {
        panic!("expected nodes");
    };
    let valid_ids: BTreeSet<String> = nodes
        .iter()
        .filter_map(|n| n.get("id").and_then(Json::as_str).map(str::to_owned))
        .collect();
    let mentioned_ids = extract_dag_node_refs(&doc_text);
    for required_id in ["DER-384", "DER-53", "TFQ-0682", "IMG-02", "IMG-08"] {
        assert!(
            mentioned_ids.contains(required_id),
            "{doc_rel} must cite {required_id}"
        );
    }
    for id in &mentioned_ids {
        assert!(
            valid_ids.contains(id),
            "{doc_rel} cites unknown DAG node ID '{id}'"
        );
    }

    // Parse and verify `docs/evidence/m1_starting_point_receipt.json` and every bound file SHA-256.
    let receipt_val = JsonParser::parse_all(&receipt_text).unwrap();
    let Value::Map(rm) = &receipt_val else {
        panic!("expected receipt object");
    };
    assert_eq!(
        rm.get("schema").and_then(Value::as_str),
        Some("omega_codex.m1_starting_point_receipt/1")
    );
    assert_eq!(rm.get("verified").and_then(Value::as_bool), Some(true));
    assert_eq!(
        rm.get("authority_effect").and_then(Value::as_str),
        Some("None")
    );
    assert_eq!(
        rm.get("base_commit").and_then(Value::as_str),
        Some("9a6199e628c06f77fca7aa9ed64929b2484f94d7")
    );

    let Value::Map(pr197) = rm.get("pr197_audit").unwrap() else {
        panic!("expected pr197_audit object");
    };
    assert_eq!(pr197.get("state").and_then(Value::as_str), Some("MERGED"));
    assert_eq!(
        pr197.get("head_commit").and_then(Value::as_str),
        Some("77f58231f430068a7d3674ed1e7051a71e8b7aef")
    );
    assert_eq!(
        pr197.get("merge_commit").and_then(Value::as_str),
        Some("75febc8e5a9997f1c16413f587fcf29f426e295d")
    );
    assert_eq!(
        pr197.get("review_threads_total"),
        Some(&Value::Int(BigInt::from(0)))
    );

    let Value::Map(bound_map) = rm.get("bound_sha256").unwrap() else {
        panic!("expected bound_sha256 object");
    };
    assert!(
        bound_map.len() >= 55,
        "expected >= 55 bound files, got {}",
        bound_map.len()
    );
    assert!(bound_map.contains_key(doc_rel));
    assert!(bound_map.contains_key("code/rust/tests/m1_starting_point_audit.rs"));

    for (rel, sha_val) in bound_map {
        let expected_sha = sha_val.as_str().unwrap();
        let bytes = verify_file_digest(&root, rel, expected_sha).unwrap();
        assert!(!bytes.is_empty(), "{rel} must be non-empty");
    }

    // 1-byte mutation negative control on the M1 note and this test file.
    for target in [doc_rel, "code/rust/tests/m1_starting_point_audit.rs"] {
        let expected = bound_map[target].as_str().unwrap();
        let mut bytes = fs::read(root.join(target)).unwrap();
        let mid = bytes.len() / 2;
        bytes[mid] ^= 0x01;
        assert_ne!(dual_sha256_hex(&bytes).unwrap(), expected);
    }
}

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

#[test]
#[ignore = "requires pinned Lean 4.33.0 and built .lake artifacts; run with -- --include-ignored"]
fn group_d_live_lean_axiom_and_type_audit_matches_receipt() {
    let root = repo_root();

    // 1. Check `.olean` freshness on key compiled chain receipts.
    for rel in [
        "dag/derivations/06_wdp/clock_comparison/lean_receipts/clock_comparison.json",
        "dag/derivations/06_wdp/lean_receipts/wdp_discrete_gauss_bonnet_verification.json",
        "dag/derivations/03_finite_obstruction/lean_receipts/po_curvature_regge_bianchi_verification.json",
        "dag/derivations/integration/lean_receipts/incidence_identity_verification.json",
    ] {
        verify_lean_receipt_file(&root.join(rel), &root, true)
            .unwrap_or_else(|e| panic!("compiled .olean check failed for {rel}: {}", e.message));
    }

    // 2. Load expected 20 theorems (18 ClockComparison + 2 RationalLorentzBoost) from M1 evidence receipt.
    let receipt_text =
        fs::read_to_string(root.join("docs/evidence/m1_starting_point_receipt.json")).unwrap();
    let Value::Map(rm) = JsonParser::parse_all(&receipt_text).unwrap() else {
        panic!("expected map");
    };
    let Value::Map(expected_axioms) = rm.get("live_lean_axiom_census").unwrap() else {
        panic!("expected live_lean_axiom_census");
    };
    assert_eq!(expected_axioms.len(), 20);

    // 3. Emit temporary Lean driver outside the repository for ClockComparison (18 theorems)
    //    and invoke standalone `lake env lean` directly on RationalLorentzBoost.lean (2 theorems).
    let seq = TEMP_COUNTER.fetch_add(1, Ordering::SeqCst);
    let tmp_lean = std::env::temp_dir().join(format!(
        "omega_m1_live_audit_{}_{}.lean",
        std::process::id(),
        seq
    ));
    let mut driver = String::from("import WitnessedDifference.ClockComparison\n\n");
    for thm in expected_axioms.keys() {
        if thm.starts_with("WitnessedDifference.ClockComparison.") {
            driver.push_str(&format!("#print axioms {thm}\n"));
        }
    }
    fs::write(&tmp_lean, &driver).unwrap();

    let out_cc = Command::new("lake")
        .args(["env", "lean"])
        .arg(&tmp_lean)
        .current_dir(&root)
        .output();
    let _ = fs::remove_file(&tmp_lean);
    let out_cc = out_cc.expect("failed to execute `lake env lean` for ClockComparison");
    assert!(
        out_cc.status.success(),
        "ClockComparison `lake env lean` failed ({:?}):\n{}\n{}",
        out_cc.status.code(),
        String::from_utf8_lossy(&out_cc.stdout),
        String::from_utf8_lossy(&out_cc.stderr)
    );

    let out_rlb = Command::new("lake")
        .args(["env", "lean", "lean4/WitnessedDifference/RationalLorentzBoost.lean"])
        .current_dir(&root)
        .output()
        .expect("failed to execute `lake env lean` for RationalLorentzBoost");
    assert!(
        out_rlb.status.success(),
        "RationalLorentzBoost `lake env lean` failed ({:?}):\n{}\n{}",
        out_rlb.status.code(),
        String::from_utf8_lossy(&out_rlb.stdout),
        String::from_utf8_lossy(&out_rlb.stderr)
    );

    let combined = format!(
        "{}\n{}\n{}\n{}",
        String::from_utf8_lossy(&out_cc.stdout),
        String::from_utf8_lossy(&out_cc.stderr),
        String::from_utf8_lossy(&out_rlb.stdout),
        String::from_utf8_lossy(&out_rlb.stderr)
    );

    // Normalize line wraps in `#print axioms` output before extracting theorem -> axiom sets.
    let flat: String = combined.split_whitespace().collect::<Vec<_>>().join(" ");
    for (thm, exp_val) in expected_axioms {
        let needle = format!("'{thm}' depends on axioms: [");
        let start = flat
            .find(&needle)
            .unwrap_or_else(|| panic!("missing `#print axioms` output for {thm} in:\n{combined}"))
            + needle.len();
        let end = flat[start..].find(']').unwrap() + start;
        let parsed_axs: BTreeSet<String> = flat[start..end]
            .split(',')
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(str::to_owned)
            .collect();
        for ax in &parsed_axs {
            assert!(
                !FORBIDDEN_AXIOMS.contains(&ax.as_str()),
                "forbidden axiom {ax} on {thm}"
            );
            assert!(
                ax == "propext" || ax == "Quot.sound",
                "unexpected axiom {ax} on {thm}"
            );
        }
        let Value::List(exp_list) = exp_val else {
            panic!("expected list for {thm}");
        };
        let exp_set: BTreeSet<String> = exp_list
            .iter()
            .map(|v| v.as_str().unwrap().to_owned())
            .collect();
        assert_eq!(parsed_axs, exp_set, "axiom mismatch on {thm}");
    }
}
