//! VERIFIED_FINITE exhaustive checks of the institution kernel against the paper
//! statements L1, L2 and L3 and against the Lean definitions it mirrors.
//!
//! Space. Carrier `[0, 1, 2, 3]`. Every member and every question is a boolean table
//! (16 tables). An institution is an ordered list of 0 to 3 members, so there are
//! 1 + 16 + 256 + 4096 = 4369 institutions, and 16 questions. Each count asserted below
//! is the exact number of cases enumerated by that test; nothing is sampled.
//!
//! Method. The library (`Institution::knows`, `pq`, `redundancy`, `robustness`, and
//! the force operators) is the system under test. The oracle in this file is a
//! different computation: a 6-bit mask per table records which of the six carrier pairs
//! the table separates. A question is known iff its mask is covered by the union of the
//! member masks. Test `lean_definitions_agree_with_library` ties library, literal Lean
//! definition (`pQ` by first-match scan, `Knows` as `FactorsOn`) and mask oracle
//! together on the whole space before the mask oracle is used for the replacement
//! searches in L1.
//!
//! Replacement space for L1. A replaced member can be any table. Whether a question is
//! known depends on a replaced member only through its mask, and tables with values in
//! `{0,1,2,3}` realise all 15 partitions of four points. Searches below range over the
//! distinct masks of all 256 such tables. For `k <= 1` the same statement is also run
//! through the library on all 256 replacement tables.
//!
//! AuthorityEffect: None.
use omega_wdp::institution::{
    Ballot, BallotMap, Carrier, Institution, InstitutionExtension, Presentation, Refusal,
    Robustness,
};
use std::collections::BTreeSet;

const POINTS: [u64; 4] = [0, 1, 2, 3];
const PAIRS: [(usize, usize); 6] = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];

type Table = [u64; 4];

fn bool_table(code: u8) -> Table {
    [
        u64::from(code & 1),
        u64::from((code >> 1) & 1),
        u64::from((code >> 2) & 1),
        u64::from((code >> 3) & 1),
    ]
}

fn mask(t: &Table) -> u8 {
    let mut m = 0u8;
    for (b, &(i, j)) in PAIRS.iter().enumerate() {
        if t[i] != t[j] {
            m |= 1 << b;
        }
    }
    m
}

/// Every ordered list of 0..=3 boolean-table codes.
fn institutions(max_members: usize) -> Vec<Vec<u8>> {
    let mut all = vec![vec![]];
    let mut layer: Vec<Vec<u8>> = vec![vec![]];
    for _ in 0..max_members {
        let mut next = Vec::new();
        for base in &layer {
            for code in 0..16u8 {
                let mut l = base.clone();
                l.push(code);
                next.push(l);
            }
        }
        all.extend(next.iter().cloned());
        layer = next;
    }
    all
}

fn build(codes: &[u8]) -> Institution {
    Institution::new(
        Carrier::new(POINTS.to_vec()).unwrap(),
        codes
            .iter()
            .map(|&c| Presentation::new(bool_table(c).to_vec()))
            .collect(),
    )
    .unwrap()
}

fn question(code: u8) -> Presentation {
    Presentation::new(bool_table(code).to_vec())
}

/// All distinct masks realised by tables with values in {0,1,2,3}: the 15 partitions.
fn partition_masks() -> Vec<u8> {
    let mut set = BTreeSet::new();
    for a in 0..256u32 {
        let t = [
            u64::from(a & 3),
            u64::from((a >> 2) & 3),
            u64::from((a >> 4) & 3),
            u64::from((a >> 6) & 3),
        ];
        set.insert(mask(&t));
    }
    set.into_iter().collect()
}

fn all_value_tables() -> Vec<Table> {
    (0..256u32)
        .map(|a| {
            [
                u64::from(a & 3),
                u64::from((a >> 2) & 3),
                u64::from((a >> 4) & 3),
                u64::from((a >> 6) & 3),
            ]
        })
        .collect()
}

fn subsets_up_to(n: usize, k: usize) -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    for bits in 0u32..(1 << n) {
        if (bits.count_ones() as usize) <= k {
            out.push((0..n).filter(|i| bits & (1 << i) != 0).collect());
        }
    }
    out
}

#[test]
fn space_sizes() {
    assert_eq!(institutions(3).len(), 4369);
    assert_eq!(partition_masks().len(), 15);
}

#[test]
fn lean_definitions_agree_with_library() {
    let mut knows_cases = 0usize;
    let mut pair_cases = 0usize;
    let mut exceeds_cases = 0usize;
    for codes in institutions(3) {
        let inst = build(&codes);
        let tables: Vec<Table> = codes.iter().map(|&c| bool_table(c)).collect();
        let union = tables.iter().fold(0u8, |a, t| a | mask(t));
        // Lean pQ: the first element of D with the same signature.
        let sig = |x: usize| -> Vec<u64> { tables.iter().map(|t| t[x]).collect() };
        let lean_pq: Vec<usize> = (0..4)
            .map(|x| (0..4).find(|&z| sig(z) == sig(x)).unwrap())
            .collect();
        let table = inst.pq_table();
        for x in 0..4 {
            assert_eq!(table.values[x], POINTS[lean_pq[x]], "{codes:?} pq {x}");
            assert_eq!(inst.pq(POINTS[x]).unwrap(), POINTS[lean_pq[x]]);
            assert_eq!(inst.pq_index(POINTS[x]).unwrap(), lean_pq[x]);
        }
        // pQ_exact: equal pQ iff SigEq iff no member separates; pQ separates exactly the
        // pairs some member separates.
        for x in 0..4 {
            for y in 0..4 {
                pair_cases += 1;
                let sig_eq = tables.iter().all(|t| t[x] == t[y]);
                assert_eq!(lean_pq[x] == lean_pq[y], sig_eq);
                assert_eq!(inst.sig_eq(POINTS[x], POINTS[y]).unwrap(), sig_eq);
                assert_eq!(
                    inst.pq(POINTS[x]).unwrap() == inst.pq(POINTS[y]).unwrap(),
                    sig_eq
                );
                let separated = tables.iter().filter(|t| t[x] != t[y]).count() as u64;
                assert_eq!(inst.redundancy(POINTS[x], POINTS[y]).unwrap(), separated);
                assert_eq!(separated > 0, lean_pq[x] != lean_pq[y]);
            }
        }
        // classCount: distinct signatures, distinct pQ values.
        let sigs: BTreeSet<Vec<u64>> = (0..4).map(sig).collect();
        let reps: BTreeSet<usize> = lean_pq.iter().copied().collect();
        assert_eq!(inst.class_count() as usize, sigs.len());
        assert_eq!(sigs.len(), reps.len());
        for qc in 0..16u8 {
            knows_cases += 1;
            let q = bool_table(qc);
            // Lean Knows = FactorsOn D (pQ D Q) q.
            let factors = (0..4).all(|x| (0..4).all(|y| lean_pq[x] != lean_pq[y] || q[x] == q[y]));
            let by_mask = mask(&q) & !union == 0;
            let got = inst.knows(&question(qc)).unwrap();
            assert_eq!(got, factors, "{codes:?} q{qc}");
            assert_eq!(got, by_mask, "{codes:?} q{qc}");
            assert_eq!(inst.unresolved_pair(&question(qc)).unwrap().is_none(), got);
            // exceeds_iff.
            exceeds_cases += 1;
            let member_knows = |t: &Table| mask(&q) & !mask(t) == 0;
            let literal = by_mask && !tables.iter().any(member_knows);
            let all_pairs_separated = by_mask;
            let every_member_merges = tables.iter().all(|t| mask(&q) & !mask(t) != 0);
            assert_eq!(literal, all_pairs_separated && every_member_merges);
            assert_eq!(inst.exceeds(&question(qc)).unwrap(), literal);
            for (p, t) in tables.iter().enumerate() {
                assert_eq!(
                    inst.member_knows(p, &question(qc)).unwrap(),
                    member_knows(t)
                );
            }
        }
    }
    assert_eq!(knows_cases, 4369 * 16);
    assert_eq!(pair_cases, 4369 * 16);
    assert_eq!(exceeds_cases, 4369 * 16);
}

#[test]
fn exceeds_bounds_on_small_carriers() {
    // Lean no_exceeding_on_two_points and no_exceeding_single_member, over boolean
    // tables with up to three members on [0, 1].
    let carrier = Carrier::new(vec![0, 1]).unwrap();
    let tables: Vec<Vec<u64>> = (0..4u64).map(|c| vec![c & 1, (c >> 1) & 1]).collect();
    let mut cases = 0usize;
    let mut lists: Vec<Vec<usize>> = vec![vec![]];
    for len in 1..=3 {
        let mut idx = vec![0usize; len];
        loop {
            lists.push(idx.clone());
            let mut at = len;
            while at > 0 && idx[at - 1] == tables.len() - 1 {
                idx[at - 1] = 0;
                at -= 1;
            }
            if at == 0 {
                break;
            }
            idx[at - 1] += 1;
        }
    }
    assert_eq!(lists.len(), 1 + 4 + 16 + 64);
    for l in &lists {
        let inst = Institution::new(
            carrier.clone(),
            l.iter()
                .map(|&i| Presentation::new(tables[i].clone()))
                .collect(),
        )
        .unwrap();
        for q in &tables {
            cases += 1;
            let exceeds = inst.exceeds(&Presentation::new(q.clone())).unwrap();
            if !l.is_empty() {
                assert!(!exceeds, "{l:?} {q:?}");
            }
        }
    }
    assert_eq!(cases, 85 * 4);
    // Single member never exceeds itself, on the four-point space.
    let mut single = 0usize;
    for c in 0..16u8 {
        for qc in 0..16u8 {
            single += 1;
            assert!(!build(&[c]).exceeds(&question(qc)).unwrap());
        }
    }
    assert_eq!(single, 256);
}

#[test]
fn l1_k_robustness_exhaustive() {
    let masks = partition_masks();
    let tables = all_value_tables();
    let mut cases = 0usize; // (institution, question, k)
    let mut pair_checks = 0usize;
    let mut lib_replacement_checks = 0usize;
    let mut holds_count = [0usize; 3];
    let mut nontrivial_equiv = 0usize; // cases where the equivalence is not vacuous
    for codes in institutions(3) {
        let inst = build(&codes);
        let member_masks: Vec<u8> = codes.iter().map(|&c| mask(&bool_table(c))).collect();
        for qc in 0..16u8 {
            let qmask = mask(&bool_table(qc));
            let q = question(qc);
            // Independent redundancy count over q-distinct pairs.
            let mut min_r: Option<u64> = None;
            for (b, &(i, j)) in PAIRS.iter().enumerate() {
                if qmask & (1 << b) == 0 {
                    continue;
                }
                pair_checks += 1;
                let r = member_masks.iter().filter(|m| **m & (1 << b) != 0).count() as u64;
                assert_eq!(inst.redundancy(POINTS[i], POINTS[j]).unwrap(), r);
                min_r = Some(min_r.map_or(r, |m| m.min(r)));
            }
            // Library robustness against the independent minimum.
            let report = inst.robustness(&q).unwrap();
            match (min_r, &report) {
                (None, Robustness::Unbounded) => {}
                (Some(0), Robustness::NotKnown { pair }) => {
                    let (i, j) = PAIRS
                        .iter()
                        .copied()
                        .find(|&(i, j)| {
                            let b = PAIRS.iter().position(|p| *p == (i, j)).unwrap();
                            qmask & (1 << b) != 0 && member_masks.iter().all(|m| *m & (1 << b) == 0)
                        })
                        .unwrap();
                    assert_eq!(*pair, (POINTS[i], POINTS[j]));
                }
                (
                    Some(r),
                    Robustness::Bounded {
                        k, min_redundancy, ..
                    },
                ) if r > 0 => {
                    assert_eq!((*k, *min_redundancy), (r - 1, r));
                }
                other => panic!("{codes:?} q{qc}: {other:?}"),
            }
            for k in 0..=2usize {
                cases += 1;
                // RHS: every q-distinct pair has redundancy >= k + 1.
                let rhs = min_r.is_none_or(|r| r >= k as u64 + 1);
                // LHS by search over every replacement of at most k members.
                let mut lhs = true;
                for s in subsets_up_to(codes.len(), k) {
                    let kept: u8 = (0..codes.len())
                        .filter(|p| !s.contains(p))
                        .fold(0, |a, p| a | member_masks[p]);
                    let mut assign = vec![0usize; s.len()];
                    loop {
                        let replaced = assign.iter().fold(0u8, |a, &i| a | masks[i]);
                        if qmask & !(kept | replaced) != 0 {
                            lhs = false;
                        }
                        let mut at = assign.len();
                        while at > 0 && assign[at - 1] == masks.len() - 1 {
                            assign[at - 1] = 0;
                            at -= 1;
                        }
                        if at == 0 {
                            break;
                        }
                        assign[at - 1] += 1;
                    }
                }
                assert_eq!(lhs, rhs, "L1 {codes:?} q{qc} k{k}");
                assert_eq!(report.holds_for(k as u64), rhs, "API {codes:?} q{qc} k{k}");
                if rhs {
                    holds_count[k] += 1;
                }
                if min_r.is_some() {
                    nontrivial_equiv += 1;
                }
                // The same statement through the library for k <= 1 over all 256
                // replacement tables, at every position.
                if k <= 1 && codes.len() <= 2 {
                    let mut lib_lhs = inst.knows(&q).unwrap();
                    if k == 1 {
                        for p in 0..codes.len() {
                            for t in &tables {
                                lib_replacement_checks += 1;
                                let replaced = inst
                                    .with_replaced(p, Presentation::new(t.to_vec()))
                                    .unwrap();
                                lib_lhs &= replaced.knows(&q).unwrap();
                            }
                        }
                    }
                    assert_eq!(lib_lhs, rhs, "lib L1 {codes:?} q{qc} k{k}");
                }
            }
        }
    }
    assert_eq!(cases, 4369 * 16 * 3);
    // Exact counts of the enumeration, derived without running it.
    let popcount_sum: usize = (0..16u8)
        .map(|c| mask(&bool_table(c)).count_ones() as usize)
        .sum();
    assert_eq!(pair_checks, 4369 * popcount_sum);
    assert!(holds_count[0] >= holds_count[1] && holds_count[1] >= holds_count[2]);
    assert!(holds_count[2] > 0, "k = 2 must hold somewhere (constant q)");
    assert!(nontrivial_equiv > 0 && lib_replacement_checks > 0);
    eprintln!(
        "L1 cases={cases} holds(k=0,1,2)={holds_count:?} nonvacuous={nontrivial_equiv} \
         pair_checks={pair_checks} lib_replacement_checks={lib_replacement_checks}"
    );
}

#[test]
fn l2a_recruitment_preserves_knowledge() {
    let mut cases = 0usize;
    let mut gained = 0usize;
    for codes in institutions(3) {
        let inst = build(&codes);
        for qc in 0..16u8 {
            let before = inst.knows(&question(qc)).unwrap();
            for mc in 0..16u8 {
                cases += 1;
                let after = inst
                    .with_appended(Presentation::new(bool_table(mc).to_vec()))
                    .unwrap()
                    .knows(&question(qc))
                    .unwrap();
                assert!(!before || after, "{codes:?} q{qc} m{mc}");
                if !before && after {
                    gained += 1;
                }
            }
        }
    }
    assert_eq!(cases, 4369 * 16 * 16);
    assert!(gained > 0, "recruitment can also gain knowledge");
}

#[test]
fn l2b_withdrawal_and_correspondence_loss() {
    let value_tables = all_value_tables();
    let mut removal_cases = 0usize;
    let mut f3_cases = 0usize;
    let mut f3_sufficient_but_not_necessary_for_bijections = 0usize;
    let perms: Vec<[usize; 4]> = {
        let mut v = Vec::new();
        for a in 0..4 {
            for b in 0..4 {
                for c in 0..4 {
                    for d in 0..4 {
                        let p = [a, b, c, d];
                        if p.iter().collect::<BTreeSet<_>>().len() == 4 {
                            v.push(p);
                        }
                    }
                }
            }
        }
        v
    };
    assert_eq!(perms.len(), 24);
    for codes in institutions(3) {
        let inst = build(&codes);
        let masks_of: Vec<u8> = codes.iter().map(|&c| mask(&bool_table(c))).collect();
        for qc in 0..16u8 {
            let qmask = mask(&bool_table(qc));
            let q = question(qc);
            let before = inst.knows(&q).unwrap();
            // F1 over every nonempty set of affected members: exact iff.
            for bits in 1u32..(1 << codes.len()) {
                removal_cases += 1;
                let affected: Vec<usize> =
                    (0..codes.len()).filter(|i| bits & (1 << i) != 0).collect();
                let kept_union = (0..codes.len())
                    .filter(|p| !affected.contains(p))
                    .fold(0u8, |a, p| a | masks_of[p]);
                let cond = qmask & !kept_union == 0;
                let direct = inst.without_members(&affected).unwrap().knows(&q).unwrap();
                assert_eq!(direct, cond, "F1 {codes:?} q{qc} A{affected:?}");
                assert_eq!(inst.knows_after_removal(&q, &affected).unwrap(), cond);
                // Preservation of a held decision is exactly the L1 condition.
                if before {
                    assert_eq!(direct, cond);
                }
            }
            // F3 on each single member, over every relabelling map sigma: D -> D.
            for p in 0..codes.len() {
                let others = (0..codes.len())
                    .filter(|&o| o != p)
                    .fold(0u8, |a, o| a | masks_of[o]);
                let cond = qmask & !others == 0; // L1 condition for A = {p}
                let t = bool_table(codes[p]);
                let mut all_preserved = true;
                let mut some_lost = false;
                let mut perms_preserved = true;
                for sigma in &value_tables {
                    f3_cases += 1;
                    let s: Vec<usize> = sigma.iter().map(|&v| v as usize).collect();
                    let relabelled = [t[s[0]], t[s[1]], t[s[2]], t[s[3]]];
                    let known = qmask & !(others | mask(&relabelled)) == 0;
                    all_preserved &= known;
                    some_lost |= !known;
                }
                for perm in &perms {
                    let relabelled = [t[perm[0]], t[perm[1]], t[perm[2]], t[perm[3]]];
                    perms_preserved &= qmask & !(others | mask(&relabelled)) == 0;
                }
                // Sufficient: the L1 condition for the affected member preserves under
                // every relabelling map.
                if cond {
                    assert!(all_preserved, "F3 sufficient {codes:?} q{qc} p{p}");
                }
                // Necessary for maps that need not be bijections: when the condition
                // fails and the decision was held, some map loses it (a constant map).
                if before && !cond {
                    assert!(some_lost, "F3 necessary {codes:?} q{qc} p{p}");
                    if perms_preserved {
                        f3_sufficient_but_not_necessary_for_bijections += 1;
                    }
                }
            }
        }
    }
    let expected_removal: usize = institutions(3)
        .iter()
        .map(|c| 16 * ((1usize << c.len()) - 1))
        .sum();
    let expected_f3: usize = institutions(3).iter().map(|c| 16 * c.len() * 256).sum();
    assert_eq!(removal_cases, expected_removal);
    assert_eq!(f3_cases, expected_f3);
    // Refinement of the plan statement (b) for F3. With relabelling maps that need not
    // be bijections the condition is necessary and sufficient (checked above). For
    // bijections it is sufficient; necessity needs a member whose table is injective on
    // the carrier, which a boolean table on four points is not. So in this boolean
    // space the necessity also holds for bijections (count 0 below), and the failure is
    // shown by the injective member in `f3_bijections_need_not_lose_an_injective_member`.
    assert_eq!(f3_sufficient_but_not_necessary_for_bijections, 0);
    eprintln!(
        "L2b F1 cases={removal_cases} F3 cases={f3_cases} \
         boolean_space_bijection_counterexamples={f3_sufficient_but_not_necessary_for_bijections}"
    );
}

#[test]
fn l2b_f3_library_matches_oracle_on_two_member_space() {
    // Library relabelling and knows against the table definition, every sigma: D -> D.
    let value_tables = all_value_tables();
    let mut cases = 0usize;
    for codes in institutions(2) {
        let inst = build(&codes);
        for p in 0..codes.len() {
            for sigma in &value_tables {
                let sigma_points: Vec<u64> = sigma.to_vec();
                let relabelled = inst.with_relabelled(p, &sigma_points).unwrap();
                let t = bool_table(codes[p]);
                let expect: Vec<u64> = sigma.iter().map(|&s| t[s as usize]).collect();
                assert_eq!(relabelled.members()[p].values, expect);
                for qc in 0..16u8 {
                    cases += 1;
                    let others: u8 = (0..codes.len())
                        .filter(|&o| o != p)
                        .fold(0, |a, o| a | mask(&bool_table(codes[o])));
                    let expected = mask(&bool_table(qc))
                        & !(others | mask(&[expect[0], expect[1], expect[2], expect[3]]))
                        == 0;
                    assert_eq!(relabelled.knows(&question(qc)).unwrap(), expected);
                }
            }
        }
    }
    assert_eq!(cases, (16 + 2 * 256) * 256 * 16);
}

fn extension_cases(carrier_points: &[u64], new_point: u64) -> usize {
    // Insert position of the new point in the extended carrier.
    let at = carrier_points
        .iter()
        .position(|&p| p > new_point)
        .unwrap_or(carrier_points.len());
    let carrier = Carrier::new(carrier_points.to_vec()).unwrap();
    let mut cases = 0usize;
    for codes in institutions(3) {
        let inst = Institution::new(
            carrier.clone(),
            codes
                .iter()
                .map(|&c| Presentation::new(bool_table(c).to_vec()))
                .collect(),
        )
        .unwrap();
        for qc in 0..16u8 {
            let q = question(qc);
            for new_bits in 0..(1u32 << codes.len()) {
                for q_value in 0..2u64 {
                    cases += 1;
                    let member_values: Vec<u64> = (0..codes.len())
                        .map(|p| u64::from((new_bits >> p) & 1))
                        .collect();
                    let ext = InstitutionExtension {
                        point: new_point,
                        member_values: member_values.clone(),
                    };
                    let check = inst
                        .knows_after_carrier_extension(&q, &ext, q_value)
                        .unwrap();
                    // Direct recomputation on the extended carrier.
                    let extended = inst.with_extended_carrier(&ext).unwrap();
                    let mut qv = q.values.clone();
                    qv.insert(at, q_value);
                    let direct = extended.knows(&Presentation::new(qv)).unwrap();
                    assert_eq!(
                        check.knows_after, direct,
                        "{codes:?} q{qc} ext{member_values:?}"
                    );
                    assert_eq!(check.knows_before, inst.knows(&q).unwrap());
                    // Paper statement: given the decision held, it survives iff q is
                    // constant on the new point's signature class.
                    if check.knows_before {
                        assert_eq!(direct, check.class_constant);
                    }
                    assert_eq!(check.conflicting_point.is_none(), check.class_constant);
                    assert!(!direct || check.knows_before, "extension cannot repair");
                }
            }
        }
    }
    cases
}

#[test]
fn l2c_carrier_extension_exhaustive() {
    // New point after the carrier, and new points inside a gapped carrier.
    let appended = extension_cases(&[0, 1, 2, 3], 4);
    let infix = extension_cases(&[0, 2, 4, 6], 3);
    let prefix = extension_cases(&[1, 2, 3, 4], 0);
    // per institution: 16 questions * 2^m new-value choices * 2 q values.
    let per_space: usize = institutions(3)
        .iter()
        .map(|c| 16 * (1usize << c.len()) * 2)
        .sum();
    assert_eq!(appended, per_space);
    assert_eq!(infix, per_space);
    assert_eq!(prefix, per_space);
    eprintln!(
        "L2c cases={} (3 extension positions x {per_space})",
        appended + infix + prefix
    );
}

#[test]
fn l2d_target_admission() {
    let mut as_reference = 0usize;
    let mut as_member = 0usize;
    let mut exposed = 0usize;
    for codes in institutions(3) {
        let inst = build(&codes);
        for tc in 0..16u8 {
            let t = question(tc);
            let with_t = inst.with_appended(t.clone()).unwrap();
            for qc in 0..16u8 {
                let q = question(qc);
                // Target as a reference table: the institution is the same object, so
                // Knows cannot change. The target can still disagree with a held claim.
                as_reference += 1;
                if inst.knows(&q).unwrap() && q != t {
                    exposed += 1;
                }
                // Target as a member: knowledge never drops; every claim that agrees
                // with the target is known (truth_from_admitted_target).
                as_member += 1;
                assert!(!inst.knows(&q).unwrap() || with_t.knows(&q).unwrap());
                if q == t {
                    assert!(with_t.knows(&q).unwrap());
                }
            }
        }
    }
    assert_eq!(as_reference, 4369 * 256);
    assert_eq!(as_member, 4369 * 256);
    assert!(exposed > 0);
}

fn ballot_maps_for_boolean() -> Vec<BallotMap> {
    let ballots = [Ballot::Aye, Ballot::Nay, Ballot::Abstain];
    let mut maps = Vec::new();
    for a in ballots {
        for b in ballots {
            maps.push(BallotMap {
                entries: vec![(0, a), (1, b)],
            });
        }
    }
    maps
}

#[test]
fn l3_ballot_compression_exhaustive() {
    let maps = ballot_maps_for_boolean();
    assert_eq!(maps.len(), 9);
    let mut cases = 0usize; // (institution, ballot assignment)
    let mut question_cases = 0usize;
    let mut strictly_lost = 0usize;
    let mut refinement_checks = 0usize;
    for codes in institutions(3) {
        let inst = build(&codes);
        let total = 9usize.pow(codes.len() as u32);
        let known_before: Vec<bool> = (0..16u8)
            .map(|qc| inst.knows(&question(qc)).unwrap())
            .collect();
        for assignment in 0..total {
            cases += 1;
            let mut rest = assignment;
            let chosen: Vec<BallotMap> = (0..codes.len())
                .map(|_| {
                    let m = maps[rest % 9].clone();
                    rest /= 9;
                    m
                })
                .collect();
            let compressed = inst.ballot_compress(&chosen).unwrap();
            // SigEq of the members implies SigEq of the ballots.
            for &(i, j) in &PAIRS {
                refinement_checks += 1;
                if inst.sig_eq(POINTS[i], POINTS[j]).unwrap() {
                    assert!(compressed.sig_eq(POINTS[i], POINTS[j]).unwrap());
                }
            }
            for qc in 0..16u8 {
                question_cases += 1;
                let after = compressed.knows(&question(qc)).unwrap();
                // Knows [f o m] q implies Knows Q q.
                assert!(
                    !after || known_before[qc as usize],
                    "{codes:?} {assignment} q{qc}"
                );
                if known_before[qc as usize] && !after {
                    strictly_lost += 1;
                }
            }
        }
    }
    assert_eq!(cases, 1 + 16 * 9 + 256 * 81 + 4096 * 729);
    assert_eq!(question_cases, cases * 16);
    assert_eq!(refinement_checks, cases * 6);
    assert!(strictly_lost > 0, "the converse fails");
    eprintln!("L3 cases={cases} question_cases={question_cases} strictly_lost={strictly_lost}");
}

#[test]
fn l3_four_point_witness_is_decidable() {
    // parity and half on [0,1,2,3] with identity as the question: the ballots know it
    // exactly when both ballot maps are injective on {0,1}.
    let maps = ballot_maps_for_boolean();
    let inst = Institution::new(
        Carrier::new(POINTS.to_vec()).unwrap(),
        vec![
            Presentation::new(vec![0, 1, 0, 1]),
            Presentation::new(vec![0, 0, 1, 1]),
        ],
    )
    .unwrap();
    let id = Presentation::new(vec![0, 1, 2, 3]);
    assert!(inst.knows(&id).unwrap());
    let injective = |m: &BallotMap| m.entries[0].1 != m.entries[1].1;
    let mut cases = 0usize;
    let mut kept = 0usize;
    for a in &maps {
        for b in &maps {
            cases += 1;
            let compressed = inst.ballot_compress(&[a.clone(), b.clone()]).unwrap();
            let knows = compressed.knows(&id).unwrap();
            assert_eq!(knows, injective(a) && injective(b));
            if knows {
                kept += 1;
            }
        }
    }
    assert_eq!((cases, kept), (81, 36));
}

#[test]
fn ballot_compress_refusals() {
    let inst = build(&[3]);
    let missing = BallotMap {
        entries: vec![(0, Ballot::Aye)],
    };
    assert_eq!(
        inst.ballot_compress(&[missing]).unwrap_err(),
        Refusal::BallotMapNotTotal {
            member: 0,
            value: 1
        }
    );
    let unsorted = BallotMap {
        entries: vec![(1, Ballot::Aye), (0, Ballot::Nay)],
    };
    assert_eq!(
        inst.ballot_compress(&[unsorted]).unwrap_err().code(),
        "ballot_map_invalid"
    );
    assert_eq!(
        inst.ballot_compress(&[]).unwrap_err().code(),
        "table_misaligned"
    );
}

#[test]
fn f3_bijections_need_not_lose_an_injective_member() {
    // One injective member (identity on four points) and the identity question. The L1
    // condition for the affected member fails: no other member separates any pair, so
    // knowledge is lost under removal and under a constant relabelling. Every one of
    // the 24 bijective relabellings keeps it. So for F3 restricted to bijections the
    // L1 condition is sufficient and not necessary.
    let inst = Institution::new(
        Carrier::new(POINTS.to_vec()).unwrap(),
        vec![Presentation::new(vec![0, 1, 2, 3])],
    )
    .unwrap();
    let q = Presentation::new(vec![0, 1, 2, 3]);
    assert!(inst.knows(&q).unwrap());
    assert!(!inst.knows_after_removal(&q, &[0]).unwrap());
    assert!(!inst
        .with_relabelled(0, &[2, 2, 2, 2])
        .unwrap()
        .knows(&q)
        .unwrap());
    let mut bijections = 0usize;
    for a in 0..4u64 {
        for b in 0..4u64 {
            for c in 0..4u64 {
                for d in 0..4u64 {
                    let sigma = [a, b, c, d];
                    if sigma.iter().collect::<BTreeSet<_>>().len() == 4 {
                        bijections += 1;
                        assert!(inst.with_relabelled(0, &sigma).unwrap().knows(&q).unwrap());
                    }
                }
            }
        }
    }
    assert_eq!(bijections, 24);
}
