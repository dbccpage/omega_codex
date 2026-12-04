//! Rung 1 (Floor) tests.
//!
//! Each test is named `<node>_<theorem>` after the Lean theorem it compares
//! against (the module is named in `code/rust/src/spine/floor.rs`). The tests
//! do the quantification: they enumerate the finite class stated in each
//! comment and assert the Lean statement on it. A test named
//! `<node>_mutation_*` shows that a deliberately wrong variant of a check
//! fails. Passing is evidence on the enumerated cases only.

use omega_codex_kernels::spine::floor::{
    der_03, der_102, der_331, der_333, der_335, der_86, der_87, homs, is_hom, is_initial_up_to, is_injective, maps,
    primitive_terms_floor as paf, tfq_0453, tfq_0537, Ptd, Rel,
};

/// All relations on carriers of `lo..=hi` points.
fn rels(lo: usize, hi: usize) -> Vec<Rel> {
    (lo..=hi).flat_map(Rel::all).collect()
}

/// All lists over `{0, .., m-1}` of length at most `max_len`.
fn lists(m: usize, max_len: usize) -> Vec<Vec<usize>> {
    (0..=max_len).flat_map(|len| maps(len, m)).collect()
}

fn identity(n: usize) -> Vec<usize> {
    (0..n).collect()
}

// ---------------------------------------------------------------------------
// DER-03  fm/lean/TorsorAndOperations.lean
// ---------------------------------------------------------------------------

#[test]
fn der_03_subsingleton_image_no_irrefl_witness() {
    // Every irreflexive R on 1..=3 points, every map from the one-point carrier.
    for r in rels(1, 3).iter().filter(|r| r.is_irrefl()) {
        assert!(der_03::subsingleton_image_witnesses(r).is_empty());
    }
}

#[test]
fn der_03_indexed_admission_requires_index_ne() {
    // Irreflexive R on 1..=3 points, index sorts of 1..=3 indices, every step table.
    for r in rels(1, 3).iter().filter(|r| r.is_irrefl()) {
        for idx in 1..=3 {
            for step in maps(idx, r.n()) {
                assert!(der_03::indexed_admissions(r, &step).iter().all(|&(i, j)| i != j));
            }
        }
    }
}

#[test]
fn der_03_list_expansion_requires_length_two() {
    // Irreflexive R on 1..=3 points, every expansion list of length <= 3.
    let mut reached = false;
    for r in rels(1, 3).iter().filter(|r| r.is_irrefl()) {
        for list in lists(r.n(), 3) {
            for (a, b) in der_03::related_members(r, &list) {
                assert_ne!(a, b);
                assert!(list.len() >= 2);
                reached = true;
            }
        }
    }
    assert!(reached, "the hypothesis must be satisfiable somewhere");
}

#[test]
fn der_03_second_token_required() {
    // State sorts of 1..=3 states, every pair of successor states, every Boolean readout.
    for q in 1..=3usize {
        for readout in maps(q, 2) {
            let readout: Vec<bool> = readout.iter().map(|&v| v == 1).collect();
            for sf in 0..q {
                for st in 0..q {
                    if der_03::readout_separates(sf, st, &readout) {
                        assert_ne!(sf, st);
                    }
                }
            }
        }
    }
}

#[test]
fn der_03_equivariant_witness_is_s2bool() {
    // All 16 relations on two points.
    assert_eq!(der_03::irreflexive_witnesses(true), vec![der_03::s2bool()]);
}

#[test]
fn der_03_no_swap_fixed_offdiag_pair() {
    assert!(der_03::swap_fixed_offdiag_pairs().is_empty());
}

#[test]
fn der_03_equivariant_fixed_point_preserved() {
    // Carriers of 1..=3 points, every sigma, every f commuting with it, every fixed point.
    for n in 1..=3usize {
        for sigma in maps(n, n) {
            for f in maps(n, n).iter().filter(|f| der_03::commutes(&sigma, f)) {
                for x in (0..n).filter(|&x| sigma[x] == x) {
                    assert_eq!(sigma[f[x]], f[x]);
                }
            }
        }
    }
}

#[test]
fn der_03_equivariant_family_invariant() {
    // S and R of two points, every pair of actions, every family of lists of length <= 2.
    let lists2 = lists(2, 2);
    for act_s in maps(2, 2) {
        for act_r in maps(2, 2) {
            for l0 in &lists2 {
                for l1 in &lists2 {
                    let family = vec![l0.clone(), l1.clone()];
                    if !der_03::family_equivariant(&act_s, &act_r, &family) {
                        continue;
                    }
                    for s in (0..2).filter(|&s| act_s[s] == s) {
                        assert_eq!(der_03::map_list(&act_r, &family[s]), family[s]);
                    }
                }
            }
        }
    }
}

#[test]
fn der_03_swap3_deterministic_vs_multi_offer() {
    let swap3 = der_03::swap3();
    let offer = der_03::offer12();
    let equivariant = der_03::equivariant_endomaps(&swap3);
    assert!(!equivariant.is_empty());
    assert!(equivariant.iter().all(|f| f[0] == 0));
    assert!(der_03::offer_invariant(&swap3, &offer));
    assert!(der_03::offer_fixed_members(&swap3, &offer).is_empty());
}

#[test]
fn der_03_mutation_wrong_variants_fail() {
    // A relation with a loop does admit a witness from the one-point carrier.
    assert!(!der_03::subsingleton_image_witnesses(&Rel::full(2)).is_empty());
    // Without swap-equivariance the witness is not unique: D2, D2rev and S2Bool all qualify.
    let free = der_03::irreflexive_witnesses(false);
    assert_eq!(free.len(), 3);
    assert!(free.contains(&der_03::d2()) && free.contains(&der_03::d2rev()));
    // With the identity in place of swap3 an equivariant endomap may move 0.
    assert!(der_03::equivariant_endomaps(&identity(3)).iter().any(|f| f[0] != 0));
    // The offer {0, 1} is not swap3-invariant, and the offer {0} has a fixed member.
    assert!(!der_03::offer_invariant(&der_03::swap3(), &[true, true, false]));
    assert_eq!(der_03::offer_fixed_members(&der_03::swap3(), &[true, false, false]), vec![0]);
    // A reflexive relation relates a member of a one-element list to itself.
    assert_eq!(der_03::related_members(&Rel::full(1), &[0]), vec![(0, 0)]);
}

// ---------------------------------------------------------------------------
// DER-45 and TFQ-0630  fm/lean/WitnessedDifference/PrimitiveTermsFloor.lean
// ---------------------------------------------------------------------------

fn paf_endpoints_apart() {
    // Every exhibited cut on 1..=3 points.
    let mut count = 0;
    for n in 1..=3 {
        for cut in paf::ExhibitedCut::all(n) {
            assert_ne!(cut.first(), cut.second());
            count += 1;
        }
    }
    assert!(count > 0);
}

fn paf_no_cut_on_subsingleton() {
    // The empty and the one-point carrier carry no exhibited cut.
    assert!(paf::ExhibitedCut::all(0).is_empty());
    assert!(paf::ExhibitedCut::all(1).is_empty());
    assert!(paf::ExhibitedCut::new(Rel::full(1), 0, 0).is_none());
    assert!(paf::ExhibitedCut::new(Rel::empty(1), 0, 0).is_none());
}

fn paf_identification_breaks_law() {
    // Cuts on 2..=3 points, every q into 1..=3 points, every irreflexive target that q preserves into.
    let mut reached = false;
    for n in 2..=3 {
        for cut in paf::ExhibitedCut::all(n) {
            for m in 1..=3 {
                for q in maps(n, m) {
                    for target in Rel::all(m).filter(Rel::is_irrefl) {
                        if paf::preserves(&cut, &q, &target) {
                            assert_ne!(q[cut.first()], q[cut.second()]);
                            reached = true;
                        }
                    }
                }
            }
        }
    }
    assert!(reached);
}

fn paf_instance_without_law_allows_singleton() {
    let r = paf::singleton_instance_without_law();
    assert_eq!(r.n(), 1);
    assert!(r.holds(0, 0));
}

fn paf_law_without_instance_allows_singleton() {
    let r = paf::singleton_law_without_instance();
    assert_eq!(r.n(), 1);
    assert!(r.is_irrefl());
}

fn paf_minimum_has_two_orientations() {
    assert_ne!(paf::forward_cut().first(), paf::reverse_cut().first());
    assert_eq!(paf::forward_cut().relation().n(), 2);
    assert_eq!(paf::reverse_cut().relation().n(), 2);
}

fn paf_raw_item_cost_ties() {
    assert_eq!(
        paf::item_cost(paf::SeparationResponse::UnaryMark),
        paf::item_cost(paf::SeparationResponse::BinaryLink)
    );
}

fn paf_declared_arity_cost_selects() {
    assert!(paf::arity_cost(paf::SeparationResponse::UnaryMark) < paf::arity_cost(paf::SeparationResponse::BinaryLink));
}

fn paf_mutation_wrong_variants_fail() {
    // Without the protected law on the target, an identification may merge the two ends.
    let cut = paf::forward_cut();
    let merge_all = vec![0, 0];
    let looped_target = Rel::full(1);
    assert!(paf::preserves(&cut, &merge_all, &looped_target));
    assert_eq!(merge_all[cut.first()], merge_all[cut.second()]);
    // With the law on the target the same identification preserves into nothing.
    assert!(Rel::all(1).filter(Rel::is_irrefl).all(|t| !paf::preserves(&cut, &merge_all, &t)));
    // Instance and law together are refused on the singleton; either alone is not.
    assert!(paf::ExhibitedCut::new(paf::singleton_instance_without_law(), 0, 0).is_none());
    // The item cost alone does not select: a strict comparison on it fails.
    assert!(
        !(paf::item_cost(paf::SeparationResponse::UnaryMark) < paf::item_cost(paf::SeparationResponse::BinaryLink))
    );
}

#[test]
fn der_45_endpoints_apart() {
    paf_endpoints_apart();
}
#[test]
fn der_45_no_cut_on_subsingleton() {
    paf_no_cut_on_subsingleton();
}
#[test]
fn der_45_identification_breaks_law() {
    paf_identification_breaks_law();
}
#[test]
fn der_45_instance_without_law_allows_singleton() {
    paf_instance_without_law_allows_singleton();
}
#[test]
fn der_45_law_without_instance_allows_singleton() {
    paf_law_without_instance_allows_singleton();
}
#[test]
fn der_45_minimum_has_two_orientations() {
    paf_minimum_has_two_orientations();
}
#[test]
fn der_45_raw_item_cost_ties() {
    paf_raw_item_cost_ties();
}
#[test]
fn der_45_declared_arity_cost_selects() {
    paf_declared_arity_cost_selects();
}
#[test]
fn der_45_mutation_wrong_variants_fail() {
    paf_mutation_wrong_variants_fail();
}

#[test]
fn tfq_0630_endpoints_apart() {
    paf_endpoints_apart();
}
#[test]
fn tfq_0630_no_cut_on_subsingleton() {
    paf_no_cut_on_subsingleton();
}
#[test]
fn tfq_0630_identification_breaks_law() {
    paf_identification_breaks_law();
}
#[test]
fn tfq_0630_instance_without_law_allows_singleton() {
    paf_instance_without_law_allows_singleton();
}
#[test]
fn tfq_0630_law_without_instance_allows_singleton() {
    paf_law_without_instance_allows_singleton();
}
#[test]
fn tfq_0630_minimum_has_two_orientations() {
    paf_minimum_has_two_orientations();
}
#[test]
fn tfq_0630_raw_item_cost_ties() {
    paf_raw_item_cost_ties();
}
#[test]
fn tfq_0630_declared_arity_cost_selects() {
    paf_declared_arity_cost_selects();
}
#[test]
fn tfq_0630_mutation_wrong_variants_fail() {
    paf_mutation_wrong_variants_fail();
}

// ---------------------------------------------------------------------------
// TFQ-0537  fm/lean/Math/WitnessedDifference/PointedRelation.lean
// ---------------------------------------------------------------------------

#[test]
fn tfq_0537_self_loop_countermodel() {
    let r = tfq_0537::self_loop();
    assert_eq!(r.n(), 1); // exactly one point
    assert!(r.holds(0, 0)); // the marked pair is related
    assert_eq!(tfq_0537::related_not_distinct(1), vec![(r, 0, 0)]); // and its points are equal
}

#[test]
fn tfq_0537_empty_two_countermodel() {
    let r = tfq_0537::empty_two();
    assert_eq!(r.n(), 2);
    assert!(!r.holds(0, 1));
    assert!(tfq_0537::distinct_not_related(2).contains(&(r, 0, 1)));
}

#[test]
fn tfq_0537_related_not_implies_distinct() {
    // The implication "related -> distinct" has a counterexample on one point.
    assert!(!tfq_0537::related_not_distinct(1).is_empty());
}

#[test]
fn tfq_0537_distinct_not_implies_related() {
    // The implication "distinct -> related" has a counterexample on two points, none on one.
    assert!(!tfq_0537::distinct_not_related(2).is_empty());
    assert!(tfq_0537::distinct_not_related(1).is_empty());
}

#[test]
fn tfq_0537_irreflexive_related_implies_distinct() {
    // Every irreflexive relation on 1..=3 points.
    for n in 1..=3 {
        assert!(tfq_0537::related_equal_pairs(n, true).is_empty());
    }
}

#[test]
fn tfq_0537_pointed_relation_independence() {
    assert!(!tfq_0537::related_not_distinct(1).is_empty());
    assert!(!tfq_0537::distinct_not_related(2).is_empty());
    assert!((1..=3).all(|n| tfq_0537::related_equal_pairs(n, true).is_empty()));
}

#[test]
fn tfq_0537_pointed_relation_independence_fin() {
    // Fin 1: R a b and a = b. Fin 2: a != b and not R a b. Third conjunct on 1..=3 points.
    assert!(tfq_0537::related_not_distinct(1).iter().any(|&(r, a, b)| r.holds(a, b) && a == b));
    assert!(tfq_0537::distinct_not_related(2).iter().any(|&(r, a, b)| a != b && !r.holds(a, b)));
    assert!((1..=3).all(|n| tfq_0537::related_equal_pairs(n, true).is_empty()));
}

#[test]
fn tfq_0537_mutation_irreflexivity_cannot_be_dropped() {
    // Without the irreflexivity hypothesis the third fact has counterexamples at every size.
    for n in 1..=3 {
        assert!(!tfq_0537::related_equal_pairs(n, false).is_empty());
    }
}

// ---------------------------------------------------------------------------
// TFQ-0453  fm/lean/WitnessedDifference/WdpBatch7.lean
// ---------------------------------------------------------------------------

#[test]
fn tfq_0453_closure_round_bound_all_pairs() {
    // n <= 12, every split rounds + remaining <= allPairsCount n.
    for n in 0..=12u64 {
        let cap = tfq_0453::all_pairs_count(n);
        for rounds in 0..=cap {
            for remaining in 0..=(cap - rounds) {
                assert!(rounds + remaining <= cap && rounds <= cap);
            }
        }
    }
    assert_eq!(tfq_0453::all_pairs_count(2), 1);
    assert_eq!(tfq_0453::all_pairs_count(3), 3);
    assert_eq!(tfq_0453::all_pairs_count(4), 6);
}

#[test]
fn tfq_0453_closure_fixpoint_no_unresolved_demand() {
    // Every separation table on 1..=3 data.
    for n in 1..=3usize {
        for bits in 0u32..(1 << (n * n)) {
            let sep: Vec<Vec<bool>> = (0..n)
                .map(|i| (0..n).map(|j| (bits >> (i * n + j)) & 1 == 1).collect())
                .collect();
            let fixpoint = (0..n).all(|i| (0..n).all(|j| i == j || sep[i][j]));
            if fixpoint {
                assert!(tfq_0453::unresolved_pairs(&sep).is_empty());
            }
        }
    }
}

#[test]
fn tfq_0453_collapsed_pair_needs_external_policy_or_supply() {
    assert_eq!(tfq_0453::post_fixpoint_new_demands(0, 0, false), 0);
    assert_eq!(tfq_0453::post_fixpoint_new_demands(0, 1, false), 1);
    assert_eq!(tfq_0453::post_fixpoint_new_demands(0, 0, true), 1);
}

#[test]
fn tfq_0453_identity_is_index_not_profile_u0f() {
    let m = tfq_0453::u0f_active_marks;
    assert!(m(0).is_empty() && m(2).is_empty());
    assert_eq!(m(0), m(2));
    assert_ne!(m(1), m(0));
    assert_ne!(m(1), m(2));
}

#[test]
fn tfq_0453_distinct_indices_can_share_profile() {
    // The profile map on Fin 3 is not injective.
    let shared = (0..3).any(|i| (0..3).any(|j| i != j && tfq_0453::u0f_active_marks(i) == tfq_0453::u0f_active_marks(j)));
    assert!(shared);
}

#[test]
fn tfq_0453_no_hom_from_self_loop_to_strict_clock() {
    // Sources of 1..=3 states with a fixed point, targets of 1..=3 states without one.
    let mut reached = false;
    for s in 1..=3usize {
        for step_s in maps(s, s).iter().filter(|f| tfq_0453::has_fixed_point(f)) {
            for t in 1..=3usize {
                for step_t in maps(t, t).iter().filter(|f| !tfq_0453::has_fixed_point(f)) {
                    assert!(tfq_0453::clock_homs(step_s, step_t).is_empty());
                    reached = true;
                }
            }
        }
    }
    assert!(reached);
}

#[test]
fn tfq_0453_stuttered_adequate_process_not_state_minimal() {
    for y in [false, true] {
        let from_two = [false, true].iter().any(|&b| tfq_0453::minimal2_obs(b) == y);
        let from_three = (0..3).any(|x| tfq_0453::stuttered3_obs(x) == y);
        assert_eq!(from_two, from_three);
    }
    assert_eq!(tfq_0453::stuttered3_obs(1), tfq_0453::stuttered3_obs(2));
}

#[test]
fn tfq_0453_sealed_terminal_clauses_a_to_f_bundle() {
    assert!((0..3).all(|x| tfq_0453::inert_step(x) == x));
    assert!((0..3).all(|x| (0..3).all(|y| tfq_0453::empty_judgment_profile(x) == tfq_0453::empty_judgment_profile(y))));
    assert_eq!(tfq_0453::FIRST_SEPARATION_MIN_COST, 2);
    assert_eq!(tfq_0453::READING_L_MU1_TIED_CLASSES, 3);
    assert_eq!(tfq_0453::READING_F_MU1_CLASSES, 5);
    assert_eq!(tfq_0453::MU2_UNIQUE_CLASS_COUNT, 1);
    for i in 0..3 {
        for j in (0..3).filter(|&j| j != i) {
            assert_ne!(tfq_0453::unary_mark_response(i, i), tfq_0453::unary_mark_response(i, j));
        }
    }
    assert_eq!(tfq_0453::all_pairs_count(2), 1);
    assert_eq!(tfq_0453::all_pairs_count(3), 3);
}

#[test]
fn tfq_0453_sn4_terminal_demand_empty_with_retained_history() {
    assert_eq!(tfq_0453::complete_graph_edges(4), 6);
    assert_eq!(tfq_0453::complete_graph_cycle_rank(4), 3);
    assert_eq!(tfq_0453::complete_graph_cycle_rank(4) + (4 - 1), tfq_0453::complete_graph_edges(4));
}

#[test]
fn tfq_0453_complete_graph_cycle_rank_identity() {
    // m in 1..=500 (the Lean theorem is for every m >= 1).
    for m in 1..=500u64 {
        assert_eq!(tfq_0453::complete_graph_cycle_rank(m) + (m - 1), tfq_0453::complete_graph_edges(m));
    }
}

#[test]
fn tfq_0453_mutation_wrong_variants_fail() {
    // If the target clock has a fixed point, a homomorphism from a self-loop exists.
    assert!(!tfq_0453::clock_homs(&[0], &[0, 0]).is_empty());
    // If the source has no fixed point, a homomorphism into a strict clock exists.
    assert!(!tfq_0453::clock_homs(&[1, 0], &[1, 0]).is_empty());
    // A cycle rank that subtracts m in place of m - 1 breaks the identity at K_4.
    let wrong_rank = |m: u64| tfq_0453::complete_graph_edges(m).saturating_sub(m);
    assert_ne!(wrong_rank(4) + (4 - 1), tfq_0453::complete_graph_edges(4));
    // A constant three-state readout is not adequate: it misses an observation the minimal one makes.
    let constant_obs = |_x: usize| false;
    assert!([false, true].iter().any(|&b| tfq_0453::minimal2_obs(b)));
    assert!(!(0..3).any(constant_obs));
    // A separation table with one unresolved off-diagonal pair is not at the fixpoint.
    let sep = vec![vec![false, true], vec![false, false]];
    assert_eq!(tfq_0453::unresolved_pairs(&sep), vec![(1, 0)]);
}

// ---------------------------------------------------------------------------
// DER-86  fm/lean/Studies/OccurrenceLadder.lean
// ---------------------------------------------------------------------------

use der_86::{LogEvent, LogState, Receipt, ReceiptState};

/// Small universe for the log theorems: two events, two points, two register values.
fn log_states() -> Vec<LogState> {
    let mut out = Vec::new();
    for log in lists(2, 2) {
        for q in maps(2, 2) {
            out.push(LogState { log: log.clone(), q });
        }
    }
    out
}

fn log_events() -> Vec<LogEvent> {
    let mut out = vec![LogEvent::Record(0), LogEvent::Record(1)];
    out.extend(maps(2, 2).into_iter().map(LogEvent::Reread));
    out
}

fn event_lists(max_len: usize) -> Vec<Vec<LogEvent>> {
    let events = log_events();
    lists(events.len(), max_len)
        .into_iter()
        .map(|l| l.into_iter().map(|i| events[i].clone()).collect())
        .collect()
}

/// Every pair of tables `src`, `dst` from two events to two points.
fn src_dst() -> Vec<(Vec<usize>, Vec<usize>)> {
    let mut out = Vec::new();
    for s in maps(2, 2) {
        for d in maps(2, 2) {
            out.push((s.clone(), d));
        }
    }
    out
}

/// Every event model on two points with at most two events and a two-valued readout.
fn ev_models() -> Vec<der_86::EvModel> {
    let mut out = Vec::new();
    for k in 0..=2usize {
        for src in maps(k, 2) {
            for dst in maps(k, 2) {
                for occ in maps(k, 2) {
                    for q in maps(2, 2) {
                        out.push(der_86::EvModel {
                            n_p: 2,
                            src: src.clone(),
                            dst: dst.clone(),
                            occurred: occ.iter().map(|&o| o == 1).collect(),
                            q,
                        });
                    }
                }
            }
        }
    }
    out
}

#[test]
fn der_86_irrefl_iff_witnessed_by_id() {
    for r in rels(1, 3) {
        assert_eq!(r.is_irrefl(), der_86::witnessed_by(&r, &der_86::id_readout(r.n())));
    }
}

#[test]
fn der_86_witnessed_implies_irrefl() {
    // Relations on 1..=3 points, readouts into registers of 1..=3 values.
    for r in rels(1, 3) {
        for o in 1..=3 {
            for q in maps(r.n(), o) {
                if der_86::witnessed_by(&r, &q) {
                    assert!(r.is_irrefl());
                }
            }
        }
    }
}

#[test]
fn der_86_constant_readout_witnesses_nothing() {
    for r in rels(1, 3).iter().filter(|r| !r.pairs().is_empty()) {
        assert!(!der_86::witnessed_by(r, &vec![0; r.n()]));
    }
}

#[test]
fn der_86_irrefl_iff_possibly_witnessed() {
    // "Some readout" ranges over registers of 1..=n values.
    for r in rels(1, 3) {
        let possibly = (1..=r.n()).any(|o| maps(r.n(), o).iter().any(|q| der_86::witnessed_by(&r, q)));
        assert_eq!(r.is_irrefl(), possibly);
    }
}

#[test]
fn der_86_no_readout_uniform_criterion() {
    // Finite fact behind the Lean theorem: for irreflexive W with a pair, the verdict depends on the readout.
    for r in rels(2, 3).iter().filter(|r| r.is_irrefl() && !r.pairs().is_empty()) {
        assert!(der_86::readout_verdicts_differ(r));
    }
}

#[test]
fn der_86_registerable_iff_ne() {
    for n in 1..=3usize {
        for a in 0..n {
            for b in 0..n {
                let registerable = (1..=n).any(|o| maps(n, o).iter().any(|q| q[a] != q[b]));
                assert_eq!(registerable, a != b);
            }
        }
    }
}

#[test]
fn der_86_pair_has_separating_boolean_coarsening() {
    for n in 1..=3usize {
        for o in 1..=3usize {
            for q in maps(n, o) {
                for a in 0..n {
                    for b in (0..n).filter(|&b| q[a] != q[b]) {
                        let g = der_86::boolean_coarsening(&q, a, o);
                        assert!(g[q[a]] && !g[q[b]]);
                    }
                }
            }
        }
    }
}

#[test]
fn der_86_triangle_needs_three() {
    assert!(maps(3, 2).iter().all(|q| !der_86::witnessed_by(&der_86::tri(), q)));
    assert!(maps(3, 3).iter().any(|q| der_86::witnessed_by(&der_86::tri(), q)));
}

#[test]
fn der_86_bit_cuts_incomparable() {
    assert_ne!(der_86::merge_a(0), der_86::merge_a(1));
    assert_ne!(der_86::merge_b(0), der_86::merge_b(1));
    assert!(der_86::factorizations(&der_86::merge_a, &der_86::merge_b).is_empty());
    assert!(der_86::factorizations(&der_86::merge_b, &der_86::merge_a).is_empty());
}

#[test]
fn der_86_apart_irrefl() {
    for n in 1..=3 {
        for o in 1..=3 {
            assert!(maps(n, o).iter().all(|q| der_86::apart(q).is_irrefl()));
        }
    }
}

#[test]
fn der_86_apart_symm() {
    for n in 1..=3 {
        for o in 1..=3 {
            assert!(maps(n, o).iter().all(|q| der_86::apart(q).is_symmetric()));
        }
    }
}

#[test]
fn der_86_oriented_not_a_readout() {
    // Registers of 1..=3 values (a readout of Bool takes at most two).
    for o in 1..=3 {
        assert!(der_86::readouts_presenting(&der_86::oriented(), o).is_empty());
    }
}

#[test]
fn der_86_gap_not_a_readout() {
    for o in 1..=4 {
        assert!(der_86::readouts_presenting(&der_86::gap(), o).is_empty());
    }
}

#[test]
fn der_86_apart_is_apart_of_ne_dec_of_dec_eq_of_located() {
    // One finite check for the three Lean theorems (their decidability hypotheses hold here).
    for n in 1..=4 {
        for o in 1..=3 {
            assert!(maps(n, o).iter().all(|q| der_86::apart_is_apartness(q)));
        }
    }
}

#[test]
fn der_86_w_irrefl() {
    assert!(ev_models().iter().all(|m| m.w_rel().is_irrefl()));
}

#[test]
fn der_86_w_witnessed_by_q() {
    assert!(ev_models().iter().all(|m| der_86::witnessed_by(&m.w_rel(), &m.q)));
}

#[test]
fn der_86_w_is_truncation() {
    for m in ev_models() {
        for a in 0..2 {
            for b in 0..2 {
                assert_eq!(m.w(a, b), !m.witnesses(a, b).is_empty());
            }
        }
    }
}

#[test]
fn der_86_ne_statable_without_events() {
    assert_eq!(der_86::no_events().w_rel(), Rel::empty(2));
}

#[test]
fn der_86_possible_not_witnessed() {
    let m = der_86::possible();
    assert!((0..m.src.len()).any(|e| m.q[m.src[e]] != m.q[m.dst[e]]));
    assert!(!m.w(0, 1));
}

#[test]
fn der_86_occurred_not_witnessed() {
    let m = der_86::blind_at(true);
    assert!((0..m.src.len()).any(|e| m.occurred[e] && m.src[e] != m.dst[e]));
    assert_eq!(m.w_rel(), Rel::empty(2));
}

#[test]
fn der_86_occurred_witnessed() {
    assert!(der_86::one_event().w(0, 1));
}

#[test]
fn der_86_self_event_not_a_difference() {
    let m = der_86::self_event();
    assert!(m.occurred[0]);
    assert!(!m.w(0, 0));
}

#[test]
fn der_86_multiplicity_invisible_event() {
    let (one, two) = (der_86::one_event(), der_86::two_events());
    assert_eq!(one.w_rel(), two.w_rel());
    assert!(two.occurred[0] && two.occurred[1]);
    assert_eq!(one.witnesses(0, 1).len(), 1);
    assert_eq!(two.witnesses(0, 1).len(), 2);
}

#[test]
fn der_86_orientation_lost_in_readout() {
    let m = der_86::one_event();
    assert!(m.w(0, 1) && !m.w(1, 0));
    let ap = der_86::apart(&m.q);
    assert_eq!(ap.holds(0, 1), ap.holds(1, 0));
}

#[test]
fn der_86_forgotten_not_decodable() {
    // S of 1..=3 states, D and X of 1..=2 values.
    for s in 1..=3usize {
        for d in 1..=2usize {
            for x in 1..=2usize {
                for describe in maps(s, d) {
                    for datum in maps(s, x) {
                        let forgotten = (0..s).any(|i| (0..s).any(|j| describe[i] == describe[j] && datum[i] != datum[j]));
                        if forgotten {
                            assert!(der_86::decoders(&describe, &datum, d, x).is_empty());
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn der_86_occurrence_not_decodable_from_w_q() {
    // Same W and same Q, different occurrence: the two instances o = false, true.
    let (f, t) = (der_86::blind_at(false), der_86::blind_at(true));
    assert_eq!(f.w_rel(), t.w_rel());
    assert_eq!(f.q, t.q);
    assert_ne!(f.occurred, t.occurred);
}

#[test]
fn der_86_occ_model_w() {
    for extra in [false, true] {
        assert_eq!(der_86::occ_model(extra).w_rel(), Rel::edge(2, 0, 1));
    }
}

#[test]
fn der_86_second_occurrence_not_decodable_from_w_q() {
    let (f, t) = (der_86::occ_model(false), der_86::occ_model(true));
    assert!(f.w(0, 1));
    assert_eq!(f.w_rel(), t.w_rel());
    assert_eq!(f.q, t.q);
    assert!(!f.occurred[1] && t.occurred[1]);
}

#[test]
fn der_86_invariant_run_of_allowed() {
    // Three states, two events, every step table, invariant, allowed set; lists of length <= 3.
    let event_lists = lists(2, 3);
    for table in maps(6, 3) {
        let step = |s: &usize, e: &usize| table[s * 2 + e];
        for inv in maps(3, 2) {
            for allowed in maps(2, 2) {
                let hyp = (0..3).all(|s| (0..2).all(|e| allowed[e] == 0 || inv[s] == 0 || inv[step(&s, &e)] == 1));
                if !hyp {
                    continue;
                }
                for l in event_lists.iter().filter(|l| l.iter().all(|&e| allowed[e] == 1)) {
                    for s in (0..3).filter(|&s| inv[s] == 1) {
                        assert_eq!(inv[der_86::run(&step, &s, l)], 1);
                    }
                }
            }
        }
    }
}

#[test]
fn der_86_invariant_run() {
    let event_lists = lists(2, 3);
    for table in maps(6, 3) {
        let step = |s: &usize, e: &usize| table[s * 2 + e];
        for inv in maps(3, 2) {
            let hyp = (0..3).all(|s| (0..2).all(|e| inv[s] == 0 || inv[step(&s, &e)] == 1));
            if !hyp {
                continue;
            }
            for l in &event_lists {
                for s in (0..3).filter(|&s| inv[s] == 1) {
                    assert_eq!(inv[der_86::run(&step, &s, l)], 1);
                }
            }
        }
    }
}

#[test]
fn der_86_proj_preserved_run() {
    let event_lists = lists(2, 3);
    for table in maps(6, 3) {
        let step = |s: &usize, e: &usize| table[s * 2 + e];
        for proj in maps(3, 2) {
            for allowed in maps(2, 2) {
                let hyp = (0..3).all(|s| (0..2).all(|e| allowed[e] == 0 || proj[step(&s, &e)] == proj[s]));
                if !hyp {
                    continue;
                }
                for l in event_lists.iter().filter(|l| l.iter().all(|&e| allowed[e] == 1)) {
                    for s in 0..3 {
                        assert_eq!(proj[der_86::run(&step, &s, l)], proj[s]);
                    }
                }
            }
        }
    }
}

#[test]
fn der_86_observable_now_iff_w() {
    for (src, dst) in src_dst() {
        for s in log_states() {
            let m = der_86::to_ev_model(&src, &dst, &s);
            for a in 0..2 {
                for b in 0..2 {
                    assert_eq!(der_86::observable_now(&src, &dst, &s, a, b), m.w(a, b));
                }
            }
        }
    }
}

#[test]
fn der_86_readout_only_run_records_nothing() {
    for s in log_states() {
        for l in event_lists(3).iter().filter(|l| l.iter().all(LogEvent::is_readout)) {
            assert_eq!(der_86::run(&der_86::log_step, &s, l).log, s.log);
        }
    }
}

#[test]
fn der_86_record_accepted() {
    for s in log_states() {
        for e in 0..2 {
            assert!(der_86::accepted(&der_86::log_step, &s, &LogEvent::Record(e)));
        }
    }
}

#[test]
fn der_86_reread_same_inert() {
    for s in log_states() {
        assert!(!der_86::accepted(&der_86::log_step, &s, &LogEvent::Reread(s.q.clone())));
    }
}

#[test]
fn der_86_log_mem_persists() {
    let all_lists = event_lists(3);
    for s in log_states() {
        for l in &all_lists {
            let end = der_86::run(&der_86::log_step, &s, l);
            assert!(s.log.iter().all(|e| end.log.contains(e)));
        }
    }
}

#[test]
fn der_86_repetition_new_record_same_observable() {
    for (src, dst) in src_dst() {
        for s in log_states() {
            for e in 0..2 {
                let once = der_86::run(&der_86::log_step, &s, &[LogEvent::Record(e)]);
                let twice = der_86::run(&der_86::log_step, &s, &[LogEvent::Record(e), LogEvent::Record(e)]);
                assert_ne!(once, twice);
                for a in 0..2 {
                    for b in 0..2 {
                        assert_eq!(
                            der_86::observable_now(&src, &dst, &twice, a, b),
                            der_86::observable_now(&src, &dst, &once, a, b)
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn der_86_observable_retained_under_reread_iff() {
    for (src, dst) in src_dst() {
        for s in log_states() {
            for q2 in maps(2, 2) {
                let after = der_86::log_step(&s, &LogEvent::Reread(q2.clone()));
                let retained = (0..2).all(|a| {
                    (0..2).all(|b| {
                        !der_86::observable_now(&src, &dst, &s, a, b) || der_86::observable_now(&src, &dst, &after, a, b)
                    })
                });
                assert_eq!(retained, der_86::sep_mono(&src, &dst, &s, &q2));
            }
        }
    }
}

#[test]
fn der_86_record_persists_observable_lost() {
    let (src, dst) = (der_86::src_u(), der_86::dst_u());
    let s = der_86::separated_state();
    let blind = LogEvent::Reread(vec![0, 0]);
    assert!(der_86::observable_now(&src, &dst, &s, 0, 1));
    assert!(der_86::accepted(&der_86::log_step, &s, &blind));
    let after = der_86::log_step(&s, &blind);
    assert!(after.log.contains(&0));
    assert!(!der_86::observable_now(&src, &dst, &after, 0, 1));
}

#[test]
fn der_86_guarded_run_retains_observable() {
    let all_lists = event_lists(3);
    for (src, dst) in src_dst() {
        let step = |s: &LogState, e: &LogEvent| der_86::guarded_step(&src, &dst, s, e);
        for s in log_states() {
            for a in 0..2 {
                for b in 0..2 {
                    if !der_86::observable_now(&src, &dst, &s, a, b) {
                        continue;
                    }
                    for l in &all_lists {
                        assert!(der_86::observable_now(&src, &dst, &der_86::run(&step, &s, l), a, b));
                    }
                }
            }
        }
    }
}

#[test]
fn der_86_absorbing_stable_retains_nothing() {
    let start = LogState { log: vec![], q: vec![0, 1] };
    let constant = |t: &LogState, _e: &LogEvent| t.clone();
    for l in event_lists(3) {
        assert_eq!(der_86::run(&constant, &start, &l), start);
    }
    let (src, dst) = (der_86::src_u(), der_86::dst_u());
    assert!((0..2).all(|a| (0..2).all(|b| !der_86::observable_now(&src, &dst, &start, a, b))));
}

#[test]
fn der_86_reread_makes_observable_retroactively() {
    let (src, dst) = (der_86::src_u(), der_86::dst_u());
    let blind = LogState { log: vec![0], q: vec![0, 0] };
    assert!(!der_86::observable_now(&src, &dst, &blind, 0, 1));
    let after = der_86::log_step(&blind, &LogEvent::Reread(vec![0, 1]));
    assert!(der_86::observable_now(&src, &dst, &after, 0, 1));
    assert_eq!(after.log, vec![0]);
}

/// Receipt states reached from an empty receipt list by event lists of length <= 3.
fn receipt_states() -> Vec<ReceiptState> {
    let mut out = Vec::new();
    for q in maps(2, 2) {
        let start = ReceiptState { receipts: vec![], q };
        for l in event_lists(3) {
            out.push(der_86::run(&der_86::receipt_step, &start, &l));
        }
    }
    out
}

#[test]
fn der_86_to_log_step() {
    for s in receipt_states() {
        for ev in log_events() {
            assert_eq!(der_86::receipt_step(&s, &ev).to_log(), der_86::log_step(&s.to_log(), &ev));
        }
    }
}

#[test]
fn der_86_witnessed_at_persists() {
    let tails = event_lists(2);
    let (src, dst) = (vec![0, 1], vec![1, 0]);
    for s in receipt_states() {
        for a in 0..2 {
            for b in 0..2 {
                if !der_86::witnessed_at(&src, &dst, &s, a, b) {
                    continue;
                }
                for l in &tails {
                    assert!(der_86::witnessed_at(&src, &dst, &der_86::run(&der_86::receipt_step, &s, l), a, b));
                }
            }
        }
    }
}

#[test]
fn der_86_record_witnessed_at_iff() {
    let mut reached = false;
    for (src, dst) in src_dst() {
        for s in receipt_states() {
            let fresh = (0..2).all(|a| (0..2).all(|b| !der_86::witnessed_at(&src, &dst, &s, a, b)));
            if !fresh {
                continue;
            }
            for e in 0..2 {
                let after = der_86::receipt_step(&s, &LogEvent::Record(e));
                assert_eq!(
                    der_86::witnessed_at(&src, &dst, &after, src[e], dst[e]),
                    s.q[src[e]] != s.q[dst[e]]
                );
                reached = true;
            }
        }
    }
    assert!(reached);
}

#[test]
fn der_86_observable_now_ne_witnessed_at() {
    let (src, dst) = (der_86::src_u(), der_86::dst_u());
    let s0 = ReceiptState { receipts: vec![], q: vec![0, 0] };
    let s1 = der_86::run(&der_86::receipt_step, &s0, &[LogEvent::Record(0), LogEvent::Reread(vec![0, 1])]);
    assert!(der_86::observable_now(&src, &dst, &s1.to_log(), 0, 1));
    assert!(!der_86::witnessed_at(&src, &dst, &s1, 0, 1));
}

#[test]
fn der_86_witnessed_at_ne_observable_now() {
    let (src, dst) = (der_86::src_u(), der_86::dst_u());
    let s0 = ReceiptState { receipts: vec![], q: vec![0, 1] };
    let s1 = der_86::run(&der_86::receipt_step, &s0, &[LogEvent::Record(0), LogEvent::Reread(vec![0, 0])]);
    assert_eq!(s1.receipts, vec![Receipt { ev: 0, q: vec![0, 1] }]);
    assert!(der_86::witnessed_at(&src, &dst, &s1, 0, 1));
    assert!(!der_86::observable_now(&src, &dst, &s1.to_log(), 0, 1));
}

#[test]
fn der_86_mutation_wrong_variants_fail() {
    // Without the guard, a run does lose a current separation (the unguarded step is logStep).
    let (src, dst) = (der_86::src_u(), der_86::dst_u());
    let s = der_86::separated_state();
    let blind = [LogEvent::Reread(vec![0, 0])];
    assert!(!der_86::observable_now(&src, &dst, &der_86::run(&der_86::log_step, &s, &blind), 0, 1));
    let guarded = |t: &LogState, e: &LogEvent| der_86::guarded_step(&src, &dst, t, e);
    assert!(der_86::observable_now(&src, &dst, &der_86::run(&guarded, &s, &blind), 0, 1));
    // A readout with a loop in W is not witnessed even by the identity.
    assert!(!der_86::witnessed_by(&Rel::full(2), &der_86::id_readout(2)));
    // With three register values the triangle is witnessed, so "needs three" is sharp.
    assert!(der_86::witnessed_by(&der_86::tri(), &[0, 1, 2]));
    // The symmetric closure of Oriented is a readout apartness; Oriented itself is not.
    assert!(!der_86::readouts_presenting(&Rel::from_pairs(2, &[(0, 1), (1, 0)]), 2).is_empty());
    // A describe map that forgets nothing does admit a decoder.
    assert!(!der_86::decoders(&[0, 1], &[1, 0], 2, 2).is_empty());
    // A step that breaks the invariant breaks the run conclusion.
    let bad_step = |_s: &usize, _e: &usize| 0usize;
    let inv = [0usize, 1];
    assert_eq!(inv[der_86::run(&bad_step, &1, &[0usize])], 0);
}

// ---------------------------------------------------------------------------
// DER-87  fm/lean/Math/WitnessedDifference/IdentificationObstruction.lean
// ---------------------------------------------------------------------------

#[test]
fn der_87_image_loop_iff() {
    for r in rels(1, 3) {
        for m in 1..=3 {
            for q in maps(r.n(), m) {
                assert_eq!(r.image(&q, m).has_loop(), !der_87::merged_pairs(&r, &q).is_empty());
            }
        }
    }
}

#[test]
fn der_87_legal_image_iff() {
    for r in rels(1, 3) {
        for m in 1..=3 {
            for q in maps(r.n(), m) {
                let apart = r.pairs().iter().all(|&(x, y)| q[x] != q[y]);
                assert_eq!(r.image(&q, m).is_irrefl(), apart);
            }
        }
    }
}

#[test]
fn der_87_merge_self_left() {
    for n in 1..=5usize {
        for u in 0..n {
            for v in 0..n {
                assert_eq!(der_87::merge(u, v, u), u);
            }
        }
    }
}

#[test]
fn der_87_merge_self_right() {
    for n in 1..=5usize {
        for u in 0..n {
            for v in 0..n {
                assert_eq!(der_87::merge(u, v, v), u);
            }
        }
    }
}

#[test]
fn der_87_merge_eq_merge() {
    let n = 5usize;
    for u in 0..n {
        for v in 0..n {
            for x in 0..n {
                for y in (0..n).filter(|&y| y != x) {
                    if der_87::merge(u, v, x) == der_87::merge(u, v, y) {
                        assert!((x == u && y == v) || (x == v && y == u));
                    }
                }
            }
        }
    }
}

#[test]
fn der_87_identification_obstructed_iff() {
    // Every legal relation on 1..=4 points, every pair u, v.
    for r in rels(1, 4).iter().filter(|r| r.is_irrefl()) {
        for u in 0..r.n() {
            for v in 0..r.n() {
                assert_eq!(der_87::identification_obstructed(r, u, v), r.holds(u, v) || r.holds(v, u));
            }
        }
    }
}

#[test]
fn der_87_identification_legal_iff() {
    for r in rels(1, 4).iter().filter(|r| r.is_irrefl()) {
        for u in 0..r.n() {
            for v in 0..r.n() {
                let legal = r.image(&der_87::merge_table(r.n(), u, v), r.n()).is_irrefl();
                assert_eq!(legal, !r.holds(u, v) && !r.holds(v, u));
            }
        }
    }
}

#[test]
fn der_87_loop_survives_replacement() {
    for r in rels(1, 3) {
        for m in 1..=3 {
            for q in maps(r.n(), m) {
                for x in (0..r.n()).filter(|&x| r.holds(x, x)) {
                    assert!(r.image(&q, m).holds(q[x], q[x]));
                }
            }
        }
    }
}

#[test]
fn der_87_loop_survives_additions() {
    for n in 1..=3usize {
        let all: Vec<Rel> = Rel::all(n).collect();
        for r in all.iter().filter(|r| r.has_loop()) {
            for r2 in all.iter().filter(|r2| r.is_subset_of(r2)) {
                assert!((0..n).all(|x| !r.holds(x, x) || r2.holds(x, x)));
            }
        }
    }
}

#[test]
fn der_87_only_removal_restores() {
    for n in 1..=3usize {
        let all: Vec<Rel> = Rel::all(n).collect();
        for r in all.iter().filter(|r| r.has_loop()) {
            for r2 in all.iter().filter(|r2| r2.is_irrefl()) {
                // The loop itself is among the removed assertions.
                assert!(der_87::removed_pairs(r, r2).iter().any(|&(x, y)| x == y));
            }
        }
    }
}

#[test]
fn der_87_only_removal_restores_not_not() {
    // Contrapositive form on finite tables: nothing removed and R' legal gives R legal.
    for n in 1..=3usize {
        let all: Vec<Rel> = Rel::all(n).collect();
        for r2 in all.iter().filter(|r2| r2.is_irrefl()) {
            for r in all.iter().filter(|r| der_87::removed_pairs(r, r2).is_empty()) {
                assert!(r.is_irrefl());
            }
        }
    }
}

#[test]
fn der_87_fixture_a() {
    let r = der_87::table_a();
    assert!(r.is_irrefl());
    assert!(r.holds(0, 1));
    assert!(r.image(&der_87::merge_table(3, 0, 1), 3).holds(0, 0));
}

#[test]
fn der_87_fixture_b() {
    let r = der_87::table_b();
    assert!(r.is_irrefl());
    assert!(r.holds(0, 1) && r.holds(1, 2));
    assert!(!r.holds(0, 2) && !r.holds(2, 0));
    assert!(r.image(&der_87::merge_table(3, 0, 2), 3).is_irrefl());
}

#[test]
fn der_87_mutation_legality_hypothesis_is_used() {
    // Without legality the obstruction criterion fails: a loop elsewhere survives the merge
    // although neither u r v nor v r u is asserted.
    let r = Rel::from_pairs(3, &[(2, 2)]);
    assert!(der_87::identification_obstructed(&r, 0, 1));
    assert!(!r.holds(0, 1) && !r.holds(1, 0));
    // Merging the wrong pair in fixture A (0 and 2, not related) stays legal.
    assert!(!der_87::identification_obstructed(&der_87::table_a(), 0, 2));
    // Adding assertions never removes a loop, so a legal superset of a looped relation does not exist.
    let looped = Rel::from_pairs(2, &[(0, 0)]);
    assert!(Rel::all(2).filter(|r2| looped.is_subset_of(r2)).all(|r2| r2.has_loop()));
}

// ---------------------------------------------------------------------------
// DER-102  fm/lean/PointedInitiality.lean
// ---------------------------------------------------------------------------

/// Bound of the comparison class in the initiality checks: carriers of 1..=3 points.
const BOUND: usize = 3;

fn ptd_up_to(bound: usize) -> Vec<Ptd> {
    (1..=bound).flat_map(Ptd::all).collect()
}

#[test]
fn der_102_d2_initial() {
    // Every pointed witnessed relation on 1..=3 points: exactly one morphism, the canonical one.
    let d2 = der_102::d2();
    for t in ptd_up_to(BOUND) {
        assert_eq!(homs(&d2, &t), vec![der_102::d2_canonical_map(&t)]);
    }
    assert!(is_initial_up_to(&d2, BOUND));
}

#[test]
fn der_102_initial_unique() {
    for p in der_102::bounded_initial_objects(BOUND) {
        for t in ptd_up_to(BOUND) {
            assert_eq!(homs(&p, &t).len(), 1);
        }
    }
}

#[test]
fn der_102_initial_unique_endo() {
    for p in der_102::bounded_initial_objects(BOUND) {
        assert_eq!(homs(&p, &p), vec![identity(p.rel.n())]);
    }
}

#[test]
fn der_102_d2_unique_endo() {
    assert_eq!(homs(&der_102::d2(), &der_102::d2()), vec![identity(2)]);
}

#[test]
fn der_102_d2_map_not_injective_into_loop() {
    let hs = homs(&der_102::d2(), &der_102::loop_obj());
    assert_eq!(hs.len(), 1);
    assert!(!is_injective(&hs[0]));
}

#[test]
fn der_102_d2_map_injective() {
    // Every irreflexive target on 1..=4 points.
    let d2 = der_102::d2();
    for n in 1..=4 {
        for t in Ptd::all(n).iter().filter(|t| t.rel.is_irrefl()) {
            assert!(is_injective(&der_102::d2_canonical_map(t)));
            assert!(is_hom(&d2, t, &der_102::d2_canonical_map(t)));
        }
    }
}

#[test]
fn der_102_s2_no_hom_to_d2() {
    assert!(homs(&der_102::s2(), &der_102::d2()).is_empty());
}

#[test]
fn der_102_s2_not_initial() {
    assert!(!is_initial_up_to(&der_102::s2(), 2));
}

#[test]
fn der_102_wide_hom_a_ne_wide_hom_b() {
    for n in 0..=3 {
        let (a, b) = (der_102::wide_hom_a(n), der_102::wide_hom_b(n));
        let wide = der_102::wide_obj(n + 1);
        assert!(is_hom(&wide, &der_102::d2(), &a));
        assert!(is_hom(&wide, &der_102::d2(), &b));
        assert_ne!(a[2], b[2]);
    }
}

#[test]
fn der_102_larger_not_initial() {
    for n in 0..=3 {
        assert!(homs(&der_102::wide_obj(n + 1), &der_102::d2()).len() >= 2);
        assert!(!is_initial_up_to(&der_102::wide_obj(n + 1), 2));
    }
}

#[test]
fn der_102_wide_obj_succ_two_distinct() {
    for n in 0..=3 {
        let hs = homs(&der_102::wide_obj(n + 1), &der_102::d2());
        assert!(hs.contains(&der_102::wide_hom_a(n)) && hs.contains(&der_102::wide_hom_b(n)));
    }
}

#[test]
fn der_102_pointed_rigid() {
    assert_eq!(homs(&der_102::d2(), &der_102::d2()), vec![identity(2)]);
    assert_eq!(homs(&der_102::s2(), &der_102::s2()), vec![identity(2)]);
}

#[test]
fn der_102_swap_preserves_s2() {
    let swap = der_102::swap();
    let s2 = der_102::s2_rel();
    assert!(s2.pairs().iter().all(|&(x, y)| s2.holds(swap[x], swap[y])));
}

#[test]
fn der_102_swap_not_hom_s2() {
    assert!(!is_hom(&der_102::s2(), &der_102::s2(), &der_102::swap()));
}

#[test]
fn der_102_initial_carrier_bool() {
    // The objects on 1..=3 points with exactly one map into every such object:
    // two-point carriers, in bijection with Bool by the unique maps to and from d2.
    let d2 = der_102::d2();
    let initial = der_102::bounded_initial_objects(BOUND);
    assert_eq!(initial.len(), 2);
    for p in initial {
        let to_bool = homs(&p, &d2);
        let of_bool = homs(&d2, &p);
        assert_eq!((to_bool.len(), of_bool.len()), (1, 1));
        let (u, v) = (&to_bool[0], &of_bool[0]);
        assert!((0..p.rel.n()).all(|x| v[u[x]] == x));
        assert!((0..2).all(|y| u[v[y]] == y));
        assert_eq!((u[p.a], u[p.b]), (0, 1));
    }
}

#[test]
fn der_102_initial_to_bool_unique() {
    let d2 = der_102::d2();
    for p in der_102::bounded_initial_objects(BOUND) {
        assert_eq!(homs(&p, &d2).len(), 1);
    }
}

#[test]
fn der_102_initial_a_ne_b() {
    assert!(der_102::bounded_initial_objects(BOUND).iter().all(|p| p.a != p.b));
}

#[test]
fn der_102_initial_edge_iff() {
    for p in der_102::bounded_initial_objects(BOUND) {
        assert_eq!(p.rel, Rel::edge(p.rel.n(), p.a, p.b));
    }
}

#[test]
fn der_102_wide_obj_zero_initial() {
    assert!(is_initial_up_to(&der_102::wide_obj(0), BOUND));
}

#[test]
fn der_102_wide_obj_zero_morphisms_equal() {
    for t in ptd_up_to(BOUND) {
        assert!(homs(&der_102::wide_obj(0), &t).len() <= 1);
    }
}

#[test]
fn der_102_wide_obj_initial_iff() {
    for n in 0..=3 {
        assert_eq!(is_initial_up_to(&der_102::wide_obj(n), BOUND), n == 0);
    }
}

#[test]
fn der_102_wide_obj_irrefl() {
    for n in 0..=6 {
        assert!(der_102::wide_obj(n).rel.is_irrefl());
    }
}

#[test]
fn der_102_ptd_on_every_larger_carrier() {
    for n in 0..=6 {
        let p = der_102::wide_obj(n);
        assert_eq!(p.rel.n(), n + 2);
        assert!(p.rel.is_irrefl());
    }
}

#[test]
fn der_102_mutation_wrong_variants_fail() {
    // The symmetric candidate, the looped point and a three-point candidate are not initial.
    assert!(!is_initial_up_to(&der_102::s2(), BOUND));
    assert!(!is_initial_up_to(&der_102::loop_obj(), BOUND));
    assert!(!is_initial_up_to(&der_102::wide_obj(1), BOUND));
    // Without point preservation uniqueness fails: two edge-preserving maps d2 -> s2.
    let (d2, s2) = (der_102::d2_rel(), der_102::s2_rel());
    let edge_maps = maps(2, 2)
        .into_iter()
        .filter(|f| d2.pairs().iter().all(|&(x, y)| s2.holds(f[x], f[y])))
        .count();
    assert_eq!(edge_maps, 2);
    // The reversed pointing of the D2 relation is refused: its edge is not asserted.
    assert!(Ptd::new(der_102::d2_rel(), 1, 0).is_none());
    // The canonical map with the two points exchanged is not a morphism into d2.
    assert!(!is_hom(&der_102::d2(), &der_102::d2(), &[1, 0]));
}

// ---------------------------------------------------------------------------
// DER-331  fm/lean/Math/WitnessedDifference/PointingFloor.lean
// ---------------------------------------------------------------------------

use der_331::Quiver;

/// Quivers with at most two occurrences on 1..=3 vertices.
fn small_quivers() -> Vec<Quiver> {
    let mut out = Vec::new();
    for n_oc in 0..=2 {
        for n_v in 1..=3 {
            out.extend(Quiver::all(n_oc, n_v));
        }
    }
    out
}

/// Half-occurrence structures: 1..=4 halves, every partner map, every placing on 1..=3 vertices.
fn half_structures() -> Vec<(Vec<usize>, Vec<usize>, usize)> {
    let mut out = Vec::new();
    for h in 1..=4usize {
        for i in maps(h, h) {
            for n_v in 1..=3usize {
                for v in maps(h, n_v) {
                    out.push((i.clone(), v, n_v));
                }
            }
        }
    }
    out
}

#[test]
fn der_331_edge_holds() {
    for n in 1..=4usize {
        for a in 0..n {
            for b in 0..n {
                assert!(Rel::edge(n, a, b).holds(a, b));
            }
        }
    }
}

#[test]
fn der_331_edge_least() {
    for r in rels(1, 3) {
        for (a, b) in r.pairs() {
            assert!(Rel::edge(r.n(), a, b).is_subset_of(&r));
        }
    }
}

#[test]
fn der_331_edge_irrefl_iff() {
    for n in 1..=4usize {
        for a in 0..n {
            for b in 0..n {
                assert_eq!(Rel::edge(n, a, b).is_irrefl(), a != b);
            }
        }
    }
}

#[test]
fn der_331_edge_oneway_iff() {
    for n in 1..=4usize {
        for a in 0..n {
            for b in 0..n {
                assert_eq!(!Rel::edge(n, a, b).holds(b, a), a != b);
            }
        }
    }
}

#[test]
fn der_331_irrefl_iff_no_loop_map() {
    for r in rels(1, 3) {
        assert_eq!(r.is_irrefl(), der_331::loop_maps(&r).is_empty());
    }
}

#[test]
fn der_331_pointing_of_single_edge() {
    for r in rels(1, 3) {
        for a in 0..r.n() {
            for b in 0..r.n() {
                if der_331::is_single_edge(&r, a, b) {
                    assert!(r.pairs().iter().all(|&(a2, b2)| a2 == a && b2 == b));
                }
            }
        }
    }
}

#[test]
fn der_331_rebuild_a_iff() {
    for n in 1..=4usize {
        for a in 0..n {
            for b in 0..n {
                assert_eq!(der_331::reading_a(&der_331::rebuild(n, a, b)), a != b);
            }
        }
    }
}

#[test]
fn der_331_rebuild_oneway_iff() {
    for n in 1..=4usize {
        for a in 0..n {
            for b in 0..n {
                assert_eq!(der_331::one_way(&der_331::rebuild(n, a, b)), a != b);
            }
        }
    }
}

#[test]
fn der_331_o_loop_oneway() {
    assert!(der_331::one_way(&der_331::o_loop()));
}

#[test]
fn der_331_o_loop_not_a() {
    assert!(!der_331::reading_a(&der_331::o_loop()));
    assert!(der_331::loop_r().holds(1, 1));
}

#[test]
fn der_331_o_loop_d() {
    assert!(der_331::reading_d(&der_331::o_loop()));
}

#[test]
fn der_331_d2_no_back() {
    assert!(!der_331::d2r().holds(1, 0));
}

#[test]
fn der_331_d2_bare_oneway() {
    assert!(der_331::one_way(&der_331::d2_bare()));
}

#[test]
fn der_331_d2_bare_d() {
    assert!(der_331::reading_d(&der_331::d2_bare()));
    // D_iff_ne on every pointing of 1..=3 points.
    for n in 1..=3usize {
        for a in 0..n {
            for b in 0..n {
                assert_eq!(der_331::reading_d(&Ptd::raw(Rel::empty(n), a, b)), a != b);
            }
        }
    }
}

#[test]
fn der_331_k5_padoa() {
    let (o, d) = (der_331::o_loop(), der_331::d2_bare());
    assert!(der_331::reading_w(&o) && der_331::reading_d(&o) && der_331::one_way(&o) && !der_331::reading_a(&o));
    assert!(der_331::reading_w(&d) && der_331::reading_d(&d) && der_331::one_way(&d) && der_331::reading_a(&d));
    assert_eq!((o.rel.n(), o.a, o.b), (d.rel.n(), d.a, d.b));
}

#[test]
fn der_331_k5_padoa_off_diagonal() {
    let (l, d) = (der_331::loop_r(), der_331::d2r());
    for x in 0..2 {
        for y in (0..2).filter(|&y| y != x) {
            assert_eq!(l.holds(x, y), d.holds(x, y));
        }
    }
    assert_ne!(l, d);
}

#[test]
fn der_331_path_irrefl() {
    assert!(der_331::path_r().is_irrefl());
}

#[test]
fn der_331_path_no_edge_from_two() {
    assert!((0..3).all(|k| !der_331::path_r().holds(2, k)));
}

#[test]
fn der_331_path_no_edge_into_zero() {
    assert!((0..3).all(|k| !der_331::path_r().holds(k, 0)));
}

#[test]
fn der_331_k2_padoa() {
    let (p01, p12) = (der_331::path01(), der_331::path12());
    assert_eq!(p01.rel, p12.rel);
    assert!(p01.rel.is_irrefl());
    assert!(homs(&p01, &p12).is_empty());
    assert!(homs(&p12, &p01).is_empty());
}

#[test]
fn der_331_quiver_token() {
    for q in small_quivers() {
        let r = q.q_rel();
        assert!((0..q.n_oc()).all(|o| r.holds(q.s[o], q.t[o])));
    }
}

#[test]
fn der_331_quiver_irrefl_iff() {
    for q in small_quivers() {
        assert_eq!(q.q_rel().is_irrefl(), (0..q.n_oc()).all(|o| q.s[o] != q.t[o]));
    }
}

#[test]
fn der_331_own_ends_noloop() {
    for o in 0..8 {
        assert_ne!(der_331::end_s(o), der_331::end_t(o));
    }
}

#[test]
fn der_331_own_ends_bit_readout() {
    for n_oc in 0..=4 {
        let r = der_331::own_ends(n_oc).q_rel();
        assert!(r.pairs().iter().all(|&(x, y)| der_331::end_bit(x) != der_331::end_bit(y)));
    }
}

#[test]
fn der_331_own_ends_a_o() {
    // Occurrence sorts of 1..=4 tokens, every token.
    for n_oc in 1..=4 {
        for o in 0..n_oc {
            let s = der_331::own_ends_setting(n_oc, o);
            assert!(der_331::reading_a(&s) && der_331::one_way(&s));
        }
    }
}

#[test]
fn der_331_quiver_is_glued() {
    for q in small_quivers() {
        let unglued = der_331::own_ends(q.n_oc()).q_rel();
        assert_eq!(q.q_rel(), unglued.image(&q.glue(), q.n_v));
    }
}

#[test]
fn der_331_irrefl_iff_glue_separates() {
    for q in small_quivers() {
        let glue = q.glue();
        let separates = (0..q.n_oc()).all(|o| glue[der_331::end_s(o)] != glue[der_331::end_t(o)]);
        assert_eq!(q.q_rel().is_irrefl(), separates);
    }
}

#[test]
fn der_331_not_ne_self() {
    assert!((0..2usize).all(|u| 1 - u != u));
}

#[test]
fn der_331_deck_invol() {
    assert!((0..16).all(|p| der_331::deck(der_331::deck(p)) == p));
}

#[test]
fn der_331_deck_fixed_point_free() {
    assert!((0..16).all(|p| der_331::deck(p) != p));
    // deck keeps the occurrence and flips the end bit.
    assert!((0..16).all(|p| der_331::deck(p) / 2 == p / 2 && der_331::end_bit(der_331::deck(p)) != der_331::end_bit(p)));
}

#[test]
fn der_331_half_symm() {
    for (i, v, n_v) in half_structures().iter().filter(|(i, _, _)| der_331::is_involution(i)) {
        assert!(der_331::h_rel(i, v, *n_v).is_symmetric());
    }
}

#[test]
fn der_331_half_never_oneway() {
    for (i, v, n_v) in half_structures().iter().filter(|(i, _, _)| der_331::is_involution(i)) {
        assert!(der_331::one_way_pairs(&der_331::h_rel(i, v, *n_v)).is_empty());
    }
}

#[test]
fn der_331_half_irrefl_iff() {
    for (i, v, n_v) in half_structures() {
        let separated = (0..i.len()).all(|h| v[h] != v[i[h]]);
        assert_eq!(der_331::h_rel(&i, &v, n_v).is_irrefl(), separated);
    }
}

#[test]
fn der_331_half_self_irrefl_iff() {
    for h in 1..=4usize {
        for i in maps(h, h) {
            assert_eq!(der_331::h_rel(&i, &identity(h), h).is_irrefl(), der_331::is_fixed_point_free(&i));
        }
    }
}

#[test]
fn der_331_half_a() {
    // Fixed-point-free partner maps that are not involutions are included.
    let mut non_involution_seen = false;
    for h in 1..=4usize {
        for i in maps(h, h).iter().filter(|i| der_331::is_fixed_point_free(i)) {
            non_involution_seen |= !der_331::is_involution(i);
            for token in 0..h {
                assert!(der_331::reading_a(&der_331::half_setting(i, token)));
            }
        }
    }
    assert!(non_involution_seen);
}

#[test]
fn der_331_half_law_allows_reflexive() {
    for h in 1..=4usize {
        let id = identity(h);
        assert!(der_331::is_involution(&id));
        assert!((0..h).all(|x| der_331::h_rel(&id, &id, h).holds(x, x)));
    }
}

#[test]
fn der_331_half_of_quiver() {
    for q in small_quivers() {
        let half = der_331::h_rel(&der_331::deck_table(q.n_oc()), &q.glue(), q.n_v);
        assert_eq!(half, q.q_rel().union(&q.q_rel().converse()));
    }
}

#[test]
fn der_331_quiver_reverse_iff() {
    for q in small_quivers() {
        assert_eq!(q.reverse().q_rel(), q.q_rel().converse());
    }
}

#[test]
fn der_331_half_reverse_iff() {
    for q in small_quivers() {
        let deck = der_331::deck_table(q.n_oc());
        let rev = q.reverse();
        assert_eq!(der_331::h_rel(&deck, &q.glue(), q.n_v), der_331::h_rel(&deck, &rev.glue(), rev.n_v));
    }
}

#[test]
fn der_331_fwd_rev_quiver_differ() {
    let fwd = der_331::fwd();
    assert!(fwd.q_rel().holds(0, 1));
    assert!(!fwd.reverse().q_rel().holds(0, 1));
}

#[test]
fn der_331_direction_not_recovered() {
    let fwd = der_331::fwd();
    let rev = fwd.reverse();
    let deck = der_331::deck_table(1);
    assert_eq!(der_331::h_rel(&deck, &fwd.glue(), 2), der_331::h_rel(&deck, &rev.glue(), 2));
    assert_ne!(fwd.q_rel(), rev.q_rel());
}

#[test]
fn der_331_mutation_wrong_variants_fail() {
    // Supplying the pair twice (a = b) gives neither reading A nor one-way-ness.
    assert!(!der_331::reading_a(&der_331::rebuild(2, 0, 0)));
    assert!(!der_331::one_way(&der_331::rebuild(2, 0, 0)));
    // One-way-ness does not give reading A: oLoop.
    assert!(der_331::one_way(&der_331::o_loop()) && !der_331::reading_a(&der_331::o_loop()));
    // With shared ends (source and target glued) the quiver relation has a loop.
    let glued = Quiver { n_v: 1, s: vec![0], t: vec![0] };
    assert!(glued.q_rel().has_loop());
    // A partner map that is not an involution can leave a one-way pair.
    let not_involution = vec![1, 2, 2];
    assert!(!der_331::is_involution(&not_involution));
    assert!(!der_331::one_way_pairs(&der_331::h_rel(&not_involution, &identity(3), 3)).is_empty());
    // A partner map with a fixed point gives a loop, so reading A fails.
    assert!(!der_331::reading_a(&der_331::half_setting(&[0, 0], 0)));
    // Pointing both paths at the same edge does give a morphism (the identity).
    assert!(!homs(&der_331::path01(), &der_331::path01()).is_empty());
    // A relation larger than the edge is not below every relation containing the pair.
    assert!(!Rel::full(2).is_subset_of(&Rel::edge(2, 0, 1)));
}

// ---------------------------------------------------------------------------
// DER-335  fm/lean/Math/WitnessedDifference/MorphismClasses.lean
// ---------------------------------------------------------------------------

use der_335::{MClass, Pointed};

/// Every candidate triple on `Bool`, asserted pair or not (64 triples).
fn all_candidate_triples() -> Vec<Pointed> {
    let mut out = Vec::new();
    for r in Rel::all(2) {
        for a in 0..2 {
            for b in 0..2 {
                out.push(Pointed { r, a, b });
            }
        }
    }
    out
}

/// Every triple `(r, a, b)` on 1..=3 points, asserted pair or not.
fn all_object_triples() -> Vec<Pointed> {
    let mut out = Vec::new();
    for r in rels(1, 3) {
        for a in 0..r.n() {
            for b in 0..r.n() {
                out.push(Pointed { r, a, b });
            }
        }
    }
    out
}

fn asserted_objects() -> Vec<Pointed> {
    (1..=BOUND).flat_map(der_335::objects).collect()
}

#[test]
fn der_335_not_both() {
    assert!((0..2usize).all(|b| !(b == 0 && b == 1)));
}

#[test]
fn der_335_injective_of_ne() {
    for m in 1..=4 {
        for f in maps(2, m) {
            if f[0] != f[1] {
                assert!(is_injective(&f));
            }
        }
    }
}

#[test]
fn der_335_d2_witness() {
    assert!(der_335::d2().r.holds(0, 1));
}

#[test]
fn der_335_d2_irrefl() {
    assert!(der_335::d2().r.is_irrefl());
}

#[test]
fn der_335_s2_irrefl() {
    assert!(der_335::s2().r.is_irrefl());
}

#[test]
fn der_335_irrefl_witness_ne() {
    for r in rels(1, 3).iter().filter(|r| r.is_irrefl()) {
        assert!(r.pairs().iter().all(|&(a, b)| a != b));
    }
}

#[test]
fn der_335_two_element_pointed_map_unique() {
    // Every candidate pointed at two distinct points, every pair of points of 1..=3 points.
    for c in all_candidate_triples().iter().filter(|c| c.a != c.b) {
        for o in all_object_triples() {
            assert_eq!(der_335::class_maps(&der_335::CLASS_P, c, &o).len(), 1);
        }
    }
}

#[test]
fn der_335_d2_initial_p_e() {
    for o in asserted_objects() {
        assert_eq!(der_335::class_maps(&der_335::CLASS_PE, &der_335::d2(), &o), vec![vec![o.a, o.b]]);
    }
}

#[test]
fn der_335_full2_initial_p_ne() {
    // The asserted pair of the object is not used: every triple.
    for o in all_object_triples() {
        assert_eq!(der_335::class_maps(&der_335::CLASS_PNE, &der_335::full2(), &o).len(), 1);
    }
}

#[test]
fn der_335_no_injection_into_point() {
    assert!(Rel::full(1).holds(0, 0));
    assert!(maps(2, 1).iter().all(|f| !is_injective(f)));
}

#[test]
fn der_335_no_surjection_onto_three() {
    assert!(Rel::full(3).holds(0, 0));
    assert!(maps(2, 3).iter().all(|f| !der_335::is_surjective(f, 3)));
}

#[test]
fn der_335_two_copies_not_unique() {
    let (f1, f2) = der_335::copy_inclusions();
    for c in der_335::candidates() {
        let d = der_335::doubled(&c.r);
        assert!(d.holds(c.a, c.b));
        assert_ne!(f1, f2);
        for f in [&f1, &f2] {
            assert!(der_335::preserves_edges(f, &c.r, &d));
            assert!(der_335::preserves_non_edges(f, &c.r, &d));
        }
    }
}

#[test]
fn der_335_diagonal_candidate_not_pointed_into_d2() {
    for c in all_candidate_triples().iter().filter(|c| c.a == c.b) {
        assert!(maps(2, 2).iter().all(|f| !der_335::preserves_points(f, c, &der_335::d2())));
    }
}

#[test]
fn der_335_extra_edge_not_into_d2() {
    for c in all_candidate_triples().iter().filter(|c| c.a != c.b) {
        if c.r.pairs().iter().any(|&p| p != (c.a, c.b)) {
            assert!(der_335::class_maps(&der_335::CLASS_PE, c, &der_335::d2()).is_empty());
        }
    }
}

#[test]
fn der_335_non_edge_not_into_point() {
    for r0 in Rel::all(2).filter(|r0| *r0 != Rel::full(2)) {
        assert!(maps(2, 1).iter().all(|f| !der_335::preserves_non_edges(f, &r0, &Rel::full(1))));
    }
}

#[test]
fn der_335_pointed_map_injective_of_irrefl() {
    for c in all_candidate_triples().iter().filter(|c| c.a != c.b) {
        for o in asserted_objects().iter().filter(|o| o.r.is_irrefl()) {
            for f in maps(2, o.r.n()).iter().filter(|f| der_335::preserves_points(f, c, o)) {
                assert!(is_injective(f));
            }
        }
    }
}

#[test]
fn der_335_two_element_initial_p_i_irrefl() {
    for c in all_candidate_triples().iter().filter(|c| c.a != c.b) {
        for o in asserted_objects().iter().filter(|o| o.r.is_irrefl()) {
            assert_eq!(der_335::class_maps(&der_335::CLASS_PI, c, o).len(), 1);
        }
    }
}

#[test]
fn der_335_d2_initial_p_e_i_irrefl() {
    for o in asserted_objects().iter().filter(|o| o.r.is_irrefl()) {
        assert_eq!(der_335::class_maps(&der_335::CLASS_PEI, &der_335::d2(), o).len(), 1);
    }
}

#[test]
fn der_335_s2_initial_p_ne_irrefl() {
    // The asserted pair of the object is not used: every irreflexive triple.
    for o in all_object_triples().iter().filter(|o| o.r.is_irrefl()) {
        assert_eq!(der_335::class_maps(&der_335::CLASS_PNE, &der_335::s2(), o).len(), 1);
    }
}

#[test]
fn der_335_s2_initial_p_ne_i_irrefl() {
    for o in asserted_objects().iter().filter(|o| o.r.is_irrefl()) {
        assert_eq!(der_335::class_maps(&der_335::CLASS_PNEI, &der_335::s2(), o).len(), 1);
    }
}

#[test]
fn der_335_s2_not_p_e_into_d2() {
    assert!(der_335::class_maps(&der_335::CLASS_PE, &der_335::s2(), &der_335::d2()).is_empty());
}

#[test]
fn der_335_d2_not_p_ne_into_s2() {
    assert!(der_335::class_maps(&der_335::CLASS_PNE, &der_335::d2(), &der_335::s2()).is_empty());
}

#[test]
fn der_335_no_surjection_onto_three_irrefl() {
    let chain = der_335::three_chain();
    assert!(chain.is_irrefl() && chain.holds(0, 1));
    assert!(maps(2, 3).iter().all(|f| !der_335::is_surjective(f, 3)));
}

#[test]
fn der_335_two_irrefl_copies_not_unique() {
    let (f1, f2) = der_335::copy_inclusions();
    for c in der_335::candidates().iter().filter(|c| c.r.is_irrefl()) {
        let d = der_335::doubled(&c.r);
        assert!(d.is_irrefl() && d.holds(c.a, c.b));
        for f in [&f1, &f2] {
            assert!(der_335::preserves_edges(f, &c.r, &d));
            assert!(der_335::preserves_non_edges(f, &c.r, &d));
            assert!(is_injective(f));
        }
    }
}

#[test]
fn der_335_initial_p_iff() {
    for c in all_candidate_triples() {
        assert_eq!(der_335::initial_primary_up_to(&der_335::CLASS_P, &c, BOUND), c.a != c.b);
    }
}

#[test]
fn der_335_initial_p_e_iff() {
    for c in all_candidate_triples() {
        let rhs = c.a != c.b && c.r.pairs().iter().all(|&p| p == (c.a, c.b));
        assert_eq!(der_335::initial_primary_up_to(&der_335::CLASS_PE, &c, BOUND), rhs);
    }
}

#[test]
fn der_335_initial_p_ne_iff() {
    for c in all_candidate_triples() {
        let rhs = c.a != c.b && c.r == Rel::full(2);
        assert_eq!(der_335::initial_primary_up_to(&der_335::CLASS_PNE, &c, BOUND), rhs);
    }
}

#[test]
fn der_335_not_initial_p_e_ne() {
    for c in all_candidate_triples() {
        assert!(!der_335::initial_primary_up_to(&der_335::CLASS_PENE, &c, BOUND));
    }
}

#[test]
fn der_335_admits_primary_iff() {
    // All 32 classes, all 32 candidates, objects on 1..=3 points.
    for class in MClass::all() {
        let admits = !der_335::primary_initial_candidates(&class, BOUND).is_empty();
        assert_eq!(admits, class.primary_formula(), "{class:?}");
    }
}

#[test]
fn der_335_admits_primary_exactly() {
    let admitting: Vec<MClass> = MClass::all()
        .into_iter()
        .filter(|c| !der_335::primary_initial_candidates(c, BOUND).is_empty())
        .collect();
    assert_eq!(admitting.len(), 3);
    for class in [der_335::CLASS_P, der_335::CLASS_PE, der_335::CLASS_PNE] {
        assert!(admitting.contains(&class));
    }
    // Initial cells per class, as in the per-class statements: 16, 2 and 2.
    assert_eq!(der_335::primary_initial_candidates(&der_335::CLASS_P, BOUND).len(), 16);
    assert_eq!(der_335::primary_initial_candidates(&der_335::CLASS_PE, BOUND).len(), 2);
    assert_eq!(der_335::primary_initial_candidates(&der_335::CLASS_PNE, BOUND).len(), 2);
}

#[test]
fn der_335_admits_secondary_iff() {
    for class in MClass::all() {
        let admits = !der_335::secondary_initial_candidates(&class, BOUND).is_empty();
        assert_eq!(admits, class.secondary_formula(), "{class:?}");
    }
}

#[test]
fn der_335_admits_secondary_exactly() {
    let admitting: Vec<MClass> = MClass::all()
        .into_iter()
        .filter(|c| !der_335::secondary_initial_candidates(c, BOUND).is_empty())
        .collect();
    assert_eq!(admitting.len(), 6);
    for class in [
        der_335::CLASS_P,
        der_335::CLASS_PE,
        der_335::CLASS_PNE,
        der_335::CLASS_PI,
        der_335::CLASS_PEI,
        der_335::CLASS_PNEI,
    ] {
        assert!(admitting.contains(&class));
    }
}

#[test]
fn der_335_d2_initial_iff_p_e_cell() {
    // The {P,E} maps out of D2 are the morphisms out of d2 of DER-102, object by object.
    let d2_ptd = der_102::d2();
    for o in asserted_objects() {
        let t = Ptd::new(o.r, o.a, o.b).expect("asserted");
        assert_eq!(der_335::class_maps(&der_335::CLASS_PE, &der_335::d2(), &o), homs(&d2_ptd, &t));
    }
}

#[test]
fn der_335_s2_no_hom_iff_p_e_cell() {
    assert_eq!(
        homs(&der_102::s2(), &der_102::d2()).is_empty(),
        der_335::class_maps(&der_335::CLASS_PE, &der_335::s2(), &der_335::d2()).is_empty()
    );
    assert_eq!(
        homs(&der_102::s2(), &der_102::d2()),
        der_335::class_maps(&der_335::CLASS_PE, &der_335::s2(), &der_335::d2())
    );
}

#[test]
fn der_335_mutation_wrong_variants_fail() {
    // A formula without "not (E and NE)" would admit {P,E,NE}; the computation refuses it.
    let wrong = |c: &MClass| c.p && !c.i && !c.s;
    assert!(wrong(&der_335::CLASS_PENE));
    assert!(der_335::primary_initial_candidates(&der_335::CLASS_PENE, BOUND).is_empty());
    // A formula without "not I" would admit {P,I} over the primary class; the looped point refuses it.
    assert!(der_335::primary_initial_candidates(&der_335::CLASS_PI, BOUND).is_empty());
    assert!(!der_335::secondary_initial_candidates(&der_335::CLASS_PI, BOUND).is_empty());
    // The wrong candidate for a cell: S2 is not initial for {P,E}, D2 is not for {P,NE}.
    assert!(!der_335::initial_primary_up_to(&der_335::CLASS_PE, &der_335::s2(), BOUND));
    assert!(!der_335::initial_primary_up_to(&der_335::CLASS_PNE, &der_335::d2(), BOUND));
    // Without P uniqueness fails already on the two copies.
    let no_p = MClass { p: false, e: true, ne: true, i: true, s: false };
    let c = der_335::d2();
    let o = Pointed { r: der_335::doubled(&c.r), a: 0, b: 1 };
    assert!(der_335::class_maps(&no_p, &c, &o).len() >= 2);
    // The empty class has four maps into any two-point object.
    let empty = MClass { p: false, e: false, ne: false, i: false, s: false };
    assert_eq!(der_335::class_maps(&empty, &c, &der_335::d2()).len(), 4);
}

// ---------------------------------------------------------------------------
// DER-333  fm/lean/WitnessedDifference/Beginning.lean
// ---------------------------------------------------------------------------

/// Injective maps from `n` points into `m` points.
fn injections(n: usize, m: usize) -> Vec<Vec<usize>> {
    maps(n, m).into_iter().filter(|j| is_injective(j)).collect()
}

#[test]
fn der_333_related_are_ends() {
    for q in small_quivers() {
        for (x, y) in q.q_rel().pairs() {
            assert!(der_333::is_end(&q, x) && der_333::is_end(&q, y));
        }
    }
}

#[test]
fn der_333_unoccupied_unrelated() {
    for q in small_quivers() {
        let r = q.q_rel();
        for v in (0..q.n_v).filter(|&v| !der_333::is_end(&q, v)) {
            assert!((0..q.n_v).all(|y| !r.holds(v, y) && !r.holds(y, v)));
        }
    }
}

#[test]
fn der_333_is_end_iff_glue() {
    for q in small_quivers() {
        let glue = q.glue();
        for v in 0..q.n_v {
            assert_eq!(der_333::is_end(&q, v), glue.contains(&v));
        }
    }
}

#[test]
fn der_333_supported_iff_glue_onto() {
    for q in small_quivers() {
        let glue = q.glue();
        assert_eq!(der_333::supported(&q), (0..q.n_v).all(|v| glue.contains(&v)));
    }
}

#[test]
fn der_333_of_ends_injective() {
    // Distinct classes of ends are sent to distinct places, and the classes partition the ends.
    for q in small_quivers() {
        let classes = der_333::glue_classes(&q);
        for i in 0..classes.len() {
            for j in 0..i {
                assert_ne!(classes[i].0, classes[j].0);
            }
        }
        let members: usize = classes.iter().map(|(_, c)| c.len()).sum();
        assert_eq!(members, 2 * q.n_oc());
        let glue = q.glue();
        assert!(classes.iter().all(|(v, c)| c.iter().all(|&p| glue[p] == *v)));
    }
}

#[test]
fn der_333_of_ends_onto_iff_supported() {
    for q in small_quivers() {
        let places: Vec<usize> = der_333::glue_classes(&q).iter().map(|(v, _)| *v).collect();
        assert_eq!((0..q.n_v).all(|v| places.contains(&v)), der_333::supported(&q));
    }
}

#[test]
fn der_333_support_can_fail() {
    let q = der_333::option_bool_quiver();
    assert!(!der_333::supported(&q));
    assert!(!der_333::is_end(&q, 0));
}

#[test]
fn der_333_rehouse_rel() {
    for q in small_quivers() {
        for m in q.n_v..=4 {
            for j in injections(q.n_v, m) {
                let (r, r2) = (q.q_rel(), der_333::rehouse(&q, &j, m).q_rel());
                for x in 0..q.n_v {
                    for y in 0..q.n_v {
                        assert_eq!(r2.holds(j[x], j[y]), r.holds(x, y));
                    }
                }
            }
        }
    }
}

#[test]
fn der_333_rehouse_outside() {
    // No injectivity needed: every map j.
    for q in small_quivers() {
        for m in 1..=4 {
            for j in maps(q.n_v, m) {
                let housed = der_333::rehouse(&q, &j, m);
                for v2 in (0..m).filter(|v2| !j.contains(v2)) {
                    assert!(!der_333::is_end(&housed, v2));
                }
            }
        }
    }
}

#[test]
fn der_333_rehouse_irrefl() {
    for q in small_quivers() {
        for m in q.n_v..=4 {
            for j in injections(q.n_v, m) {
                assert_eq!(der_333::rehouse(&q, &j, m).q_rel().is_irrefl(), q.q_rel().is_irrefl());
            }
        }
    }
}

#[test]
fn der_333_merge_makes_loop() {
    for q in small_quivers() {
        for m in 1..=3 {
            for j in maps(q.n_v, m) {
                let r2 = der_333::rehouse(&q, &j, m).q_rel();
                for o in (0..q.n_oc()).filter(|&o| j[q.s[o]] == j[q.t[o]]) {
                    assert!(r2.holds(j[q.s[o]], j[q.s[o]]));
                }
            }
        }
    }
}

#[test]
fn der_333_collapse_not_rehousing() {
    let one = der_331::own_ends(1);
    assert!(one.q_rel().is_irrefl());
    assert!(!is_injective(&der_333::collapse()));
    assert!(der_333::rehouse(&one, &der_333::collapse(), 1).q_rel().has_loop());
}

#[test]
fn der_333_rehouse_supported_iff() {
    for q in small_quivers() {
        for m in q.n_v..=4 {
            for j in injections(q.n_v, m) {
                let onto = (0..m).all(|v2| j.contains(&v2));
                assert_eq!(der_333::supported(&der_333::rehouse(&q, &j, m)), der_333::supported(&q) && onto);
            }
        }
    }
}

#[test]
fn der_333_own_ends_glue_id() {
    for n_oc in 0..=4 {
        assert_eq!(der_331::own_ends(n_oc).glue(), identity(2 * n_oc));
    }
}

#[test]
fn der_333_own_ends_supported() {
    for n_oc in 0..=4 {
        assert!(der_333::supported(&der_331::own_ends(n_oc)));
    }
}

#[test]
fn der_333_own_ends_asymm() {
    for n_oc in 0..=4 {
        assert!(der_331::own_ends(n_oc).q_rel().is_asymmetric());
    }
}

#[test]
fn der_333_one_occ_initial() {
    let one = der_333::one_occ();
    for t in ptd_up_to(BOUND) {
        assert_eq!(homs(&one, &t), vec![vec![t.a, t.b]]);
    }
    assert!(is_initial_up_to(&one, BOUND));
}

#[test]
fn der_333_one_occ_ne() {
    assert_ne!(der_333::one_occ().a, der_333::one_occ().b);
}

#[test]
fn der_333_one_occ_edge_iff() {
    let one = der_333::one_occ();
    assert_eq!(one.rel, Rel::edge(2, one.a, one.b));
}

#[test]
fn der_333_one_occ_iso_d2() {
    let (one, d2) = (der_333::one_occ(), der_102::d2());
    let (f, g) = (homs(&one, &d2), homs(&d2, &one));
    assert_eq!((f.len(), g.len()), (1, 1));
    assert!((0..2).all(|x| g[0][f[0][x]] == x && f[0][g[0][x]] == x));
}

#[test]
fn der_333_two_occ_a_ne_two_occ_b() {
    let (two, s2) = (der_333::two_occ(), der_102::s2());
    let (a, b) = (der_333::two_occ_a(), der_333::two_occ_b());
    assert!(is_hom(&two, &s2, &a) && is_hom(&two, &s2, &b));
    // They differ at (true, false), encoded 2.
    assert_ne!(a[2], b[2]);
}

#[test]
fn der_333_two_occ_not_initial() {
    assert!(homs(&der_333::two_occ(), &der_102::s2()).len() >= 2);
    assert!(!is_initial_up_to(&der_333::two_occ(), 2));
}

#[test]
fn der_333_not_forced_of_model() {
    // One model of the bill where the fact fails refutes the bounded forcing, for every pair of
    // the three predicates of this module.
    let preds: [&dyn Fn(&Ptd) -> bool; 3] = [&der_333::beginning_bill, &der_333::has_third, &der_333::has_second_edge];
    for bill in preds {
        for fact in preds {
            let has_model = ptd_up_to(BOUND).iter().any(|m| bill(m) && !fact(m));
            if has_model {
                assert!(!der_333::forced_up_to(bill, fact, BOUND));
            }
        }
    }
}

#[test]
fn der_333_one_occ_bill() {
    assert!(der_333::beginning_bill(&der_333::one_occ()));
}

#[test]
fn der_333_one_occ_no_third() {
    assert!(!der_333::has_third(&der_333::one_occ()));
}

#[test]
fn der_333_one_occ_no_second_edge() {
    assert!(!der_333::has_second_edge(&der_333::one_occ()));
}

#[test]
fn der_333_third_not_forced() {
    assert!(!der_333::forced_up_to(&der_333::beginning_bill, &der_333::has_third, 2));
}

#[test]
fn der_333_second_edge_not_forced() {
    assert!(!der_333::forced_up_to(&der_333::beginning_bill, &der_333::has_second_edge, 2));
}

#[test]
fn der_333_bill_leaves_open() {
    let s2 = der_102::s2();
    assert!(der_333::beginning_bill(&s2) && der_333::has_second_edge(&s2));
    let wide = der_102::wide_obj(1);
    assert!(der_333::beginning_bill(&wide) && der_333::has_third(&wide));
}

#[test]
fn der_333_ne_forced() {
    // Every model of the bill on 1..=4 points.
    assert!(der_333::forced_up_to(&der_333::beginning_bill, &|p: &Ptd| p.a != p.b, 4));
}

#[test]
fn der_333_beginning_embeds() {
    let one = der_333::one_occ();
    for n in 1..=4 {
        for t in Ptd::all(n).iter().filter(|t| der_333::beginning_bill(t)) {
            assert!(is_hom(&one, t, &[t.a, t.b]));
            assert!(is_injective(&[t.a, t.b]));
        }
    }
    for t in ptd_up_to(BOUND).iter().filter(|t| der_333::beginning_bill(t)) {
        assert!(homs(&one, t).iter().all(|h| is_injective(h)));
    }
}

/// Counts on `n` states with values 0, 1, 2.
fn counts(n: usize) -> Vec<Vec<u64>> {
    maps(n, 3).into_iter().map(|m| m.into_iter().map(|v| v as u64).collect()).collect()
}

#[test]
fn der_333_step_oneway() {
    let mut reached = false;
    for step in rels(1, 3) {
        for mu in counts(step.n()) {
            if der_333::raises(&step, &mu, true) {
                assert!(step.is_irrefl() && step.is_asymmetric());
                reached |= !step.pairs().is_empty();
            }
        }
    }
    assert!(reached);
}

#[test]
fn der_333_step_carries_beginning() {
    let one = der_333::one_occ();
    for step in rels(1, 3) {
        for mu in counts(step.n()) {
            if !der_333::raises(&step, &mu, true) {
                continue;
            }
            for (s, s2) in step.pairs() {
                let t = Ptd::new(step, s, s2).expect("the step is asserted");
                assert!(der_333::beginning_bill(&t));
                assert!(homs(&one, &t).iter().all(|k| is_injective(k)));
            }
        }
    }
}

#[test]
fn der_333_succ_step_raises() {
    // Window 0..=200 of Nat.
    for x in 0..=200u64 {
        for y in 0..=201u64 {
            if der_333::succ_step(x, y) {
                assert!(x < y);
            }
        }
    }
}

#[test]
fn der_333_loop_step_not_oneway() {
    let step = der_333::loop_step();
    assert!(der_333::raises(&step, &[0], false));
    assert!(step.has_loop());
}

#[test]
fn der_333_mutation_wrong_variants_fail() {
    // With "<=" for "<" the looping step passes the hypothesis and has a loop; with "<" it is refused.
    assert!(!der_333::raises(&der_333::loop_step(), &[0], true));
    // Without irreflexivity in the bill, a != b is not forced: the looped point is a model.
    assert!(!der_333::forced_up_to(&|_p: &Ptd| true, &|p: &Ptd| p.a != p.b, 1));
    // A third place is not excluded either, so "no third place" is not forced.
    assert!(!der_333::forced_up_to(&der_333::beginning_bill, &|p: &Ptd| !der_333::has_third(p), BOUND));
    // A non-injective re-housing changes irreflexivity (collapse), so injectivity is used.
    let one = der_331::own_ends(1);
    assert_ne!(
        der_333::rehouse(&one, &der_333::collapse(), 1).q_rel().is_irrefl(),
        one.q_rel().is_irrefl()
    );
    // Two occurrences are not the beginning: uniqueness fails.
    assert!(!is_initial_up_to(&der_333::two_occ(), BOUND));
    // A map that sends both ends of the first occurrence of twoOcc to one point is not a morphism into s2.
    assert!(!is_hom(&der_333::two_occ(), &der_102::s2(), &[0, 0, 0, 1]));
}
