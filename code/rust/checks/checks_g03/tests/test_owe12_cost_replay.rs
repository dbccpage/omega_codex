//! OWE-12: admission and retention cost replay (finite model comparisons).
//!
//! 1. Budget-compensated trace commutation between the represented world and the priced
//!    full world: zero-cost baseline, uncompensated costs diverge, compensated costs commute
//!    on all traces up to length 4 over a six-event menu, staged traces, and the
//!    single-ledger boundary on interleaved traces.
//! 2. Multi-locus view boundaries.
//! 3. Four guard discrepancies between the simplified HWorld and the represented world.
//! 4. Dual-ledger and four-pool multi-ledger cost separation, and replenishment.
//! 5. The Lean receipt of AdmissionReplay lists the theorems these sweeps are named after.
//!
//! Narrowest reading: linear budget compensation gives exact commutation on canonical
//! staged schedules and non-depleted prefixes. Interleaved traces expose a single-ledger
//! cross-subsidy boundary, which is why OWE-12 stays OWED. The models are in
//! `checks_g03::owe12`; that they match the Lean definitions is by reading, not checked here.
//!
//! Against the Python original: the randomized sweeps use a SplitMix64 generator, not
//! CPython's, so they visit different traces of the same shapes and counts. The test that
//! executed five Python audit scripts with a mutated assertion is not carried (it needs a
//! Python interpreter).

use checks_g03::owe12::*;
use checks_g03::pyjson::J;
use checks_g03::source::Source;
use checks_g03::textscan::find_phrase;

fn admit(t: i64) -> Ev {
    Ev::AdmitTok(t)
}
fn require(i: usize, j: usize) -> Ev {
    Ev::Require(i, j)
}
fn add_view(v: &[usize]) -> Ev {
    Ev::AddView(v.to_vec())
}
fn mark(v: &[usize], p: usize) -> Ev {
    Ev::Mark(v.to_vec(), p)
}
fn refuse(i: usize, j: usize) -> Ev {
    Ev::Refuse(i, j)
}

fn event_menu() -> Vec<Ev> {
    vec![admit(0), admit(1), require(0, 1), add_view(&[0]), mark(&[0], 1), refuse(0, 1)]
}

/// All traces of exactly `len` events from `menu`, the last position varying fastest.
fn traces(menu: &[Ev], len: usize) -> Vec<Vec<Ev>> {
    let mut out = vec![Vec::new()];
    for _ in 0..len {
        out = out.into_iter().flat_map(|t| menu.iter().map(move |e| [t.clone(), vec![e.clone()]].concat())).collect();
    }
    out
}

fn traces_up_to(menu: &[Ev], max_len: usize) -> Vec<Vec<Ev>> {
    (1..=max_len).flat_map(|len| traces(menu, len)).collect()
}

fn views(vs: &[&[usize]]) -> Vec<View> {
    vs.iter().map(|v| v.to_vec()).collect()
}

fn multi_for(b0: i64, costs: Costs, trace: &[Ev]) -> MultiWorld {
    MultiWorld::empty(compute_multi_ledger_budgets(b0, costs, trace, None))
}

fn dual_for(b0: i64, costs: Costs, trace: &[Ev]) -> DualWorld {
    let (aux, ev) = compute_dual_ledger_budgets(b0, costs, trace, None);
    DualWorld::empty(aux, ev)
}

fn single_for(b0: i64, costs: Costs, trace: &[Ev]) -> FullWorld {
    FullWorld::empty(compute_compensated_budget(b0, costs, trace, None))
}

// ---------------------------------------------------------------------------
// Arithmetic behind the DER-56 statements
// ---------------------------------------------------------------------------

/// Integer sweep of the cancellation aux + cEv nEv <= b + aux <-> cEv nEv <= b over 720,000
/// tuples. This exercises machine arithmetic on the formula of
/// positive_cost_budget_compensation_iff; it is not a check of the Lean theorem.
#[test]
fn budget_compensation_cancellation_arithmetic() {
    let mut total = 0u32;
    for b in 0..6i64 {
        for c_sup in 0..4 {
            for c_adm in 0..4 {
                for c_ret in 0..4 {
                    for c_ev in 1..4 {
                        for n in 0..625i64 {
                            let (n_sup, n_adm, n_ret, n_ev) = (n / 125, n / 25 % 5, n / 5 % 5, n % 5);
                            total += 1;
                            let aux = c_sup * n_sup + c_adm * n_adm + c_ret * n_ret;
                            assert_eq!(aux + c_ev * n_ev <= b + aux, c_ev * n_ev <= b);
                        }
                    }
                }
            }
        }
    }
    assert_eq!(total, 720_000);
}

// The Python suite also "verified" multi_locus_view_bounded_iff_all_singleton_loci by
// comparing all(p < n for p in v) with the same expression written through one-element
// lists. Both sides are one computation, so that test is not carried.

// ---------------------------------------------------------------------------
// Budget-compensated trace commutation
// ---------------------------------------------------------------------------

#[test]
fn zero_cost_commutation_baseline() {
    let w0_full = FullWorld::empty(1);
    let w0_rep = proj_to_represented_world(&w0_full);
    let all = traces_up_to(&event_menu(), 3);
    assert_eq!(all.len(), 6 + 36 + 216);
    for trace in &all {
        let wf = replay_full_wdp_world((0, 0, 0, 1), trace, &w0_full);
        assert_eq!(proj_to_represented_world(&wf), replay_represented_world(trace, &w0_rep), "{trace:?}");
    }
}

#[test]
fn uncompensated_positive_costs_fail_commutation_negative_control() {
    let w0_full = FullWorld::empty(1);
    let w0_rep = proj_to_represented_world(&w0_full);
    for costs in [(0, 1, 0, 1), (0, 0, 1, 1), (1, 1, 1, 2)] {
        let mismatches = traces_up_to(&event_menu(), 3)
            .iter()
            .filter(|t| proj_to_represented_world(&replay_full_wdp_world(costs, t, &w0_full)) != replay_represented_world(t, &w0_rep))
            .count();
        assert!(mismatches > 0, "no divergence under uncompensated costs {costs:?}");
    }
    // a witness of premature budget starvation
    let witness = [admit(0), admit(1), add_view(&[0])];
    let starved = replay_full_wdp_world((0, 1, 0, 1), &witness, &w0_full);
    assert_eq!(replay_represented_world(&witness, &w0_rep).views, views(&[&[0]]));
    assert!(proj_to_represented_world(&starved).views.is_empty());
}

#[test]
fn compensated_positive_costs_exact_commutation() {
    let w0_rep = RepWorld::empty(1);
    let all = traces_up_to(&event_menu(), 4);
    assert_eq!(all.len(), 6 + 36 + 216 + 1296);
    let mut checked = 0;
    for costs in [(1, 1, 1, 2), (2, 3, 1, 4), (0, 2, 1, 3), (3, 1, 2, 1)] {
        for trace in &all {
            checked += 1;
            let w0_full = FullWorld::empty(compute_compensated_budget(1, costs, trace, Some(&w0_rep)));
            let wf = replay_full_wdp_world(costs, trace, &w0_full);
            assert_eq!(proj_to_represented_world(&wf), replay_represented_world(trace, &w0_rep), "{costs:?} {trace:?}");
        }
    }
    assert_eq!(checked, 4 * 1554);
}

#[test]
fn multi_round_interleaved_lifecycle() {
    let lifecycle = [
        // round 1: admissions, requirements, a first view
        admit(0),
        admit(1),
        admit(2),
        require(0, 1),
        require(0, 2),
        add_view(&[0]),
        // round 2: obstructed refusal (each mark collapses (0, 1) or (0, 2))
        require(1, 2),
        refuse(1, 2),
        // round 3: a multi-locus view
        add_view(&[0, 1]),
        // round 4: a fresh token, a requirement, a mark
        admit(3),
        require(2, 3),
        mark(&[0], 2),
        // round 5: notes, licence off and on
        Ev::Note(42),
        Ev::SetAugLicense(false),
        add_view(&[2]),
        Ev::SetAugLicense(true),
        Ev::Note(99),
    ];
    let (b0, costs) = (3, (1, 2, 1, 2));
    let mut w_full = single_for(b0, costs, &lifecycle);
    let mut w_rep = RepWorld::empty(b0);
    for (idx, ev) in lifecycle.iter().enumerate() {
        w_full = step_full_wdp_world(costs, &w_full, ev);
        w_rep = step_represented_world(&w_rep, ev);
        let proj = proj_to_represented_world(&w_full);
        // every field but the budget agrees at each step
        assert_eq!(RepWorld { budget: w_rep.budget, ..proj }, w_rep, "step {idx}: {ev:?}");
    }
    assert_eq!(proj_to_represented_world(&w_full), w_rep);
    assert_eq!(w_rep.budget, 0);
    assert_eq!(w_full.ledger, 0);
    assert_eq!(w_full.c.receipts, 3);
}

#[test]
fn staged_canonical_traces_commutation() {
    let staged: Vec<Vec<Ev>> = vec![
        vec![admit(0), admit(1), require(0, 1), add_view(&[0])],
        vec![admit(0), admit(1), admit(2), require(0, 1), require(1, 2), add_view(&[0]), add_view(&[0, 1])],
        vec![
            admit(0),
            admit(1),
            admit(2),
            require(0, 1),
            require(0, 2),
            require(1, 2),
            add_view(&[0]),
            add_view(&[0, 1]),
            mark(&[0], 2),
        ],
        vec![admit(0), admit(1), admit(2), require(0, 1), require(1, 2), require(0, 2)],
    ];
    let mut checked = 0;
    let mut check = |costs: Costs, b0: i64, trace: &[Ev]| {
        let wf = replay_full_wdp_world(costs, trace, &single_for(b0, costs, trace));
        let wr = replay_represented_world(trace, &RepWorld::empty(b0));
        assert_eq!(proj_to_represented_world(&wf), wr, "costs={costs:?} b0={b0} trace={trace:?}");
        checked += 1;
    };
    for costs in [(1, 1, 1, 2), (100, 50, 20, 10), (1000, 500, 200, 100), (0, 500, 0, 50), (500, 0, 500, 1), (1, 100, 1, 100)] {
        for b0 in [0, 1, 2, 5] {
            for trace in &staged {
                check(costs, b0, trace);
            }
        }
    }
    // 500 staged traces with pseudo-random cost vectors: admissions, then requirements, then events
    let mut rng = SplitMix(0xBEEF);
    for _ in 0..500 {
        let costs = (rng.randint(0, 20), rng.randint(0, 20), rng.randint(0, 20), rng.randint(1, 20));
        let b0 = rng.randint(0, 5);
        let (n_adm, n_req, n_ev) = (rng.randint(1, 4), rng.randint(0, 3), rng.randint(0, 4));
        let mut trace = Vec::new();
        let idx = |rng: &mut SplitMix| rng.randint(0, 3) as usize;
        for _ in 0..n_adm {
            trace.push(admit(rng.randint(0, 3)));
        }
        for _ in 0..n_req {
            trace.push(require(idx(&mut rng), idx(&mut rng)));
        }
        for _ in 0..n_ev {
            trace.push(match rng.randint(0, 2) {
                0 => add_view(&[idx(&mut rng)]),
                1 => mark(&[idx(&mut rng)], idx(&mut rng)),
                _ => refuse(idx(&mut rng), idx(&mut rng)),
            });
        }
        check(costs, b0, &trace);
    }
    assert_eq!(checked, 6 * 4 * 4 + 500);
}

#[test]
fn interleaved_traces_single_ledger_boundary() {
    // B0 = 0, costs (1,1,1,2): the represented world refuses addView at budget 0; the full
    // world, credited 6 for three admissions, has 2 left after two of them, accepts the view
    // with it, and then cannot pay for the third admission.
    let costs = (1, 1, 1, 2);
    let trace = [admit(0), admit(1), add_view(&[0]), admit(0)];
    assert_eq!(compute_compensated_budget(0, costs, &trace, None), 6);
    let wf = replay_full_wdp_world(costs, &trace, &single_for(0, costs, &trace));
    let wr = replay_represented_world(&trace, &RepWorld::empty(0));
    assert!(wr.views.is_empty());
    assert_eq!(wr.budget, 0);
    assert_eq!(wf.c.views, views(&[&[0]]));
    assert_eq!(wf.ledger, 0);
    assert_eq!(wf.c.sup.len(), 2);
    assert_ne!(proj_to_represented_world(&wf), wr);

    // the 3-token B0 = 1 counterexample
    let w0_rep = RepWorld::empty(1);
    let costs = (0, 10, 0, 1);
    let trace = [admit(0), admit(1), admit(2), add_view(&[0]), add_view(&[1]), admit(3)];
    let b_comp = compute_compensated_budget(1, costs, &trace, Some(&w0_rep));
    assert_eq!(b_comp, 41);
    let wf = replay_full_wdp_world(costs, &trace, &FullWorld::empty(b_comp));
    let wr = replay_represented_world(&trace, &w0_rep);
    assert_eq!(wr.views, views(&[&[0]]));
    assert_eq!(wr.data, vec![0, 1, 2, 3]);
    assert_eq!(wf.c.views, views(&[&[0], &[1]]));
    assert_eq!(wf.c.adm, vec![0, 1, 2]);
    assert_ne!(proj_to_represented_world(&wf), wr);
}

// ---------------------------------------------------------------------------
// Multi-locus view boundaries
// ---------------------------------------------------------------------------

#[test]
fn singleton_vs_multilocus_separation_behavior() {
    assert!(sep_b(&[0], 0, 1) && sep_b(&[0], 0, 2) && !sep_b(&[0], 1, 2));
    assert!(!sep_b(&[0, 1], 0, 1) && sep_b(&[0, 1], 0, 2) && sep_b(&[0, 1], 1, 2));
}

#[test]
fn empty_and_full_view_refusals() {
    for col in [&[][..], &[0, 1, 2]] {
        assert!(!increase_b(3, &[], col));
        assert!(!aug_ok_b(3, &[], col));
    }
}

#[test]
fn out_of_bounds_multilocus_view_fails_carrier_bound() {
    assert!(!aug_ok_b(3, &[], &[0, 3]));
    assert!(!aug_ok_b(3, &[], &[1, 2, 5]));
}

#[test]
fn mark_operation_synthesizes_multilocus_views() {
    let vs = views(&[&[0]]);
    let reqs = [(0, 1), (1, 2)];
    assert!(sat_b(&vs, (0, 1)));
    assert!(!sat_b(&vs, (1, 2)));
    let marked = mark_apply_views(&vs, &[0], 2);
    assert_eq!(marked, views(&[&[2, 0]]));
    assert!(discharges_some_b(&vs, &marked, &reqs));
    assert!(preserves_b(&vs, &marked, &reqs));
    assert!(mark_ok_b(4, &vs, &reqs, &[0], 2));
}

// ---------------------------------------------------------------------------
// Four guard discrepancies between the guarded HWorld and the represented world
// ---------------------------------------------------------------------------

fn rep(data: &[i64], vs: &[&[usize]], reqs: &[Pair], aug_licensed: bool) -> RepWorld {
    RepWorld { data: data.to_vec(), views: views(vs), reqs: reqs.to_vec(), aug_licensed, ..RepWorld::empty(1) }
}

fn hworld(toks: &[i64], reqs: &[Pair], vs: &[usize], budget: i64) -> HWorld {
    HWorld { toks: toks.to_vec(), reqs: reqs.to_vec(), views: vs.to_vec(), budget }
}

#[test]
fn singleton_discrepancy_regression() {
    // singleton carrier: HWorld accepts addView 0, the represented world rejects it
    let w = rep(&[0], &[], &[], true);
    assert_eq!(step_hworld_guarded(&hworld(&[0], &[], &[], 1), &HEv::AddView(0)), hworld(&[0], &[], &[0], 0));
    assert!(!aug_ok_b(1, &[], &[0]));
    assert_eq!(step_represented_world(&w, &add_view(&[0])), w);
}

#[test]
fn duplicate_view_regression() {
    // a duplicate view keeps the budget in the represented world; HWorld debits it
    let w = rep(&[0, 1], &[&[1]], &[(0, 1)], true);
    assert!(!aug_ok_b(2, &views(&[&[1]]), &[1]));
    assert_eq!(step_represented_world(&w, &add_view(&[1])), w);
    assert_eq!(step_hworld_guarded(&hworld(&[0, 1], &[(0, 1)], &[1], 1), &HEv::AddView(1)), hworld(&[0, 1], &[(0, 1)], &[1], 0));
}

#[test]
fn disabled_license_regression() {
    let w = rep(&[0, 1], &[], &[(0, 1)], false);
    assert!(aug_ok_b(2, &[], &[1]));
    assert_eq!(step_represented_world(&w, &add_view(&[1])), w);
    assert_eq!(step_hworld_guarded(&hworld(&[0, 1], &[(0, 1)], &[], 1), &HEv::AddView(1)), hworld(&[0, 1], &[(0, 1)], &[1], 0));
}

#[test]
fn no_new_separation_regression() {
    let w = rep(&[0, 1], &[&[0]], &[(0, 1)], true);
    assert!(!w.views.contains(&vec![1]));
    assert!(!increase_b(2, &w.views, &[1]));
    assert!(!aug_ok_b(2, &w.views, &[1]));
    assert_eq!(step_represented_world(&w, &add_view(&[1])), w);
    assert_eq!(step_hworld_guarded(&hworld(&[0, 1], &[(0, 1)], &[0], 1), &HEv::AddView(1)), hworld(&[0, 1], &[(0, 1)], &[0, 1], 0));
}

// ---------------------------------------------------------------------------
// Dual-ledger and four-pool cost separation
// ---------------------------------------------------------------------------

#[test]
fn dual_and_multi_ledger_resolve_interleaved_trace_cross_subsidization() {
    let trace_b0 = vec![admit(0), admit(1), add_view(&[0]), admit(0)];
    let trace_b1 = vec![admit(0), admit(1), admit(2), add_view(&[0]), add_view(&[1]), admit(3)];
    for (b0, trace) in [(0, &trace_b0), (1, &trace_b1)] {
        for costs in [(1, 1, 1, 2), (0, 10, 0, 1), (2, 3, 5, 5), (2, 3, 5, 7)] {
            let (c_sup, c_adm, _, c_ev) = costs;
            let w0_rep = RepWorld::empty(b0);
            let wr_final = replay_represented_world(trace, &w0_rep);
            let wf_single = replay_full_wdp_world(costs, trace, &single_for(b0, costs, trace));
            // the single ledger diverges whenever c_ev <= c_sup + c_adm
            if c_ev <= c_sup + c_adm {
                assert_ne!(proj_to_represented_world(&wf_single).core(), wr_final.core());
            }
            let (mut dual, mut multi) = (dual_for(b0, costs, trace), multi_for(b0, costs, trace));
            assert!(multi.ledger_sup + multi.ledger_adm + multi.ledger_ret <= dual.ledger_aux);
            assert_eq!(dual.ledger_ev, multi.ledger_ev);
            let mut cur = w0_rep.clone();
            assert_eq!(proj_dual_ledger_to_represented_world(&dual, c_ev), cur);
            assert_eq!(proj_multi_ledger_to_represented_world(&multi, c_ev), cur);
            for ev in trace {
                cur = step_represented_world(&cur, ev);
                dual = step_dual_ledger_wdp_world(costs, &dual, ev);
                multi = step_multi_ledger_wdp_world(costs, &multi, ev);
                assert_eq!(proj_dual_ledger_to_represented_world(&dual, c_ev), cur);
                assert_eq!(proj_multi_ledger_to_represented_world(&multi, c_ev), cur);
            }
            // the pre-allocated auxiliary reserves are consumed exactly
            assert_eq!(dual.ledger_aux, 0);
            assert_eq!(multi.aux(), (0, 0, 0));
        }
    }
}

#[test]
fn exhaustive_interleaved_trace_sweep_multi_ledger_vs_single_ledger() {
    let all = traces_up_to(&event_menu(), 4);
    assert_eq!(all.len(), 1554);
    let cost_vectors = [(1, 1, 1, 2), (2, 3, 5, 5), (4, 1, 3, 5), (0, 2, 1, 2)];
    let mut single_by_b0 = [0, 0, 0];
    let (mut dual_div, mut multi_div) = (0, 0);
    for costs in cost_vectors {
        let c_ev = costs.3;
        for b0 in 0..3usize {
            let w0_rep = RepWorld::empty(b0 as i64);
            for trace in &all {
                let wr = replay_represented_world(trace, &w0_rep);
                let single = replay_full_wdp_world(costs, trace, &single_for(b0 as i64, costs, trace));
                single_by_b0[b0] += (proj_to_represented_world(&single).core() != wr.core()) as u32;
                let dual = replay_dual_ledger_wdp_world(costs, trace, &dual_for(b0 as i64, costs, trace));
                dual_div += (proj_dual_ledger_to_represented_world(&dual, c_ev) != wr) as u32;
                let multi = replay_multi_ledger_wdp_world(costs, trace, &multi_for(b0 as i64, costs, trace));
                multi_div += (proj_multi_ledger_to_represented_world(&multi, c_ev) != wr) as u32;
            }
        }
    }
    // on the 2-token carrier at most one view increases separation, so the single ledger
    // diverges at b0 = 0 and commutes for b0 >= 1
    assert!(single_by_b0[0] > 0);
    assert_eq!(&single_by_b0[1..], [0, 0]);

    // on a 3-token carrier at b0 = 1 two views increase separation: the single ledger
    // diverges there as well
    let menu3 = [admit(3), require(0, 2), add_view(&[0]), add_view(&[1])];
    let w0_rep3 = RepWorld { data: vec![0, 1, 2], ..RepWorld::empty(1) };
    let carrier3 = Carrier::with_tokens(&[0, 1, 2]);
    let mut single_b1_3tok = 0;
    for costs in cost_vectors {
        let c_ev = costs.3;
        for trace in traces(&menu3, 3) {
            let wr = replay_represented_world(&trace, &w0_rep3);
            let ledger = compute_compensated_budget(1, costs, &trace, Some(&w0_rep3));
            let single = replay_full_wdp_world(costs, &trace, &FullWorld { c: carrier3.clone(), ledger });
            single_b1_3tok += (proj_to_represented_world(&single).core() != wr.core()) as u32;
            let (ledger_aux, ledger_ev) = compute_dual_ledger_budgets(1, costs, &trace, Some(&w0_rep3));
            let dual = replay_dual_ledger_wdp_world(costs, &trace, &DualWorld { c: carrier3.clone(), ledger_aux, ledger_ev });
            dual_div += (proj_dual_ledger_to_represented_world(&dual, c_ev) != wr) as u32;
            let pools = compute_multi_ledger_budgets(1, costs, &trace, Some(&w0_rep3));
            let multi =
                replay_multi_ledger_wdp_world(costs, &trace, &MultiWorld { c: carrier3.clone(), ..MultiWorld::empty(pools) });
            multi_div += (proj_multi_ledger_to_represented_world(&multi, c_ev) != wr) as u32;
        }
    }
    assert!(single_b1_3tok > 0);
    assert_eq!((dual_div, multi_div), (0, 0));
}

#[test]
fn four_pool_multi_ledger_prevents_intra_auxiliary_cross_subsidization() {
    // an unbudgeted require injected into a schedule funded for three admissions: the dual
    // ledger lets it raid the pooled auxiliary ledger; the four-pool world blocks it
    let costs = (2, 3, 4, 7);
    let planned = [admit(0), admit(1), admit(2)];
    let injected = [admit(0), admit(1), require(0, 1), admit(2)];
    let dual0 = dual_for(0, costs, &planned);
    let multi0 = multi_for(0, costs, &planned);
    assert_eq!(dual0.ledger_aux, 15);
    assert_eq!((multi0.aux(), multi0.ledger_ev), ((6, 9, 0), 0));
    let dual_end = replay_dual_ledger_wdp_world(costs, &injected, &dual0);
    assert_eq!(dual_end.c.adm, vec![0, 1]);
    assert_eq!(dual_end.c.ret, vec![(0, 1)]);
    assert_eq!(dual_end.ledger_aux, 1);
    let multi_end = replay_multi_ledger_wdp_world(costs, &injected, &multi0);
    assert_eq!(multi_end.c.adm, vec![0, 1, 2]);
    assert!(multi_end.c.ret.is_empty());
    assert_eq!(multi_end.aux(), (0, 0, 0));
}

#[test]
fn multi_ledger_dynamic_set_budget_isolation() {
    let costs = (2, 3, 5, 7);
    let trace = [
        admit(0),
        Ev::SetBudget(0),
        admit(1),
        require(0, 1),
        add_view(&[0]), // blocked: the budget was reset to 0
        Ev::SetBudget(1),
        add_view(&[0]),
    ];
    let wr = replay_represented_world(&trace, &RepWorld::empty(2));
    assert_eq!((wr.data.clone(), wr.views.clone(), wr.reqs.clone(), wr.budget), (vec![0, 1], views(&[&[0]]), vec![(0, 1)], 0));
    // single ledger: setBudget(0) wipes the pre-credited auxiliary reserve
    let single = replay_full_wdp_world(costs, &trace, &single_for(2, costs, &trace));
    assert_eq!(single.c.adm, vec![0]);
    assert_ne!(proj_to_represented_world(&single).core(), wr.core());
    let dual = replay_dual_ledger_wdp_world(costs, &trace, &dual_for(2, costs, &trace));
    let multi = replay_multi_ledger_wdp_world(costs, &trace, &multi_for(2, costs, &trace));
    assert_eq!(proj_dual_ledger_to_represented_world(&dual, costs.3), wr);
    assert_eq!(proj_multi_ledger_to_represented_world(&multi, costs.3), wr);
}

#[test]
fn multi_ledger_residual_boundaries_keep_owe12_owed() {
    let trace = [admit(0), admit(1), add_view(&[0])];
    let wr = replay_represented_world(&trace, &RepWorld::empty(0));
    assert!(wr.views.is_empty());
    // boundary 1: with c_ev = 0, ledger_ev >= c_ev holds at b0 = 0 and the view is admitted
    let costs_zero_ev = (1, 1, 1, 0);
    let wf = replay_multi_ledger_wdp_world(costs_zero_ev, &trace, &multi_for(0, costs_zero_ev, &trace));
    assert_eq!(wf.c.views, views(&[&[0]]));
    assert_ne!(proj_multi_ledger_to_represented_world(&wf, 0).core(), wr.core());
    // boundary 2: pools funded for one admission only starve the second
    let underfunded = replay_multi_ledger_wdp_world((2, 3, 5, 7), &trace, &MultiWorld::empty((2, 3, 0, 0)));
    assert_eq!(underfunded.c.adm, vec![0]);
    assert_ne!(proj_multi_ledger_to_represented_world(&underfunded, 7).core(), wr.core());
}

#[test]
fn four_pool_gate1_supply_vs_gate2_admission_deduplication_and_atomic_refusal() {
    let costs = (2, 5, 3, 7);
    let dup_trace = [admit(0), admit(0), admit(1)];
    let w0 = multi_for(0, costs, &dup_trace);
    assert_eq!((w0.aux(), w0.ledger_ev), ((6, 10, 0), 0));
    let w1 = step_multi_ledger_wdp_world(costs, &w0, &admit(0));
    assert_eq!((w1.c.sup.clone(), w1.c.adm.clone(), w1.ledger_sup, w1.ledger_adm), (vec![0], vec![0], 4, 5));
    let w2 = step_multi_ledger_wdp_world(costs, &w1, &admit(0));
    // gate 1 records the duplicate ingress; gate 2 deduplicates and is not debited
    assert_eq!((w2.c.sup.clone(), w2.c.adm.clone(), w2.ledger_sup, w2.ledger_adm), (vec![0, 0], vec![0], 2, 5));
    let w3 = step_multi_ledger_wdp_world(costs, &w2, &admit(1));
    assert_eq!((w3.c.sup.clone(), w3.c.adm.clone(), w3.ledger_sup, w3.ledger_adm), (vec![0, 0, 1], vec![0, 1], 0, 0));
    // the dual ledger with the same 16 units charges 7 twice and starves the novel token
    assert_eq!(replay_dual_ledger_wdp_world(costs, &dup_trace, &DualWorld::empty(16, 0)).c.adm, vec![0]);
    // atomic refusal: either pool short, nothing is debited
    for pools in [(2, 4, 0, 0), (1, 5, 0, 0)] {
        let short = MultiWorld::empty(pools);
        assert_eq!(step_multi_ledger_wdp_world(costs, &short, &admit(0)), short);
    }
}

#[test]
fn multi_ledger_interleaved_license_budget_mark_and_invalid_require_5token_carrier() {
    let costs = (2, 3, 4, 6);
    let (c_ev, b0) = (costs.3, 2);
    let trace = [
        admit(0),
        admit(1),
        admit(2),
        require(0, 1),
        require(0, 1), // duplicate: rejected, no debit
        require(1, 1), // diagonal: rejected
        require(0, 4), // out of the carrier: rejected
        refuse(0, 1),  // obstructed while there is no view: recorded
        refuse(0, 1),  // duplicate refusal: no-op
        add_view(&[0]),
        Ev::SetAugLicense(false),
        add_view(&[1]), // blocked: licence off
        admit(3),
        admit(0), // duplicate token: gate 1 only
        require(2, 3),
        mark(&[0], 2),    // valid with the licence off; budget 1 -> 0
        mark(&[2, 0], 3), // blocked: budget 0
        Ev::SetBudget(2),
        Ev::SetAugLicense(true),
        admit(4),
        require(1, 4),
        add_view(&[1, 3]),
        Ev::Note(5),
    ];
    let w0_rep = RepWorld::empty(b0);
    let (l_aux, l_ev) = compute_dual_ledger_budgets(b0, costs, &trace, Some(&w0_rep));
    let pools = compute_multi_ledger_budgets(b0, costs, &trace, Some(&w0_rep));
    // 6 admitTok events, 5 novel tokens, 3 valid requirements
    assert_eq!(pools, (6 * 2, 5 * 3, 3 * 4, 2 * 6));
    assert_eq!(l_aux, 6 * (2 + 3) + 3 * 4);
    let (mut cur, mut dual, mut multi) = (w0_rep, DualWorld::empty(l_aux, l_ev), MultiWorld::empty(pools));
    for (idx, ev) in trace.iter().enumerate() {
        cur = step_represented_world(&cur, ev);
        dual = step_dual_ledger_wdp_world(costs, &dual, ev);
        multi = step_multi_ledger_wdp_world(costs, &multi, ev);
        assert_eq!(proj_dual_ledger_to_represented_world(&dual, c_ev), cur, "dual ledger at step {idx} ({ev:?})");
        assert_eq!(proj_multi_ledger_to_represented_world(&multi, c_ev), cur, "four pools at step {idx} ({ev:?})");
    }
    assert_eq!(cur.data, vec![0, 1, 2, 3, 4]);
    assert_eq!(cur.views, views(&[&[2, 0], &[1, 3]]));
    assert_eq!(cur.reqs, vec![(0, 1), (2, 3), (1, 4)]);
    assert_eq!(cur.refusals, vec![(0, 1)]);
    assert_eq!(cur.budget, 1);
    assert!(cur.aug_licensed);
    assert_eq!(cur.notes, vec![5]);
    assert_eq!(dual.ledger_aux, 0);
    assert_eq!(multi.aux(), (0, 0, 0));
    assert_eq!(multi.ledger_ev, c_ev);
    assert_eq!(multi.c.receipts, 3);
}

#[test]
fn lean_multi_ledger_formalization_receipt_and_axiom_custody() {
    // the receipt of fm/lean/Studies/AdmissionReplay.lean lists the named theorems, each with axioms
    // inside {propext, Quot.sound}; the source text holds the named definitions
    let src = Source::repo();
    let lean = src.read_text("fm/lean/Studies/AdmissionReplay.lean").unwrap();
    let receipt = J::parse(&src.read_text("dag/derivations/06_wdp/evidence/lean_receipts/admission_replay_verification.json").unwrap()).unwrap();
    assert!(receipt.g("verified").truthy());
    assert_eq!(receipt.g("theorems_checked").as_i64(), Some(51));
    for def_name in [
        "structure GateCosts",
        "structure MultiLedgerWDPWorld",
        "def proj_multi_ledger_to_represented_world",
        "def step_multi_ledger_wdp_world",
        "def replay_multi_ledger_wdp_world",
        "def replenish_aux_pools",
        "def replenish_shortfall_for_event",
        "def step_replenished_multi_ledger_wdp_world",
        "def replay_replenished_multi_ledger_wdp_world",
    ] {
        assert!(lean.contains(def_name), "{def_name}");
    }
    let deps = receipt.g("dependencies");
    for thm in [
        "multi_ledger_scaled_budget_arithmetic",
        "step_multi_ledger_wdp_world_admit_commutes_of_funded",
        "step_multi_ledger_wdp_world_require_commutes_of_funded",
        "step_multi_ledger_wdp_world_non_aux_events_commute",
        "multi_ledger_resolves_interleaved_embezzlement_trace",
        "multi_ledger_prevents_intra_auxiliary_cross_subsidization",
        "multi_ledger_residual_boundaries_cEv_zero_and_underfunded",
        "multi_locus_co_membership_collapses_pair",
        "sepB_multi_locus_false_of_all_singletons_false",
        "sepB_multi_locus_implies_exists_singleton_sepB",
        "increaseB_false_of_constituent_singletons_present",
        "multi_locus_mark_refinement_protocol_and_obstruction",
        "proj_replenish_aux_pools_invariant",
        "step_replenished_multi_ledger_commutes_all_events",
        "replay_replenished_multi_ledger_commutes",
        "unreplenished_aux_pools_monotone_and_exhaustion_boundary",
    ] {
        assert!(lean.contains(&format!("theorem {thm}")), "{thm}");
        let axioms = deps.get(thm).unwrap_or_else(|| panic!("{thm} is not in the receipt"));
        for a in axioms.items() {
            assert!(matches!(a.as_str(), Some("propext") | Some("Quot.sound")), "{thm}: {a:?}");
        }
    }
}

fn subsets(n: usize) -> Vec<View> {
    // in order of size, then lexicographic, as itertools.combinations gives them
    let mut all: Vec<View> = (0u32..1 << n).map(|mask| (0..n).filter(|i| mask >> i & 1 == 1).collect()).collect();
    all.sort_by(|a, b| a.len().cmp(&b.len()).then(a.cmp(b)));
    all
}

#[test]
fn multi_locus_co_membership_and_singleton_dominance() {
    let all_views = subsets(4);
    assert_eq!(all_views.len(), 16);
    for c in &all_views {
        let singletons: Vec<View> = c.iter().map(|&p| vec![p]).collect();
        for i in 0..4 {
            for j in 0..4 {
                if c.contains(&i) && c.contains(&j) {
                    assert!(!sep_b(c, i, j));
                }
                if c.iter().all(|&p| !sep_b(&[p], i, j)) {
                    assert!(!sep_b(c, i, j));
                }
                if sep_b(c, i, j) {
                    assert!(c.iter().any(|&p| sep_b(&[p], i, j)));
                }
            }
        }
        // with every constituent singleton present, c cannot increase separation
        assert!(!increase_b(4, &singletons, c));
        assert!(!aug_ok_b(4, &singletons, c));
    }
}

#[test]
fn multi_locus_mark_refinement_protocol_and_internal_req_obstruction() {
    let costs = (1, 1, 1, 2);
    // (1) the internal pair (0, 1) is not required: mark refines (0,) into (1, 0)
    let refine = [admit(0), admit(1), admit(2), require(0, 2), require(1, 2), add_view(&[0]), mark(&[0], 1)];
    let wf = replay_multi_ledger_wdp_world(costs, &refine, &MultiWorld::empty((3, 3, 2, 4)));
    assert_eq!(proj_multi_ledger_to_represented_world(&wf, 2), replay_represented_world(&refine, &RepWorld::empty(2)));
    assert_eq!(wf.c.views, views(&[&[1, 0]]));
    assert!(sep_b(&[1, 0], 0, 2) && sep_b(&[1, 0], 1, 2) && !sep_b(&[1, 0], 0, 1));

    // three loci on n = 4: (0,) -> (1, 0) -> (2, 1, 0)
    let three = [
        admit(0),
        admit(1),
        admit(2),
        admit(3),
        require(0, 3),
        require(1, 3),
        require(2, 3),
        add_view(&[0]),
        mark(&[0], 1),
        mark(&[1, 0], 2),
    ];
    let wf = replay_multi_ledger_wdp_world(costs, &three, &MultiWorld::empty((4, 4, 3, 6)));
    assert_eq!(proj_multi_ledger_to_represented_world(&wf, 2), replay_represented_world(&three, &RepWorld::empty(3)));
    assert_eq!(wf.c.views, views(&[&[2, 1, 0]]));

    // (2) the internal pair (0, 1) is required: the mark is blocked, the refusal recorded
    let obstruct = [
        admit(0),
        admit(1),
        admit(2),
        require(0, 1),
        require(0, 2),
        require(1, 2),
        add_view(&[0]),
        mark(&[0], 1),
        refuse(1, 2),
        add_view(&[1]),
        add_view(&[0, 1]),
    ];
    let wf = replay_multi_ledger_wdp_world(costs, &obstruct, &MultiWorld::empty((3, 3, 3, 6)));
    assert_eq!(proj_multi_ledger_to_represented_world(&wf, 2), replay_represented_world(&obstruct, &RepWorld::empty(3)));
    assert_eq!(wf.c.refusals, vec![(1, 2)]);
    assert_eq!(wf.c.views, views(&[&[0], &[1]]));
    assert_eq!(wf.ledger_ev, 2);

    // (3) on a 4-element carrier no family of singleton views has the separation profile of
    // the single 2-locus view (0, 1)
    let pairs: Vec<Pair> = (0..4).flat_map(|i| (i + 1..4).map(move |j| (i, j))).collect();
    let target: Vec<bool> = pairs.iter().map(|&(i, j)| sep_b(&[0, 1], i, j)).collect();
    for family in subsets(4) {
        let singletons: Vec<View> = family.iter().map(|&v| vec![v]).collect();
        let profile: Vec<bool> = pairs.iter().map(|&r| sat_b(&singletons, r)).collect();
        assert_ne!(profile, target, "singleton family {family:?} matched the 2-locus cut");
    }
}

#[test]
fn replenished_multi_ledger_commutation_from_zero_aux_pools() {
    let b0 = 2;
    let w0_rep = RepWorld::empty(b0);
    let full_menu = [
        admit(0),
        admit(1),
        admit(2),
        admit(3),
        require(0, 1),
        require(0, 2),
        require(1, 2),
        require(2, 3),
        add_view(&[0]),
        add_view(&[1]),
        add_view(&[0, 1]),
        mark(&[0], 1),
        mark(&[0], 2),
        refuse(1, 2),
        Ev::Note(7),
        Ev::SetBudget(0),
        Ev::SetBudget(2),
        Ev::SetBudget(4),
        Ev::SetAugLicense(false),
        Ev::SetAugLicense(true),
    ];
    for costs in [(1, 1, 1, 2), (2, 3, 4, 5), (3, 5, 2, 1)] {
        let c_ev = costs.3;
        let w0 = MultiWorld::empty((0, 0, 0, c_ev * b0));
        assert_eq!(proj_multi_ledger_to_represented_world(&replenish_aux_pools(5, 7, 9, &w0), c_ev), w0_rep);
        for trace in traces_up_to(&event_menu(), 3) {
            let wf = replay_replenished_multi_ledger_wdp_world(costs, &trace, &w0);
            let wr = replay_represented_world(&trace, &w0_rep);
            assert_eq!(proj_multi_ledger_to_represented_world(&wf, c_ev), wr, "{trace:?} under {costs:?}");
            assert_eq!(wf.ledger_ev, c_ev * wr.budget);
        }
        // 200 pseudo-random 12-step traces over all eight event constructors
        let mut rng = SplitMix(20261107);
        for _ in 0..200 {
            let (mut m, mut r) = (w0.clone(), w0_rep.clone());
            for _ in 0..12 {
                let ev = &full_menu[rng.randint(0, full_menu.len() as i64 - 1) as usize];
                m = step_replenished_multi_ledger_wdp_world(costs, &m, ev);
                r = step_represented_world(&r, ev);
                assert_eq!(proj_multi_ledger_to_represented_world(&m, c_ev), r);
                assert_eq!(m.ledger_ev, c_ev * r.budget);
            }
        }
    }
}

#[test]
fn unreplenished_aux_pools_monotonicity_and_exhaustion_boundary() {
    let costs = (2, 3, 4, 5);
    let w = MultiWorld {
        c: Carrier { views: views(&[&[0]]), ret: vec![(0, 1)], receipts: 1, ..Carrier::with_tokens(&[0, 1]) },
        ledger_sup: 3,
        ledger_adm: 4,
        ledger_ret: 5,
        ledger_ev: 10,
    };
    for ev in [
        admit(0),
        admit(2),
        require(1, 0),
        add_view(&[1]),
        mark(&[0], 1),
        refuse(1, 0),
        Ev::Note(11),
        Ev::SetBudget(99),
        Ev::SetAugLicense(false),
    ] {
        let next = step_multi_ledger_wdp_world(costs, &w, &ev);
        assert!(next.ledger_sup <= w.ledger_sup && next.ledger_adm <= w.ledger_adm && next.ledger_ret <= w.ledger_ret);
    }
    // with a supply pool of 5 and c_sup = 2, at most 5 / 2 = 2 admissions succeed unreplenished
    let five: Vec<Ev> = (0..5).map(admit).collect();
    let w0 = MultiWorld::empty((5, 100, 100, 10));
    assert_eq!(replay_multi_ledger_wdp_world(costs, &five, &w0).c.adm, vec![0, 1]);
    let replenished = replay_replenished_multi_ledger_wdp_world(costs, &five, &w0);
    assert_eq!(replenished.c.adm, vec![0, 1, 2, 3, 4]);
    assert_eq!(proj_multi_ledger_to_represented_world(&replenished, 5), replay_represented_world(&five, &RepWorld::empty(2)));
}

// ---------------------------------------------------------------------------
// Claim hygiene of this file and of the model
// ---------------------------------------------------------------------------

#[test]
fn claim_hygiene_clean_test_suite() {
    // the word list is assembled from halves so that this file does not match itself
    let banned: Vec<String> = [
        ("meta", "physics"),
        ("onto", "logy"),
        ("philo", "sophy"),
        ("philo", "sophical"),
        ("pro", "ves"),
        ("pro", "ve"),
        ("pro", "ved"),
        ("pro", "ving"),
        ("guaran", "tees"),
        ("mathemati", "cally verifies"),
        ("fundamen", "tally"),
        ("true intelli", "gence"),
        ("impos", "sible"),
        ("univer", "sal"),
        ("flaw", "less"),
        ("perfe", "ctly"),
        ("clear", "ly"),
        ("obviou", "sly"),
        ("simp", "ly"),
        ("mere", "ly"),
        ("weapon", "ized"),
    ]
    .iter()
    .map(|(a, b)| format!("{a}{b}"))
    .collect();
    for (name, text) in [("tests/test_owe12_cost_replay.rs", include_str!("test_owe12_cost_replay.rs")), ("owe12.rs", include_str!("../owe12.rs"))] {
        assert_eq!(find_phrase(text, &banned), None, "{name}");
    }
}
