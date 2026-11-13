//! Rung 5 observer tests. Each test is named after the DAG node it checks and
//! decides the content of the mirrored Lean theorems on concrete finite
//! instances (including the Lean countermodels). `*_mutation_*` tests show the
//! same checks failing when the instance is broken.

use omega_codex_kernels::presentation::observers::adapters as ad;
use omega_codex_kernels::presentation::observers::behavioral::Moore;
use omega_codex_kernels::presentation::observers::faithful as fr;
use omega_codex_kernels::presentation::observers::finite::{
    all_maps, canonical, factor_through, fiber_constant, rank, same_kernel,
};
use omega_codex_kernels::presentation::observers::genesis as gen;
use omega_codex_kernels::presentation::observers::histories as hi;
use omega_codex_kernels::presentation::observers::kernels as ke;
use omega_codex_kernels::presentation::observers::pair_transport as pt;
use omega_codex_kernels::presentation::observers::reflection as cr;
use omega_codex_kernels::presentation::observers::rewriting::{kleene, StepRelation};

fn bools(bits: &[usize]) -> Vec<bool> {
    bits.iter().map(|&b| b == 1).collect()
}

fn words(max_len: usize, letters: usize) -> Vec<Vec<usize>> {
    (0..=max_len).flat_map(|len| all_maps(len, letters).unwrap()).collect()
}

// ===========================================================================
// DER-39 BehavioralQuotient
// ===========================================================================

/// Seven states, two contexts. Behavioural classes: {0} {1} {2,6} {3} {4,5}.
fn moore() -> Moore {
    Moore::new(
        vec![vec![1, 2, 3, 3, 4, 4, 3], vec![0, 0, 4, 3, 4, 5, 5]],
        vec![0, 0, 0, 1, 0, 0, 0],
    )
    .unwrap()
}

#[test]
fn der_39_bounded_refinement_matches_all_words() {
    let m = moore();
    for depth in 0..=4 {
        let part = m.bounded_partition(depth);
        let next = m.bounded_partition(depth + 1);
        for x in 0..7 {
            for y in 0..7 {
                // The refinement recurrence agrees with the literal all-words definition.
                assert_eq!(part[x] == part[y], m.bounded_eq_by_words(depth, x, y).unwrap());
                // bounded_succ_iff
                let succ = m.observe(x).unwrap() == m.observe(y).unwrap()
                    && (0..2).all(|c| part[m.step(c, x).unwrap()] == part[m.step(c, y).unwrap()]);
                assert_eq!(next[x] == next[y], succ);
            }
        }
    }
    // bounded_zero_iff_observation
    assert_eq!(m.bounded_partition(0), vec![0, 0, 0, 1, 0, 0, 0]);
    // The chain is strict until depth 3.
    let blocks = |d: usize| m.bounded_partition(d).into_iter().max().unwrap() + 1;
    assert_eq!((0..=4).map(blocks).collect::<Vec<_>>(), vec![2, 3, 4, 5, 5]);
}

#[test]
fn der_39_stabilized_partition_is_behavioral_and_greatest() {
    let m = moore();
    let (classes, depth) = m.behavioral_partition();
    assert_eq!(classes, vec![0, 1, 2, 3, 4, 4, 2]);
    assert_eq!(depth, 3);
    // stabilized_bounded_relation_iff_behavioral, behavioral_eq_implies_bounded
    assert_eq!(m.bounded_partition(3), m.bounded_partition(4));
    for x in 0..7 {
        for y in 0..7 {
            let word = m.distinguishing_word(x, y).unwrap();
            assert_eq!(classes[x] == classes[y], word.is_none());
            match word {
                // unequal_classes_have_distinguishing_word
                Some(w) => assert_ne!(m.word_readout(&w, x).unwrap(), m.word_readout(&w, y).unwrap()),
                None => assert!(m.bounded_eq_by_words(6, x, y).unwrap()),
            }
            if classes[x] == classes[y] {
                // behavioral_eq_observation, behavioral_eq_action
                assert_eq!(m.observe(x).unwrap(), m.observe(y).unwrap());
                for c in 0..2 {
                    assert_eq!(classes[m.step(c, x).unwrap()], classes[m.step(c, y).unwrap()]);
                }
            }
        }
    }
    // greatest_invariant_relation: every readout-respecting transition
    // congruence (all 7^7 label vectors searched) lies inside it.
    let mut congruences = std::collections::BTreeSet::new();
    for labels in all_maps(7, 7).unwrap() {
        if m.is_readout_congruence(&labels).unwrap() {
            assert!(fiber_constant(&labels, &classes).unwrap());
            congruences.insert(canonical(&labels));
        }
    }
    // The discrete one, the one merging 4 ~ 5, and behavioural equivalence itself
    // (merging 2 ~ 6 alone is not action-stable).
    assert_eq!(congruences.len(), 3);
    assert!(congruences.contains(&classes));
}

#[test]
fn der_39_quotient_run_and_word_observation() {
    let m = moore();
    let (q, class) = m.behavioral_quotient().unwrap();
    assert_eq!(q.states(), 5);
    for word in words(4, 2) {
        for x in 0..7 {
            // quotient_run
            assert_eq!(q.run(&word, class[x]).unwrap(), class[m.run(&word, x).unwrap()]);
            // quotient_word_observation
            assert_eq!(q.word_readout(&word, class[x]).unwrap(), m.word_readout(&word, x).unwrap());
        }
    }
    // quotient_is_observable: the quotient has no two behaviourally equal states.
    assert_eq!(q.behavioral_partition().0, vec![0, 1, 2, 3, 4]);
}

#[test]
fn der_39_comparison_map_laws() {
    let m = moore();
    let finer = vec![0, 1, 2, 3, 4, 4, 5]; // merges only 4 and 5
    let (r, block) = m.quotient_by(&finer).unwrap();
    let (q, class) = m.behavioral_quotient().unwrap();
    let cmp = m.comparison_map(&finer).unwrap();
    assert_eq!(cmp.len(), 6);
    for b in 0..6 {
        // comparison_preserves_readout
        assert_eq!(q.observe(cmp[b]).unwrap(), r.observe(b).unwrap());
        for c in 0..2 {
            // comparison_intertwines_action
            assert_eq!(cmp[r.step(c, b).unwrap()], q.step(c, cmp[b]).unwrap());
        }
    }
    // comparison_commutes
    for x in 0..7 {
        assert_eq!(cmp[block[x]], class[x]);
    }
    // comparison_surjective
    assert!((0..5).all(|k| cmp.contains(&k)));
    // comparison_unique: exactly one of the 5^6 maps commutes with the quotient maps.
    let commuting: Vec<Vec<usize>> = all_maps(6, 5)
        .unwrap()
        .into_iter()
        .filter(|g| (0..7).all(|x| g[block[x]] == class[x]))
        .collect();
    assert_eq!(commuting, vec![cmp]);
}

#[test]
fn der_39_mutation_non_congruence_refused() {
    let m = moore();
    // Merging states with different readouts, or without action stability, is refused.
    assert!(m.quotient_by(&[0, 1, 2, 0, 4, 5, 6]).is_err());
    assert!(m.comparison_map(&[0, 0, 2, 3, 4, 5, 6]).is_err());
    // Change the readout of state 5: no two states stay equivalent.
    let broken = Moore::new(
        vec![vec![1, 2, 3, 3, 4, 4, 3], vec![0, 0, 4, 3, 4, 5, 5]],
        vec![0, 0, 0, 1, 0, 1, 0],
    )
    .unwrap();
    assert_eq!(broken.behavioral_partition().0, vec![0, 1, 2, 3, 4, 5, 6]);
    assert!(broken.quotient_by(&[0, 1, 2, 3, 4, 4, 5]).is_err());
    assert!(Moore::new(vec![vec![7]], vec![0]).is_err());
}

// ===========================================================================
// DER-40, TFQ-0677 ContextReflection
// ===========================================================================

fn canonical_partitions(n: usize) -> Vec<Vec<usize>> {
    all_maps(n, n).unwrap().into_iter().filter(|v| *v == canonical(v)).collect()
}

/// Every one-context system on `n` states (canonical labels).
fn systems(n: usize) -> Vec<cr::ContextSystem> {
    let mut out = Vec::new();
    for labels in canonical_partitions(n) {
        for act in all_maps(n, n).unwrap() {
            out.push(cr::ContextSystem::new(labels.clone(), vec![act]).unwrap());
        }
    }
    out
}

fn homs(s: &cr::ContextSystem, t: &cr::ContextSystem) -> Vec<Vec<usize>> {
    all_maps(s.states(), t.states())
        .unwrap()
        .into_iter()
        .filter(|f| cr::is_hom(s, t, f).unwrap())
        .collect()
}

/// 0 ~ 1 only; the action sends 0, 1 to 2, 3, so the closure adds 2 ~ 3.
fn open_system() -> cr::ContextSystem {
    cr::ContextSystem::new(vec![0, 0, 1, 2, 3], vec![vec![2, 3, 2, 3, 4]]).unwrap()
}

#[test]
fn der_40_reflection_is_congruent_and_initial() {
    let s = open_system();
    assert_eq!(s.obstruction(), Some((1, 0, 0)));
    let (r, chain) = s.reflection();
    // reflection_congruent
    assert!(r.is_congruent());
    assert_eq!(r.labels(), &[0, 0, 1, 1, 2]);
    assert_eq!(chain.len(), 2);
    // unit is an arrow S -> reflection S
    let unit = cr::identity(&s);
    assert!(cr::is_hom(&s, &r, &unit).unwrap());
    // reflection_initial / closure_preserved: into every congruent T on at
    // most three states, the arrows from S and from its reflection coincide,
    // and each factors uniquely through the unit.
    let mut arrows = 0;
    for n in 1..=3 {
        for t in systems(n).into_iter().filter(|t| t.is_congruent()) {
            let from_s = homs(&s, &t);
            assert_eq!(from_s, homs(&r, &t));
            for f in &from_s {
                let g = cr::factor(&s, &t, f).unwrap();
                assert_eq!(cr::compose(&unit, &g).unwrap(), *f);
                let factors: Vec<_> = homs(&r, &t)
                    .into_iter()
                    .filter(|k| cr::compose(&unit, k).unwrap() == *f)
                    .collect();
                assert_eq!(factors, vec![g]);
                arrows += 1;
            }
        }
    }
    assert!(arrows > 10);
    // Without congruence of the target the two hom-sets differ.
    assert_ne!(homs(&s, &s), homs(&r, &s));
}

#[test]
fn der_40_category_laws_and_functoriality() {
    let s = open_system();
    let endo = homs(&s, &s);
    assert!(endo.len() > 2);
    let id = cr::identity(&s);
    // reflection_identity
    assert_eq!(cr::reflect_hom(&s, &s, &id).unwrap(), cr::identity(&s.reflection().0));
    for f in &endo {
        // identity_left, identity_right
        assert_eq!(cr::compose(&id, f).unwrap(), *f);
        assert_eq!(cr::compose(f, &id).unwrap(), *f);
        // unit_natural: unit ; reflect f = f ; unit (the unit is the identity map)
        let rf = cr::reflect_hom(&s, &s, f).unwrap();
        assert_eq!(cr::compose(&id, &rf).unwrap(), cr::compose(f, &id).unwrap());
        for g in &endo {
            let fg = cr::compose(f, g).unwrap();
            assert!(cr::is_hom(&s, &s, &fg).unwrap());
            // reflection_composition
            let rg = cr::reflect_hom(&s, &s, g).unwrap();
            assert_eq!(cr::reflect_hom(&s, &s, &fg).unwrap(), cr::compose(&rf, &rg).unwrap());
            for h in &endo {
                // composition_associative
                assert_eq!(
                    cr::compose(&fg, h).unwrap(),
                    cr::compose(f, &cr::compose(g, h).unwrap()).unwrap()
                );
            }
        }
    }
}

#[test]
fn der_40_reflecting_unit_requires_congruence() {
    // Over every one-context system on three states and every target on at
    // most three states: a profile-reflecting arrow into a congruent target
    // exists only if the source is already congruent.
    let targets: Vec<_> = (1..=3).flat_map(systems).collect();
    let (mut congruent, mut noncongruent) = (0, 0);
    for s in systems(3) {
        let completion = targets.iter().any(|t| cr::reflecting_completion(&s, t).unwrap().is_some());
        if s.is_congruent() {
            congruent += 1;
            assert!(completion); // the identity into itself
        } else {
            noncongruent += 1;
            assert!(!completion);
        }
    }
    assert!(congruent > 0 && noncongruent > 0);
}

#[test]
fn tfq_0677_countermodel_has_no_reflecting_completion() {
    let s = cr::countermodel();
    // countermodel_noncongruent: left ~ middle, but their images left, right are not related.
    assert_eq!(s.obstruction(), Some((1, 0, 0)));
    assert!(!s.is_congruent());
    // countermodel_has_no_reflecting_initial_object, over all targets on 1..=4 states.
    for n in 1..=4 {
        for t in systems(n) {
            assert_eq!(cr::reflecting_completion(&s, &t).unwrap(), None);
        }
    }
    // The reflection exists but merges the two reports, so its unit does not reflect.
    let (r, _) = s.reflection();
    assert_eq!(r.labels(), &[0, 0, 0]);
    assert!(cr::is_hom(&s, &r, &cr::identity(&s)).unwrap());
    assert!(!cr::reflects(&s, &r, &cr::identity(&s)).unwrap());
}

#[test]
fn tfq_0677_mutation_congruent_variant_is_its_own_completion() {
    // Send middle to left instead of right: the system becomes congruent.
    let fixed = cr::ContextSystem::new(vec![0, 0, 1], vec![vec![0, 0, 2]]).unwrap();
    assert!(fixed.is_congruent());
    assert!(cr::reflecting_completion(&fixed, &fixed).unwrap().is_some());
    assert!(cr::is_hom(&fixed, &fixed, &[0, 1, 2]).unwrap() && cr::reflects(&fixed, &fixed, &[0, 1, 2]).unwrap());
    assert_eq!(fixed.reflection().0, fixed);
    // A map that does not commute with the action is not an arrow, and a
    // non-congruent target is refused by `factor`.
    let s = cr::countermodel();
    assert!(!cr::is_hom(&s, &fixed, &[0, 1, 2]).unwrap());
    assert!(cr::factor(&s, &s, &[0, 1, 2]).is_err());
    assert!(cr::is_hom(&s, &fixed, &[0, 1]).is_err());
}

// ===========================================================================
// DER-41, TFQ-0597, TFQ-0655 FaithfulRepresentation
// ===========================================================================

struct Chain {
    good: Vec<bool>,
    systems: Vec<fr::WitnessSystem>,
    steps: Vec<fr::Transport>,
    lift: Vec<usize>,
}

fn chain() -> Chain {
    let s = fr::WitnessSystem::new(vec![true, true, false, true], vec![1, 2, 0, 1], 3).unwrap();
    let t = fr::WitnessSystem::new(vec![true, true, false], vec![2, 1, 0], 3).unwrap();
    let u = fr::WitnessSystem::new(vec![true, true], vec![1, 2], 3).unwrap();
    Chain {
        good: vec![false, true, true],
        systems: vec![s, t, u],
        steps: vec![
            fr::Transport { back: vec![1, 0, 2], forth: vec![1, 0, 2, 1] },
            fr::Transport { back: vec![1, 0], forth: vec![1, 0, 0] },
        ],
        lift: vec![2, 0, 1],
    }
}

#[test]
fn tfq_0597_every_history_transports_soundness() {
    let c = chain();
    assert!(fr::sound(&c.good, &c.systems[0]).unwrap());
    // every_history_sound: each prefix of the history is a transport and keeps soundness.
    for end in 0..=2 {
        let total = fr::history_transport(&c.systems[..=end], &c.steps[..end]).unwrap();
        assert!(fr::is_transport(&c.systems[0], &c.systems[end], &total).unwrap());
        assert!(fr::sound(&c.good, &c.systems[end]).unwrap());
    }
    // transported_sound: over every sound source on two witnesses and every
    // transport to every target on two witnesses, the target is sound.
    let good = [false, true];
    let tables: Vec<fr::WitnessSystem> = all_maps(2, 2)
        .unwrap()
        .into_iter()
        .flat_map(|acc| {
            all_maps(2, 2).unwrap().into_iter().map(move |dec| fr::WitnessSystem::new(bools(&acc), dec, 2).unwrap())
        })
        .collect();
    let (mut transported, mut unsound_targets) = (0, 0);
    for s in tables.iter().filter(|s| fr::sound(&good, s).unwrap()) {
        for t in &tables {
            unsound_targets += usize::from(!fr::sound(&good, t).unwrap());
            for back in all_maps(2, 2).unwrap() {
                for forth in all_maps(2, 2).unwrap() {
                    let tr = fr::Transport { back: back.clone(), forth };
                    if fr::is_transport(s, t, &tr).unwrap() {
                        transported += 1;
                        assert!(fr::sound(&good, t).unwrap());
                    }
                }
            }
        }
    }
    assert!(transported > 0 && unsound_targets > 0);
    assert!(fr::is_transport(&c.systems[0], &c.systems[0], &fr::Transport::identity(4)).unwrap());
}

#[test]
fn tfq_0655_soundness_does_not_give_coverage() {
    // Lean fixture: S accepts exactly `true`, T accepts nothing, decode is the identity.
    let good = vec![false, true];
    let s = fr::WitnessSystem::new(vec![false, true], vec![0, 1], 2).unwrap();
    let t = fr::WitnessSystem::new(vec![false, false], vec![0, 1], 2).unwrap();
    assert!(fr::sound(&good, &t).unwrap());
    assert!(s.has_certificate());
    assert!(!t.has_certificate());
    // T is sound yet covers nothing, and no pair of maps is a transport S -> T.
    assert!(all_maps(2, 2).unwrap().iter().all(|lift| !fr::covers(&good, &t, lift).unwrap()));
    for back in all_maps(2, 2).unwrap() {
        for forth in all_maps(2, 2).unwrap() {
            assert!(!fr::is_transport(&s, &t, &fr::Transport { back: back.clone(), forth }).unwrap());
        }
    }
    // Sound transport (transported_sound) on the positive chain.
    let c = chain();
    assert!(fr::is_transport(&c.systems[1], &c.systems[2], &c.steps[1]).unwrap());
    assert!(fr::sound(&c.good, &c.systems[2]).unwrap());
}

#[test]
fn der_41_solution_iff_certificate_and_reflected_exhaustion() {
    let c = chain();
    let total = fr::history_transport(&c.systems, &c.steps).unwrap();
    assert!(fr::covers(&c.good, &c.systems[0], &c.lift).unwrap());
    // transported_coverage
    let lifted = fr::transported_lift(&c.lift, &total).unwrap();
    assert!(fr::covers(&c.good, &c.systems[2], &lifted).unwrap());
    // solution_iff_certificate
    assert_eq!(c.good.iter().any(|&g| g), c.systems[2].has_certificate());
    // reflected_exhaustion: with coverage, an empty target leaves no good
    // answer. Every covered source on two witnesses and two answers, with
    // every transport into the empty target.
    let empty = fr::WitnessSystem::new(vec![false, false], vec![0, 1], 2).unwrap();
    let maps = all_maps(2, 2).unwrap();
    let mut cases = 0;
    for good_bits in &maps {
        let good = bools(good_bits);
        for acc in &maps {
            for dec in &maps {
                let s = fr::WitnessSystem::new(bools(acc), dec.clone(), 2).unwrap();
                let covered = maps.iter().any(|l| fr::covers(&good, &s, l).unwrap());
                let transported = maps.iter().any(|b| {
                    maps.iter().any(|f| {
                        fr::is_transport(&s, &empty, &fr::Transport { back: b.clone(), forth: f.clone() }).unwrap()
                    })
                });
                if covered && transported {
                    cases += 1;
                    assert!(good.iter().all(|&g| !g));
                }
            }
        }
    }
    assert!(cases > 0);
}

#[test]
fn der_41_scan_enumeration_and_interleave() {
    let accept = |w: &u32| *w % 7 == 3;
    let xs: Vec<u32> = (0..20).collect();
    // scan_sound
    assert_eq!(fr::scan(accept, &xs), Some(3));
    // scan_none_iff, finite_exhaustion
    for cut in 0..20 {
        let none = fr::scan(accept, &xs[..cut]).is_none();
        assert_eq!(none, xs[..cut].iter().all(|w| !accept(w)));
    }
    // enumeration_prefix_contains
    let enumerate = |n: usize| (n as u32) * 5 % 11;
    for n in 0..11 {
        assert!(fr::enumeration_prefix(enumerate, n + 1).contains(&enumerate(n)));
    }
    // fair_finite_prefix_discovery: the enumeration hits every residue, so an
    // accepted certificate is found in a finite prefix.
    assert!((0..11u32).all(|w| (0..11).any(|n| enumerate(n) == w)));
    let first = (0..=11).find(|&n| fr::scan(accept, &fr::enumeration_prefix(enumerate, n)).is_some());
    assert_eq!(first, Some(3)); // enumerate(2) = 10 is accepted
    // interleave_retains, interleave_length_bound
    for proposals in 0..6usize {
        let ps: Vec<u32> = (100..100 + proposals as u32).collect();
        let canon: Vec<u32> = (0..4).collect();
        let mixed = fr::interleave(&ps, &canon);
        assert!(canon.iter().all(|w| mixed.contains(w)));
        assert!(mixed.len() <= 2 * canon.len());
        assert_eq!(mixed.len(), canon.len() + proposals.min(canon.len()));
    }
    assert!(fr::interleave(&[1u32, 2], &[]).is_empty());
}

fn frame(spent: u64, ceiling: u64) -> fr::Frame {
    fr::Frame {
        anchor: fr::Anchor {
            problem: "p".into(),
            assumptions: vec!["a".into()],
            authorization: vec![],
            witness_root: "w".into(),
        },
        spent,
        ceiling,
    }
}

#[test]
fn der_41_guarded_reentry_budget() {
    let start = frame(2, 5);
    let mut chain = Vec::new();
    let mut at = start.clone();
    while let Ok(next) = fr::reenter(&at) {
        chain.push(next.clone());
        at = next;
    }
    // reentry_invariants, reentry_budget_bound
    let n = fr::reentry_length(&start, &chain).unwrap();
    assert_eq!(n, 3);
    assert_eq!(at.anchor, start.anchor);
    assert_eq!(at.ceiling, start.ceiling);
    assert_eq!(at.spent, start.spent + n);
    assert!(start.spent + n <= start.ceiling);
    assert!(fr::reenter(&at).is_err());
    // reentry_cannot_reset
    assert!(chain.iter().all(|f| f.spent > start.spent));
    // changed_anchor_refused
    let mut moved = chain[0].clone();
    moved.anchor.problem = "q".into();
    assert!(!fr::guarded_step(&start, &moved));
    assert!(fr::reentry_length(&start, &[moved]).is_err());
    // A step that resets the budget or lifts the ceiling is not guarded.
    assert!(!fr::guarded_step(&chain[0], &start));
    assert!(!fr::guarded_step(&start, &frame(3, 9)));
}

#[test]
fn der_41_whole_space_repair_does_not_solve() {
    // whole_space_repair_does_not_solve: a formal repair exists, no candidate does.
    assert_eq!(fr::formal_repair(1), Ok(1));
    let none: [usize; 0] = [];
    assert_eq!(fr::scan(|_: &usize| true, &none), None);
    // realized_repair_is_sound
    let good = [false, true, true];
    let (zero, decode) = ([false, true, true], [0usize, 1, 2]);
    for c in 0..3 {
        match fr::realized_answer(&zero, &decode, c) {
            Ok(answer) => assert!(good[answer]),
            Err(_) => assert!(!zero[c]),
        }
    }
}

#[test]
fn tfq_0597_mutation_broken_transport_refused() {
    let c = chain();
    // `back` now returns a witness with another answer.
    let mut steps = c.steps.clone();
    steps[0].back = vec![0, 0, 2];
    assert!(!fr::is_transport(&c.systems[0], &c.systems[1], &steps[0]).unwrap());
    assert!(fr::history_transport(&c.systems, &steps).is_err());
    // An unsound source: witness 2 decodes to the bad answer 0 and is now accepted.
    let unsound = fr::WitnessSystem::new(vec![true, true, true, true], vec![1, 2, 0, 1], 3).unwrap();
    assert!(!fr::sound(&c.good, &unsound).unwrap());
    // A lift that does not recover its answer is not coverage.
    assert!(!fr::covers(&c.good, &c.systems[0], &[2, 1, 1]).unwrap());
}

// ===========================================================================
// DER-89 LocalToGlobalConfluence
// ===========================================================================

#[test]
fn der_89_kleene_locally_confluent_not_confluent_not_terminating() {
    let k = kleene();
    // kleene_locally_confluent
    assert!(k.is_locally_confluent().unwrap());
    // kleene_not_confluent: 0 reaches the distinct normal forms 2 and 3.
    assert_eq!(k.confluence_failure().unwrap(), Some((0, 2, 3)));
    assert_eq!(k.normal_forms_of(0).unwrap(), vec![2, 3]);
    assert!(k.is_normal_form(2) && k.is_normal_form(3));
    assert_eq!(k.join(2, 3).unwrap(), None);
    assert!(k.normal_form(0).is_err());
    // kleene_not_terminating: 0 and 1 step to each other.
    assert!(k.step(0, 1) && k.step(1, 0));
    assert!(!k.is_terminating());
    // All four states are equivalent although 2 and 3 are not joinable:
    // without confluence, Eqv is strictly larger than joinability.
    assert_eq!(k.eqv_classes(), vec![0, 0, 0, 0]);
}

#[test]
fn der_89_newman_exhaustive_on_three_states() {
    let pairs: Vec<(usize, usize)> = (0..3).flat_map(|x| (0..3).map(move |y| (x, y))).collect();
    let (mut newman, mut confluent) = (0, 0);
    for mask in 0u32..512 {
        let edges: Vec<(usize, usize)> =
            pairs.iter().enumerate().filter(|(i, _)| mask >> i & 1 == 1).map(|(_, &e)| e).collect();
        let step = StepRelation::new(3, &edges).unwrap();
        let is_confluent = step.is_confluent().unwrap();
        // local_to_global_confluence
        if step.is_terminating() && step.is_locally_confluent().unwrap() {
            newman += 1;
            assert!(is_confluent);
            for x in 0..3 {
                // normal_form_unique_of_terminating (and existence, by finiteness)
                assert_eq!(step.normal_forms_of(x).unwrap().len(), 1);
            }
        }
        let classes = step.eqv_classes();
        for x in 0..3 {
            for y in 0..3 {
                let joinable = step.join(x, y).unwrap().is_some();
                // eqv_of_joinable holds for every step relation.
                assert!(!joinable || classes[x] == classes[y]);
                if is_confluent {
                    // eqv_iff_joinable
                    assert_eq!(classes[x] == classes[y], joinable);
                    // normal_form_unique, canonical_minimizer_elimination
                    assert!(step.normal_forms_of(x).unwrap().len() <= 1);
                    if let (Ok(nx), Ok(ny)) = (step.normal_form(x), step.normal_form(y)) {
                        assert_eq!(classes[x] == classes[y], nx == ny);
                    }
                }
            }
            // normal_form_terminal
            if step.is_normal_form(x) {
                assert_eq!(step.reach(x).unwrap().iter().filter(|&&r| r).count(), 1);
            }
        }
        confluent += usize::from(is_confluent);
    }
    assert!(newman > 10 && confluent > newman && confluent < 512);
}

#[test]
fn der_89_normal_form_quotient_on_terminating_system() {
    // A diamond with a tail, and an isolated state.
    let step = StepRelation::new(6, &[(0, 1), (0, 2), (1, 3), (2, 3), (3, 4)]).unwrap();
    assert!(step.is_terminating());
    assert!(step.is_locally_confluent().unwrap());
    assert!(step.is_confluent().unwrap());
    let nf: Vec<usize> = (0..6).map(|x| step.normal_form(x).unwrap()).collect();
    assert_eq!(nf, vec![4, 4, 4, 4, 4, 5]);
    assert_eq!(step.eqv_classes(), vec![0, 0, 0, 0, 0, 1]);
    // external_minimizer_subsumption: the normal form is a valid selector and
    // every valid selector (all 6^6 searched) is the normal form.
    let selectors: Vec<Vec<usize>> = all_maps(6, 6)
        .unwrap()
        .into_iter()
        .filter(|sel| step.is_external_minimizer(sel).unwrap())
        .collect();
    assert_eq!(selectors, vec![nf]);
}

#[test]
fn der_89_mutation_dropping_the_back_edge_breaks_local_confluence() {
    // Kleene fixture without 1 -> 0: terminating, but the fork 0 -> 1, 0 -> 2 no longer joins.
    let cut = StepRelation::new(4, &[(0, 1), (0, 2), (1, 3)]).unwrap();
    assert!(cut.is_terminating());
    assert_eq!(cut.local_confluence_failure().unwrap(), Some((0, 1, 2)));
    assert!(!cut.is_confluent().unwrap());
    // Adding a self-loop to a confluent diamond destroys termination only.
    let looped = StepRelation::new(3, &[(0, 1), (0, 2), (1, 2), (0, 0)]).unwrap();
    assert!(!looped.is_terminating());
    assert!(looped.is_confluent().unwrap());
    assert!(StepRelation::new(2, &[(0, 2)]).is_err());
}

// ===========================================================================
// DER-158 KernelJoin
// ===========================================================================

#[test]
fn der_158_join_is_least_upper_bound() {
    let o = [0u64, 0, 1, 2, 3];
    let p = [0u64, 1, 1, 2, 3];
    let join = ke::join_observer(&o, &p).unwrap();
    assert_eq!(join, vec![0, 0, 0, 1, 2]);
    // join_observer_common
    assert!(ke::is_common_invariant(&o, &p, &join).unwrap());
    let mut nonconstant_common = 0;
    for r in all_maps(5, 3).unwrap() {
        let common = ke::is_common_invariant(&o, &p, &r).unwrap();
        // join_is_least_upper_bound, join_observer_finest
        assert_eq!(common, ke::kernel_le(&join, &r).unwrap());
        if common {
            // common_invariant_const_on_join
            assert!((0..5).all(|x| (0..5).all(|y| join[x] != join[y] || r[x] == r[y])));
            nonconstant_common += usize::from(!ke::is_constant(&r));
        }
    }
    // nonconstant_common_iff_join_not_total
    assert!(!ke::is_constant(&join) && nonconstant_common > 0);
}

#[test]
fn der_158_fin3_and_bool_fixtures() {
    let r3a = [false, false, true];
    let r3b = [true, false, false];
    // r3A_nonconstant, r3B_nonconstant, fin3_join_total
    assert!(!ke::is_constant(&r3a) && !ke::is_constant(&r3b));
    assert!(ke::is_constant(&ke::join_observer(&r3a, &r3b).unwrap()));
    // fin3_common_invariant_constant
    for r in all_maps(3, 3).unwrap() {
        if ke::is_common_invariant(&r3a, &r3b, &r).unwrap() {
            assert!(ke::is_constant(&r));
        }
    }
    // bool_nonconstant_same_kernel: on two points, non-constant observers share a kernel.
    for o in all_maps(2, 3).unwrap() {
        for p in all_maps(2, 3).unwrap() {
            if !ke::is_constant(&o) && !ke::is_constant(&p) {
                assert!(same_kernel(&o, &p).unwrap());
            }
        }
    }
    // r3A_le_r3A, r3A_not_le_r3B
    assert!(ke::kernel_le(&r3a, &r3a).unwrap());
    assert!(!ke::kernel_le(&r3a, &r3b).unwrap());
}

#[test]
fn der_158_alignment_and_non_identifiability() {
    let half = [0usize, 0, 1, 1];
    let parity = [0usize, 1, 0, 1];
    // pair_observer_recovers_left, fin4_aligned_pair_recovers_parity
    let aligned = ke::pair_observer(&half, &parity).unwrap();
    assert!(ke::kernel_le(&aligned, &parity).unwrap());
    // fin4_misaligned_pair_fails: parity read at the transposed occurrence.
    let swap12 = [0usize, 2, 1, 3];
    let misaligned = ke::pair_observer(&half, &ke::relabel(&parity, &swap12).unwrap()).unwrap();
    assert!(!ke::kernel_le(&misaligned, &parity).unwrap());
    // kernel_le_not_identifiable_from_left_alone: one left readout, two answers.
    let (a, b1, b2) = ([false, false, true], [false, false, true], [true, false, false]);
    assert_ne!(ke::kernel_le(&a, &b1).unwrap(), ke::kernel_le(&a, &b2).unwrap());
    // kernel_le_not_identifiable_misaligned: the same supplied pair (A, B . tau)
    // arises from two (B, tau) with different answers.
    let (b, tau) = ([false, false, true], [0usize, 1, 2]);
    let (b_other, tr12) = ([false, true, false], [0usize, 2, 1]);
    assert_eq!(ke::relabel(&b, &tau).unwrap(), ke::relabel(&b_other, &tr12).unwrap());
    assert_ne!(ke::kernel_le(&a, &b).unwrap(), ke::kernel_le(&a, &b_other).unwrap());
    // kernel_le_decided_aligned: with aligned data the answer is a function of (A, B).
    for a_bits in all_maps(3, 2).unwrap() {
        for b_bits in all_maps(3, 2).unwrap() {
            let literal = (0..3).all(|x| (0..3).all(|y| a_bits[x] != a_bits[y] || b_bits[x] == b_bits[y]));
            assert_eq!(ke::kernel_le(&a_bits, &b_bits).unwrap(), literal);
        }
    }
}

#[test]
fn der_158_mutation_one_observer_is_not_the_join() {
    let o = [0u64, 0, 1, 2, 3];
    let p = [0u64, 1, 1, 2, 3];
    // Taking O alone in place of the join breaks the least-upper-bound iff.
    let broken = all_maps(5, 3).unwrap().into_iter().any(|r| {
        ke::is_common_invariant(&o, &p, &r).unwrap() != ke::kernel_le(&o, &r).unwrap()
    });
    assert!(broken);
    assert!(ke::join_observer(&o, &p[..4]).is_err());
}

// ===========================================================================
// DER-118 UniversalImageDescent
// ===========================================================================

#[test]
fn der_118_adjunction_soundness_and_exact_descent_exhaustive() {
    let (mut exact, mut inexact) = (0, 0);
    for q in all_maps(4, 3).unwrap() {
        for a_bits in all_maps(4, 2).unwrap() {
            let a = bools(&a_bits);
            let image = ke::all_along(&q, &a, 3).unwrap();
            // allAlong_adjunction, allAlong_maximal, allAlong_greatest_sound
            assert!(ke::is_right_adjoint_value(&q, &a, &image).unwrap());
            // allAlong_sound
            let back = ke::pullback(&q, &image).unwrap();
            assert!(ke::entails(&back, &a).unwrap());
            // allAlong_exact_iff
            let constant = ke::prop_fiber_constant(&q, &a).unwrap();
            assert_eq!(back == a, constant);
            if constant { exact += 1 } else { inexact += 1 }
            // allAlong_off_image
            for y in 0..3 {
                if !q.contains(&y) {
                    assert!(image[y]);
                }
            }
        }
    }
    assert!(exact > 0 && inexact > 0);
}

#[test]
fn der_118_composition_and_conjunction() {
    for q in all_maps(3, 3).unwrap() {
        for r in all_maps(3, 2).unwrap() {
            let rq: Vec<usize> = q.iter().map(|&y| r[y]).collect();
            for a_bits in all_maps(3, 2).unwrap() {
                let a = bools(&a_bits);
                // allAlong_comp
                let inner = ke::all_along(&q, &a, 3).unwrap();
                assert_eq!(ke::all_along(&rq, &a, 2).unwrap(), ke::all_along(&r, &inner, 2).unwrap());
                for b_bits in all_maps(3, 2).unwrap() {
                    let b = bools(&b_bits);
                    // allAlong_and
                    let both: Vec<bool> = a.iter().zip(&b).map(|(&x, &y)| x && y).collect();
                    let left = ke::all_along(&q, &both, 3).unwrap();
                    let right: Vec<bool> = inner
                        .iter()
                        .zip(ke::all_along(&q, &b, 3).unwrap())
                        .map(|(&x, y)| x && y)
                        .collect();
                    assert_eq!(left, right);
                }
            }
        }
    }
}

#[test]
fn der_118_negative_fixtures() {
    // offImage_vacuous: one state reporting `true`; A holds nowhere.
    let image = ke::all_along(&[1], &[false], 2).unwrap();
    assert_eq!(image, vec![true, false]);
    // mixed_fiber_exact_fails: two states, one report.
    let (collapse, a) = ([0usize, 0], [false, true]);
    assert!(!ke::prop_fiber_constant(&collapse, &a).unwrap());
    assert_eq!(ke::all_along(&collapse, &a, 1).unwrap(), vec![false]);
    assert!(a[1]);
    // disjunction_not_distributed
    let not_a = [true, false];
    assert_eq!(ke::all_along(&collapse, &[true, true], 1).unwrap(), vec![true]);
    assert_eq!(ke::all_along(&collapse, &not_a, 1).unwrap(), vec![false]);
}

#[test]
fn der_118_mutation_wrong_image_fails_the_adjunction() {
    let q = [0usize, 0, 1, 1];
    let a = [true, false, true, true];
    let image = ke::all_along(&q, &a, 3).unwrap();
    assert_eq!(image, vec![false, true, true]);
    // Every single-bit change of the image, on or off the image of q, breaks the adjunction.
    for y in 0..3 {
        let mut wrong = image.clone();
        wrong[y] = !wrong[y];
        assert!(!ke::is_right_adjoint_value(&q, &a, &wrong).unwrap());
    }
    // The existential image is not the right adjoint on the mixed fibre.
    let exists: Vec<bool> = (0..3).map(|y| (0..4).any(|x| q[x] == y && a[x])).collect();
    assert!(!ke::is_right_adjoint_value(&q, &a, &exists).unwrap());
    assert!(ke::all_along(&q, &a, 1).is_err());
}

// ===========================================================================
// TFQ-0322 GaugeRigidity.DiscreteCoordinateL1
// ===========================================================================

#[test]
fn tfq_0322_counterexample_cores() {
    for w in 0..=12u64 {
        // ce1_quadratic_not_l1_scalar
        assert!(ke::scalar_l1_refutation(ke::quadratic_gauge, w, 2).unwrap().is_some());
        // ce2_weighted_l1_not_uniform
        assert!(ke::scalar_l1_refutation(|x| ke::weighted_l1(&[1, 2], x), w, 2).unwrap().is_some());
    }
    // ce3_cross_edge_coupling_not_edge_local: an edge-local sum has zero
    // mixed second difference; a + b + a b has 1.
    for f in all_maps(2, 4).unwrap() {
        for g in all_maps(2, 4).unwrap() {
            let local = |a: u64, b: u64| Ok((f[a as usize] + g[b as usize]) as u64);
            assert_eq!(ke::mixed_second_difference(local).unwrap(), 0);
        }
    }
    assert_eq!(ke::mixed_second_difference(|a, b| Ok(a + b + a * b)).unwrap(), 1);
    // ce5_lp_not_homogeneous: (c x)^2 = c x^2 fails at c = 2, x = 1.
    let (c, x) = (2u64, 1u64);
    assert_ne!((c * x).pow(2), c * x.pow(2));
}

#[test]
fn tfq_0322_uniform_weight_collapses_edge_sum() {
    for w in 0..5u64 {
        for x in 0..5u64 {
            for y in 0..5u64 {
                // edge_uniformity_collapses_two_edge_l1
                assert_eq!(w * x + w * y, ke::uniform_l1(w, &[x, y]).unwrap());
            }
        }
        // list_weighted_sum_uniform
        for list in all_maps(4, 4).unwrap() {
            let l: Vec<u64> = list.iter().map(|&v| v as u64).collect();
            assert_eq!(ke::edgewise_weighted_sum(w, &l).unwrap(), ke::uniform_l1(w, &l).unwrap());
        }
    }
    // The uniform l1 gauge satisfies the four coordinate axioms (bounded check).
    assert!(ke::coord_l1_axioms_hold(|x| ke::uniform_l1(3, x), 2, 3).unwrap());
    assert!(ke::scalar_l1_refutation(|x| ke::uniform_l1(3, x), 3, 4).unwrap().is_none());
}

#[test]
fn tfq_0322_mutation_nonuniform_and_quadratic_gauges_fail_the_axioms() {
    assert!(!ke::coord_l1_axioms_hold(|x| ke::weighted_l1(&[1, 2], x), 2, 3).unwrap());
    assert!(!ke::coord_l1_axioms_hold(ke::quadratic_gauge, 2, 3).unwrap());
    assert!(ke::uniform_l1(u64::MAX, &[2]).is_err());
    assert!(ke::weighted_l1(&[1], &[1, 2]).is_err());
}

// ===========================================================================
// TFQ-0323, TFQ-0324 Factorization.AuthorizationBoundary
// ===========================================================================

#[test]
fn tfq_0323_section_selects_one_point_not_the_fiber() {
    // Negative model: Bool -> Unit erases the bit; validity is the bit.
    let (p_neg, valid_neg) = ([0usize, 0], [false, true]);
    // negative_fiber
    assert_eq!(ke::mixed_fiber(&p_neg, &valid_neg).unwrap(), Some((0, 1)));
    // negative_model / no_report_decision
    assert!(ke::report_deciders(&p_neg, &valid_neg, 1).unwrap().is_empty());
    // The fibre over the one report has two points; each section selects one,
    // and the two sections give different deciders, neither of which factors.
    let fiber: Vec<usize> = (0..2).filter(|&x| p_neg[x] == 0).collect();
    assert_eq!(fiber.len(), 2);
    let from_0 = ke::decide_from_section(&p_neg, &[0], &valid_neg).unwrap();
    let from_1 = ke::decide_from_section(&p_neg, &[1], &valid_neg).unwrap();
    assert_ne!(from_0, from_1);
    assert!(!ke::factors_through(&p_neg, &valid_neg, &from_0).unwrap());
    assert!(!ke::factors_through(&p_neg, &valid_neg, &from_1).unwrap());
    // extra_recovers_negative: an added input that keeps the bit recovers validity.
    let recovered = ke::with_extra(&p_neg, &[false, true], |_, e| *e).unwrap();
    assert_eq!(recovered, valid_neg);
}

#[test]
fn tfq_0324_report_decision_iff_fiber_constant_exhaustive() {
    let (mut constant, mut mixed) = (0, 0);
    for p in all_maps(4, 3).unwrap() {
        for valid_bits in all_maps(4, 2).unwrap() {
            let valid = bools(&valid_bits);
            let deciders = ke::report_deciders(&p, &valid, 3).unwrap();
            let is_constant = fiber_constant(&p, &valid).unwrap();
            // no_report_decision and its converse
            assert_eq!(!deciders.is_empty(), is_constant);
            assert_eq!(ke::mixed_fiber(&p, &valid).unwrap().is_none(), is_constant);
            if is_constant { constant += 1 } else { mixed += 1 }
            // report_decision_if_fiber_constant: with a section the decider is the unique one.
            if let Ok(sec) = ad::section_of(&p, 3) {
                let decide = ke::decide_from_section(&p, &sec, &valid).unwrap();
                assert_eq!(ke::factors_through(&p, &valid, &decide).unwrap(), is_constant);
                if is_constant {
                    assert_eq!(deciders, vec![decide]);
                }
            }
        }
    }
    assert!(constant > 0 && mixed > 0);
    // positive_fiber_constant, positive_model: the identity projection keeps the bit.
    let (p_pos, valid_pos) = ([0usize, 1], [false, true]);
    assert!(fiber_constant(&p_pos, &valid_pos).unwrap());
    let decide = ke::decide_from_section(&p_pos, &[0, 1], &valid_pos).unwrap();
    assert!(ke::factors_through(&p_pos, &valid_pos, &decide).unwrap());
}

#[test]
fn tfq_0324_mutation_non_section_and_mixed_fiber_refused() {
    let p = [0usize, 0, 1, 1];
    assert!(ke::decide_from_section(&p, &[0, 1], &[true, true, false, false]).is_err());
    // A fibre-constant validity factors; flipping one point of a fibre removes every decider.
    assert_eq!(ke::report_deciders(&p, &[true, true, false, false], 2).unwrap().len(), 1);
    assert!(ke::report_deciders(&p, &[true, false, false, false], 2).unwrap().is_empty());
}

// ===========================================================================
// TFQ-0701 TransferLaws
// ===========================================================================

/// `allowed x i o` on three states, two queries, two outputs.
fn allowed(x: usize, i: usize, o: usize) -> bool {
    const TABLE: [[[bool; 2]; 2]; 3] = [
        [[true, false], [true, true]],
        [[true, true], [false, true]],
        [[false, true], [true, false]],
    ];
    TABLE[x][i][o]
}

#[test]
fn tfq_0701_partial_reports_extend_and_compatible_iff_lifted() {
    let visible = [0usize, 0, 1];
    let fallback = [[0usize, 0], [0, 1], [1, 0]]; // an allowed output for every (x, i)
    for x in 0..3 {
        assert!(ke::lifted(&allowed, x, &fallback[x]));
        for queried_bits in all_maps(2, 2).unwrap() {
            let queried = bools(&queried_bits);
            for report in all_maps(2, 2).unwrap() {
                let partial = (0..2).all(|i| !queried[i] || allowed(x, i, report[i]));
                // partial_report_extends
                let extensions: Vec<Vec<usize>> = all_maps(2, 2)
                    .unwrap()
                    .into_iter()
                    .filter(|full| {
                        ke::lifted(&allowed, x, full) && (0..2).all(|i| !queried[i] || full[i] == report[i])
                    })
                    .collect();
                assert_eq!(partial, !extensions.is_empty());
                if partial {
                    let witness = ke::extend_report(&queried, &report, &fallback[x]).unwrap();
                    assert!(extensions.contains(&witness));
                }
                // compatible_iff_lifted
                for p in 0..2usize {
                    let compatible = ke::compatible(&allowed, &visible, &p, &queried, &report, x).unwrap();
                    assert_eq!(compatible, visible[x] == p && !extensions.is_empty());
                }
            }
        }
    }
}

#[test]
fn tfq_0701_answer_transfer_outer_support_and_abstention() {
    let visible = [0usize, 0, 1];
    let q = [5u8, 5, 7];
    let outer = |x: usize, i: usize, o: usize| allowed(x, i, o) || (x == 2 && i == 0);
    let mut determined = 0;
    for queried_bits in all_maps(2, 2).unwrap() {
        let queried = bools(&queried_bits);
        for report in all_maps(2, 2).unwrap() {
            for p in 0..2usize {
                let compat: Vec<bool> = (0..3)
                    .map(|x| ke::compatible(&allowed, &visible, &p, &queried, &report, x).unwrap())
                    .collect();
                for answer in [5u8, 7] {
                    // answer_transfers_to_lift
                    let direct = (0..3).all(|x| !compat[x] || q[x] == answer);
                    let via_lifts = (0..3).all(|x| {
                        all_maps(2, 2).unwrap().iter().all(|full| {
                            !(ke::lifted(&allowed, x, full)
                                && visible[x] == p
                                && (0..2).all(|i| !queried[i] || full[i] == report[i]))
                                || q[x] == answer
                        })
                    });
                    assert_eq!(direct, via_lifts);
                }
                // outer_support_sound
                for x in 0..3 {
                    if compat[x] {
                        assert!(ke::compatible(&outer, &visible, &p, &queried, &report, x).unwrap());
                    }
                }
                // verified_answer_correct
                if let Ok(answer) = ke::verified_answer(&compat, &q) {
                    determined += 1;
                    assert!((0..3).all(|x| !compat[x] || q[x] == answer));
                }
            }
        }
    }
    assert!(determined > 0);
    // shared_report_forces_abstention: states 0 and 2 can both produce report 0.
    let possible = |x: usize, r: usize| r == 0 || x == 2;
    assert!(ke::report_decoder(&possible, &q, 2).is_err());
    assert_eq!(ke::report_decoder(&possible, &[5u8, 5, 5], 2).unwrap(), vec![Some(5), Some(5)]);
    assert!(ke::verified_answer(&[true, false, true], &q).is_err());
}

#[test]
fn tfq_0701_mutation_disallowed_report_is_not_compatible() {
    let visible = [0usize, 0, 1];
    // State 0 allows output 0 on query 0 and not output 1.
    assert!(ke::compatible(&allowed, &visible, &0, &[true, false], &[0, 0], 0).unwrap());
    assert!(!ke::compatible(&allowed, &visible, &0, &[true, false], &[1, 0], 0).unwrap());
    // The visible value is part of compatibility.
    assert!(!ke::compatible(&allowed, &visible, &1, &[true, false], &[0, 0], 0).unwrap());
    assert!(ke::compatible(&allowed, &visible, &0, &[true], &[0, 0], 0).is_err());
    // A fallback that is not allowed gives an extension that is not a lift.
    let bad = ke::extend_report(&[true, false], &[0, 0], &[0, 0]).unwrap();
    assert!(!ke::lifted(&allowed, 1, &bad));
}

// ===========================================================================
// TFQ-0556 WdpBatch4 (report-fibre observer bridge)
// ===========================================================================

#[test]
fn tfq_0556_report_fiber_decoder_iff_fiber_constant() {
    use std::collections::BTreeSet;
    let (mut yes, mut no) = (0, 0);
    for report in all_maps(4, 3).unwrap() {
        for decision in all_maps(4, 2).unwrap() {
            let constant = fiber_constant(&report, &decision).unwrap();
            // report_fiber_decoder_iff / report_quotient_decoder_iff
            match ke::report_fiber_decoder(&report, &decision) {
                Ok(dec) => {
                    yes += 1;
                    assert!(constant);
                    // The decoder lives on the occupied reports and reproduces the decision.
                    let occupied: BTreeSet<usize> = report.iter().copied().collect();
                    assert_eq!(dec.keys().copied().collect::<BTreeSet<_>>(), occupied);
                    assert!((0..4).all(|x| dec[&report[x]] == decision[x]));
                    // Uniqueness: it is the only decoder on the occupied image that does so.
                    let keys: Vec<usize> = occupied.into_iter().collect();
                    let slot = |r: usize| keys.iter().position(|&k| k == r).unwrap();
                    let agreeing: Vec<Vec<usize>> = all_maps(keys.len(), 2)
                        .unwrap()
                        .into_iter()
                        .filter(|d| (0..4).all(|x| d[slot(report[x])] == decision[x]))
                        .collect();
                    assert_eq!(agreeing, vec![keys.iter().map(|k| dec[k]).collect::<Vec<_>>()]);
                }
                Err(_) => {
                    no += 1;
                    assert!(!constant);
                }
            }
        }
    }
    assert!(yes > 0 && no > 0);
}

#[test]
fn tfq_0556_event_multiset_and_final_state_lose_information() {
    // event_multiset_loses_final_state
    let (trace_a, trace_b) = ([1i64, -1], [-1i64, 1]);
    assert_eq!(ke::occurrence_count(&trace_a, 1), ke::occurrence_count(&trace_b, 1));
    assert_eq!(ke::occurrence_count(&trace_a, -1), ke::occurrence_count(&trace_b, -1));
    assert_eq!(ke::clamped_fold(&trace_a, 0), Ok(0));
    assert_eq!(ke::clamped_fold(&trace_b, 0), Ok(1));
    // final_state_loses_occurrence_count
    assert_eq!(ke::clamped_fold(&trace_a, 0), ke::clamped_fold(&[], 0));
    assert_ne!(trace_a.len(), 0);
}

#[test]
fn tfq_0556_mutation_decision_varying_on_a_fiber_has_no_decoder() {
    let report = [0usize, 0, 1, 2];
    assert!(ke::report_fiber_decoder(&report, &[1u8, 1, 0, 1]).is_ok());
    assert!(ke::report_fiber_decoder(&report, &[1u8, 0, 0, 1]).is_err());
    // Starting high enough that the clamp never acts, the two orders agree:
    // the loss of the final state comes from the clamp.
    assert_eq!(ke::clamped_fold(&[1, -1], 5), ke::clamped_fold(&[-1, 1], 5));
    assert!(ke::clamped_fold(&[1], i64::MAX).is_err());
}

// ===========================================================================
// DER-59, TFQ-0638 ObserverAdapterCompleteness
// ===========================================================================

#[test]
fn der_59_readout_factors_iff_adapter_kernel_refines_it() {
    let candidates = all_maps(3, 3).unwrap();
    let (mut yes, mut no) = (0, 0);
    for q in all_maps(4, 3).unwrap() {
        if ad::section_of(&q, 3).is_err() {
            continue;
        }
        for f in all_maps(4, 3).unwrap() {
            let refines = fiber_constant(&q, &f).unwrap();
            let found = ad::factorizations(&q, &f, &candidates).unwrap();
            // unique_factorization_iff
            match ad::unique_factorization(&q, &f, 3) {
                Ok(g) => {
                    yes += 1;
                    assert!(refines);
                    assert_eq!(found, vec![g]);
                }
                Err(_) => {
                    no += 1;
                    assert!(!refines);
                    assert!(found.is_empty());
                }
            }
        }
    }
    assert!(yes > 0 && no > 0);
    // unique_predicate_adapter_iff is the same statement with Bool values.
    assert_eq!(ad::unique_factorization(&[0, 0, 1], &[true, true, false], 2), Ok(vec![true, false]));
    // predicate_truth_countermodel
    assert!(ad::unique_factorization(&[0, 0], &[false, true], 1).is_err());
}

#[test]
fn tfq_0638_missing_surjectivity_refutes_uniqueness() {
    // q : Unit -> Bool hits only `true`; two extensions agree with the report on every input.
    let (q, report) = ([1usize], [1usize]);
    let found = ad::factorizations(&q, &report, &all_maps(2, 2).unwrap()).unwrap();
    assert_eq!(found.len(), 2);
    assert!(ad::unique_factorization(&q, &report, 2).is_err());
    // tuple_map_onto: componentwise sections give a preimage of every value tuple.
    let maps = [vec![0usize, 0, 1], vec![1usize, 0]];
    let sections: Vec<Vec<usize>> = maps.iter().map(|q| ad::section_of(q, 2).unwrap()).collect();
    for values in all_maps(2, 2).unwrap() {
        let inputs = ad::tuple_section(&sections, &values).unwrap();
        assert!((0..2).all(|i| maps[i][inputs[i]] == values[i]));
    }
    assert_eq!(ad::tuple_section(&[], &[]), Ok(vec![])); // nullary operations
}

#[test]
fn tfq_0638_partial_operation_adapter_and_definedness() {
    let qout = [0usize, 0, 1];
    let options = [None, Some(0), Some(1), Some(2)];
    for &left in &options {
        // adapted_undefined_iff
        assert_eq!(ad::map_partial(&qout, left).unwrap().is_none(), left.is_none());
        for &right in &options {
            // mapped_partial_eq_iff
            assert_eq!(
                ad::map_partial(&qout, left).unwrap() == ad::map_partial(&qout, right).unwrap(),
                ad::partial_fiber_match(&qout, left, right).unwrap()
            );
        }
    }
    // unique_partial_operation_adapter_iff over every partial operation on four inputs.
    let qin = [0usize, 0, 1, 1];
    let (mut yes, mut no) = (0, 0);
    for code in all_maps(4, 4).unwrap() {
        let operation: Vec<Option<usize>> = code.iter().map(|&c| options[c]).collect();
        let fibers_match = (0..4).all(|a| {
            (0..4).all(|b| qin[a] != qin[b] || ad::partial_fiber_match(&qout, operation[a], operation[b]).unwrap())
        });
        match ad::partial_operation_adapter(&qin, &qout, &operation, 2) {
            Ok(adapted) => {
                yes += 1;
                assert!(fibers_match);
                for a in 0..4 {
                    assert_eq!(adapted[qin[a]], ad::map_partial(&qout, operation[a]).unwrap());
                    // partial_adapter_reflects_definedness
                    assert_eq!(adapted[qin[a]].is_none(), operation[a].is_none());
                }
            }
            Err(_) => {
                no += 1;
                assert!(!fibers_match);
            }
        }
    }
    assert!(yes > 0 && no > 0);
    // partial_definedness_countermodel, partial_output_fiber_countermodel
    assert!(ad::partial_operation_adapter(&[0, 0], &[0], &[Some(0), None], 1).is_err());
    assert!(ad::partial_operation_adapter(&[0, 0], &[0, 1], &[Some(0), Some(1)], 1).is_err());
}

#[test]
fn tfq_0638_joint_completion_and_missing_layers() {
    let presentation = [0u8, 0, 1, 1];
    let layer = [0u8, 1, 0, 0];
    let joint = ad::joint_report(&presentation, &layer).unwrap();
    for x in 0..4 {
        for y in 0..4 {
            // joint_report_kernel_iff
            assert_eq!(joint[x] == joint[y], presentation[x] == presentation[y] && layer[x] == layer[y]);
        }
    }
    // faithful_completion_iff_joint_fiber_constancy and
    // unique_joint_completion_comparison_iff, over every completion into three values.
    let (mut faithful, mut lossy) = (0, 0);
    for completion in all_maps(4, 3).unwrap() {
        let constant = fiber_constant(&completion, &joint).unwrap();
        match ad::joint_completion_comparison(&completion, &presentation, &layer) {
            Ok(compare) => {
                faithful += 1;
                assert!(constant);
                // joint_completion_recovers_both_fields
                assert!((0..4).all(|x| compare[&completion[x]] == (presentation[x], layer[x])));
            }
            Err(_) => {
                lossy += 1;
                assert!(!constant);
            }
        }
    }
    assert!(faithful > 0 && lossy > 0);
    // Keeping only the presentation loses the layer of states 0 and 1.
    assert!(ad::joint_completion_comparison(&presentation, &presentation, &layer).is_err());
    // complete_recovery_iff_injective
    assert!(ad::complete_recovery(&[3u8, 1, 2]).is_ok());
    assert!(ad::complete_recovery(&[3u8, 1, 3]).is_err());
    // indistinguishable_admitted_completions_refute_recovery
    let (forget, semantics) = ([0u8, 0, 1], [0u8, 1, 1]);
    assert!(ad::admitted_recovery(&forget, &semantics, &[true, true, true]).is_err());
    assert!(ad::admitted_recovery(&forget, &semantics, &[true, false, true]).is_ok());
    // missing_product_field_cannot_be_recovered and the three missing-layer
    // countermodels: all packets share the one visible value while the missing
    // field ranges over the four functions of its type (memory updates
    // Unit -> Bool -> Bool, terminalizers Bool -> Bool, policies Bool -> {store, emit}).
    for missing_layer in ["memory update", "terminalizer", "policy"] {
        let fields: Vec<Vec<usize>> = all_maps(2, 2).unwrap();
        let visible = vec![0u8; fields.len()];
        assert!(ad::admitted_recovery(&visible, &fields, &[true; 4]).is_err(), "{missing_layer}");
        // A single admitted packet is recoverable: the obstruction is the second completion.
        assert!(ad::admitted_recovery(&visible, &fields, &[true, false, false, false]).is_ok());
    }
}

#[test]
fn tfq_0638_mutation_breaking_fiber_constancy_removes_the_adapter() {
    let q = [0usize, 0, 1, 2];
    assert_eq!(ad::unique_factorization(&q, &[7u8, 7, 8, 9], 3), Ok(vec![7, 8, 9]));
    assert!(ad::unique_factorization(&q, &[7u8, 6, 8, 9], 3).is_err());
    assert!(ad::partial_operation_adapter(&q, &[0, 1], &[Some(0), Some(0), None, None], 3).is_ok());
    assert!(ad::partial_operation_adapter(&q, &[0, 1], &[Some(0), None, None, None], 3).is_err());
    assert!(ad::section_of(&[0, 0, 2], 2).is_err());
}

// ===========================================================================
// TFQ-0636 LegacyObserverAdapters
// ===========================================================================

#[test]
fn tfq_0636_repair_invariance_iff_annihilates() {
    // Every 1 x 2 report over Z/3 against every list of two repairs.
    let vectors: Vec<Vec<i128>> =
        all_maps(2, 3).unwrap().into_iter().map(|v| v.into_iter().map(|e| e as i128).collect()).collect();
    let (mut invariant, mut moved) = (0, 0);
    for row in &vectors {
        let matrix = vec![row.clone()];
        for first in &vectors {
            for second in &vectors {
                let repairs = vec![first.clone(), second.clone()];
                let lhs = ad::repair_invariant(&matrix, &repairs, 2, 3).unwrap();
                assert_eq!(lhs, ad::annihilates_repairs(&matrix, &repairs, 3).unwrap());
                if lhs { invariant += 1 } else { moved += 1 }
            }
        }
    }
    assert!(invariant > 0 && moved > 0);
}

#[test]
fn tfq_0636_update_erasure_has_no_recovery() {
    let (fixed, toggling) = (ad::static_memory(), ad::toggling_memory());
    // erased_packets_identical, actual_packets_distinct
    assert_eq!(ad::erase_updates(&fixed), ad::erase_updates(&toggling));
    assert_ne!(fixed, toggling);
    // no_recovery_after_update_erasure
    assert!(ad::recover_after_erasure(&[fixed.clone(), toggling]).is_err());
    assert!(ad::recover_after_erasure(&[fixed.clone(), fixed]).is_ok());
}

#[test]
fn tfq_0636_reaccess_uses_declared_comparison() {
    // Four presentations stored in a two-state memory by parity.
    let (store, readout) = ([0usize, 1, 0, 1], [0usize, 1]);
    let by_parity = ad::reaccess(&store, &readout, |a, b| a % 2 == b % 2).unwrap();
    assert!(by_parity.iter().enumerate().all(|(p, &(m, ok))| m == store[p] && ok));
    // The interface holds for the declared comparison only; equality is not manufactured.
    let by_equality = ad::reaccess(&store, &readout, |a, b| a == b).unwrap();
    assert_eq!(by_equality.iter().map(|&(_, ok)| ok).collect::<Vec<_>>(), vec![true, true, false, false]);
}

#[test]
fn tfq_0636_mutation_non_annihilated_repair_moves_the_report() {
    let matrix = vec![vec![1i128, 2]];
    assert!(ad::repair_invariant(&matrix, &[vec![1, 1]], 2, 3).unwrap()); // 1 + 2 = 0 mod 3
    assert!(!ad::repair_invariant(&matrix, &[vec![1, 0]], 2, 3).unwrap());
    assert!(!ad::annihilates_repairs(&matrix, &[vec![1, 0]], 3).unwrap());
    assert!(ad::linear_report(&matrix, &[1], 3).is_err());
    assert!(ad::reaccess(&[2], &[0, 1], |a, b| a == b).is_err());
}

// ===========================================================================
// TFQ-0637 PolicyObserverAdapter
// ===========================================================================

/// Divisibility on `0..13`: `a` below `b` when `a` divides `b`.
fn divides(a: usize, b: usize) -> bool {
    if a == 0 { b == 0 } else { b % a == 0 }
}
fn numeric(a: usize, b: usize) -> bool {
    a <= b
}

#[test]
fn tfq_0637_lower_bounds_and_infimum_reindex() {
    let cost = [12usize, 8, 6];
    let onto = [2usize, 0, 1, 1];
    assert!(ad::is_onto(&onto, 3));
    let reindexed = ad::reindex(&cost, &onto).unwrap();
    let orders: [&dyn Fn(usize, usize) -> bool; 2] = [&divides, &numeric];
    for le in orders {
        for value in 0..13 {
            // lowerBound_reindex_iff
            assert_eq!(ad::lower_bound(le, &reindexed, value), ad::lower_bound(le, &cost, value));
            // infimum_reindex_iff
            assert_eq!(ad::is_infimum(le, &reindexed, value, 13), ad::is_infimum(le, &cost, value, 13));
        }
        // infimum_unique (both orders are antisymmetric)
        assert!(ad::infima(le, &cost, 13).len() <= 1);
    }
    assert_eq!(ad::infima(&divides, &cost, 13), vec![2]); // the gcd
    assert_eq!(ad::infima(&numeric, &cost, 13), vec![6]);
    // Without antisymmetry the infimum need not be unique.
    let trivial = |_: usize, _: usize| true;
    assert_eq!(ad::infima(&trivial, &cost, 13).len(), 13);
}

#[test]
fn tfq_0637_gauge_evaluation_invariant() {
    // Every surjective reindexing of the repairs leaves the evaluation unchanged,
    // hence also any status computed from it by a declared terminal rule.
    let cost = [12usize, 8, 6];
    let terminal = |v: usize| v <= 4;
    let mut surjections = 0;
    for f in all_maps(3, 3).unwrap() {
        if ad::is_onto(&f, 3) {
            surjections += 1;
            let transformed = ad::reindex(&cost, &f).unwrap();
            let (a, b) = (ad::infima(&divides, &cost, 13), ad::infima(&divides, &transformed, 13));
            assert_eq!(a, b);
            // status_requires_declared_terminalizer
            assert_eq!(terminal(a[0]), terminal(b[0]));
        }
    }
    assert_eq!(surjections, 6);
}

#[test]
fn tfq_0637_no_terminal_default_and_declared_comparison() {
    // no_terminal_default: no inferred rule Unit -> Bool agrees with every declared rule.
    for infer in [false, true] {
        assert!([false, true].iter().any(|&declared| declared != infer));
    }
    // symmetrization_changes_declared_comparison
    assert!(ad::directed_comparison(true, false) || ad::directed_comparison(false, true));
    assert!(!ad::directed_comparison(true, false));
    // reflexivization_changes_declared_comparison
    assert!(!ad::directed_comparison(false, false));
}

#[test]
fn tfq_0637_mutation_non_surjective_reindex_changes_the_infimum() {
    let cost = [12usize, 8, 6];
    let collapsed = ad::reindex(&cost, &[0, 0, 0]).unwrap();
    assert!(!ad::is_onto(&[0, 0, 0], 3));
    assert_eq!(ad::infima(&divides, &collapsed, 13), vec![12]);
    assert_ne!(ad::infima(&divides, &collapsed, 13), ad::infima(&divides, &cost, 13));
    assert!(ad::reindex(&cost, &[3]).is_err());
}

// ===========================================================================
// DER-44, TFQ-0635 OriginalGenesisObserver
// ===========================================================================

fn three_state_observer() -> gen::Observer {
    gen::Observer::new(
        0,
        vec![vec![1, 2, 0], vec![0, 0, 2]],
        vec![0, 1, 0],
        vec![gen::WordContext::Identity, gen::WordContext::Append(vec![0])],
        vec![gen::GenesisTerm::Proved, gen::GenesisTerm::Refuted],
    )
    .unwrap()
}

/// An extension defined by the right-append recurrence only.
fn by_snoc(update: &[Vec<usize>], word: &[usize], state: usize) -> usize {
    match word.split_last() {
        None => state,
        Some((&d, rest)) => update[d][by_snoc(update, rest, state)],
    }
}

#[test]
fn der_44_history_update_laws() {
    let o = three_state_observer();
    let all = words(3, 2);
    for state in 0..3 {
        // history_update_empty
        assert_eq!(gen::history_update(&o.update, &[], state), Ok(state));
        for first in &all {
            let mid = gen::history_update(&o.update, first, state).unwrap();
            // history_extension_unique
            assert_eq!(mid, by_snoc(&o.update, first, state));
            for d in 0..2 {
                // history_update_snoc
                let snoc = [first.as_slice(), &[d]].concat();
                assert_eq!(gen::history_update(&o.update, &snoc, state).unwrap(), o.update[d][mid]);
            }
            for second in &all {
                // history_update_append
                let joined = [first.as_slice(), second.as_slice()].concat();
                assert_eq!(
                    gen::history_update(&o.update, &joined, state).unwrap(),
                    gen::history_update(&o.update, second, mid).unwrap()
                );
            }
        }
    }
    assert!(gen::history_update(&o.update, &[2], 0).is_err());
}

#[test]
fn tfq_0635_adapter_recovers_source_fields_and_invents_nothing() {
    let o = three_state_observer();
    let layers = gen::adapt_original(&o);
    // original_adapter_recovers_exact_source_fields
    assert_eq!(gen::original_fields(&layers).unwrap(), o);
    // original_adapter_does_not_invent_missing_layers
    assert_eq!((layers.evaluator, layers.policy.clone()), (None, None));
    // original_adapter_preserves_all_histories (words up to length 4)
    for word in words(4, 2) {
        assert_eq!(layers.history_reaccess(&word), o.reached(&word));
        assert_eq!(layers.presentation_report(&word), o.history_profile(&word));
    }
}

#[test]
fn der_44_reachable_quotient_and_context_descent() {
    let o = three_state_observer();
    // reach_presentation_onto: each reachable state has a word that reaches it.
    let reach = o.reachable();
    for (m, word) in reach.iter().enumerate() {
        assert_eq!(o.reached(word.as_ref().unwrap()), Ok(m));
    }
    // unique_reachable_context_adapter_iff: both contexts preserve reached-state
    // fibres (checked on words up to length 4), and the adapted context is the
    // induced map on states.
    assert_eq!(o.context_incompatibility(4).unwrap(), None);
    let adapted = o.reachable_context_adapter(4).unwrap();
    assert_eq!(adapted[0], vec![Some(0), Some(1), Some(2)]);
    assert_eq!(adapted[1], vec![Some(1), Some(2), Some(0)]);
    // total_context_need_not_descend_to_reachable_memory: the Lean witness.
    let parity = gen::parity_observer(gen::forgotten_history_context(), gen::GenesisTerm::Unresolved);
    assert_eq!(parity.reached(&[]), parity.reached(&[0, 0]));
    assert_eq!(parity.context_incompatibility(2).unwrap(), Some((0, vec![], vec![0, 0])));
    assert!(parity.reachable_context_adapter(2).is_err());
    // An unreachable state is not in the reachable quotient.
    let stuck = gen::Observer::new(0, vec![vec![0, 0]], vec![0, 1], vec![], vec![]).unwrap();
    assert_eq!(stuck.reachable(), vec![Some(vec![]), None]);
}

fn o1_o2(o: &gen::Observer) -> (bool, bool) {
    (o.o1_witness().is_some(), o.o2_witness(4).unwrap().is_some())
}

#[test]
fn tfq_0635_o1_o2_criteria_and_grammar_replacement() {
    use gen::GenesisTerm::*;
    // parity_observer_satisfies_O1, identity_context_parity_observer_not_O2 (to length 4)
    let plain = gen::parity_observer(gen::WordContext::Identity, Unresolved);
    assert_eq!(o1_o2(&plain), (true, false));
    let (left, right) = plain.o1_witness().unwrap();
    assert_ne!(plain.history_profile(&left), plain.history_profile(&right));
    // forgotten_history_context_satisfies_O2
    let forgetful = gen::parity_observer(gen::forgotten_history_context(), Unresolved);
    let (c, left, right) = forgetful.o2_witness(2).unwrap().unwrap();
    assert_eq!(forgetful.history_profile(&left), forgetful.history_profile(&right));
    assert_ne!(
        forgetful.history_profile(&forgetful.context[c].apply(&left)),
        forgetful.history_profile(&forgetful.context[c].apply(&right))
    );
    // grammar_terminal_replacement_preserves_O1_O2 and
    // full_six_classification_independence_fails: another grammar carrier and
    // other terminal tags, same (initial, update, profile, context).
    for base in [plain.clone(), forgetful.clone(), three_state_observer()] {
        for terminal in [vec![], vec![Proved], vec![Refused, Outside, Refuted]] {
            let replaced = gen::Observer { terminal, ..base.clone() };
            assert_eq!(o1_o2(&replaced), o1_o2(&base));
        }
    }
    // constant_profile_refutes_O1
    let constant = gen::Observer { profile: vec![7, 7], ..plain.clone() };
    assert_eq!(constant.o1_witness(), None);
    // identity_updates_refute_O1
    let frozen = gen::Observer { update: vec![vec![0, 1]], ..plain.clone() };
    assert_eq!(frozen.o1_witness(), None);
    // input_independent_updates_can_satisfy_O1: two labels, the same flip.
    let blind = gen::Observer { update: vec![vec![1, 0], vec![1, 0]], ..plain.clone() };
    assert!((0..2).all(|m| blind.update[0][m] == blind.update[1][m]));
    assert!(blind.o1_witness().is_some());
}

#[test]
fn tfq_0635_mutation_the_four_semantic_fields_do_change_the_criteria() {
    use gen::GenesisTerm::Unresolved;
    let plain = gen::parity_observer(gen::WordContext::Identity, Unresolved);
    // Unlike the grammar and terminal fields, each of profile, update and
    // context changes an O1/O2 value when replaced.
    let profile = gen::Observer { profile: vec![0, 0], ..plain.clone() };
    let update = gen::Observer { update: vec![vec![0, 1]], ..plain.clone() };
    let context = gen::Observer { context: vec![gen::forgotten_history_context()], ..plain.clone() };
    assert_ne!(o1_o2(&profile), o1_o2(&plain));
    assert_ne!(o1_o2(&update), o1_o2(&plain));
    assert_ne!(o1_o2(&context), o1_o2(&plain));
    // Malformed observers are refused.
    assert!(gen::Observer::new(2, vec![vec![1, 0]], vec![0, 1], vec![], vec![]).is_err());
    let outside = vec![gen::WordContext::Append(vec![1])];
    assert!(gen::Observer::new(0, vec![vec![1, 0]], vec![0, 1], outside, vec![]).is_err());
}

// ===========================================================================
// DER-37, TFQ-0628 Source25PairTransport
// ===========================================================================

#[test]
fn tfq_0628_finite_sum_laws() {
    let xs = [3usize, 0, 5, 5, 2];
    let ys = [1usize, 4];
    let f = |x: usize| (x * x + 1) as u64;
    let g = |x: usize| (7 * x) as u64;
    // sum_congr
    assert_eq!(pt::sum_on(&xs, |x| Ok(f(x))), pt::sum_on(&xs, |x| Ok((1 + x * x) as u64)));
    // sum_zero
    assert_eq!(pt::sum_on(&xs, |_| Ok(0)), Ok(0));
    // sum_add
    let (sf, sg) = (pt::sum_on(&xs, |x| Ok(f(x))).unwrap(), pt::sum_on(&xs, |x| Ok(g(x))).unwrap());
    assert_eq!(pt::sum_on(&xs, |x| Ok(f(x) + g(x))), Ok(sf + sg));
    // sum_mul_right
    assert_eq!(pt::sum_on(&xs, |x| Ok(f(x) * 9)), Ok(sf * 9));
    // sum_swap
    let h = |x: usize, y: usize| (x * 10 + y) as u64;
    assert_eq!(
        pt::sum_on(&xs, |x| pt::sum_on(&ys, |y| Ok(h(x, y)))),
        pt::sum_on(&ys, |y| pt::sum_on(&xs, |x| Ok(h(x, y))))
    );
    assert_eq!(sf, 10 + 1 + 26 + 26 + 5);
    assert!(pt::sum_on(&xs, |_| Ok(u64::MAX)).is_err());
}

fn table4() -> pt::Table {
    vec![vec![1, 2, 0, 3], vec![0, 5, 7, 0], vec![4, 0, 0, 6], vec![9, 1, 2, 8]]
}

#[test]
fn der_37_matrix_push_equals_fiber_push() {
    let table = table4();
    let vertices = [0usize, 1, 2, 3];
    // Every vertex map on four vertices, including identifications and empty
    // fibres, and target indices outside the image.
    for q in all_maps(4, 4).unwrap() {
        let map = |v: usize| q[v];
        for i in 0..5 {
            for j in 0..5 {
                // matrix_push_is_source_fiber_sum
                let fiber = pt::fiber_push(&vertices, &map, &table, i, j).unwrap();
                assert_eq!(pt::matrix_push(&vertices, &map, &table, i, j).unwrap(), fiber);
                // The fibre sum, computed directly.
                let mut direct = 0u64;
                for x in 0..4 {
                    for y in 0..4 {
                        if q[x] == i && q[y] == j {
                            direct += table[x][y];
                        }
                        // incidence_entry
                        let product = pt::incidence(&map, i, x) * table[x][y] * pt::incidence(&map, j, y);
                        assert_eq!(product, if q[x] == i && q[y] == j { table[x][y] } else { 0 });
                    }
                }
                assert_eq!(fiber, direct);
            }
        }
    }
    // The whole table mass lands in one cell under the constant map.
    let all: u64 = table.iter().flatten().sum();
    let collapse = |_: usize| 0;
    assert_eq!(pt::fiber_push(&vertices, &collapse, &table, 0, 0), Ok(all));
}

fn state3() -> pt::State {
    pt::State::new(
        3,
        vec![vec![1, 2, 0], vec![0, 5, 7], vec![4, 0, 0]],
        vec![vec![0, 0, 3], vec![1, 0, 0], vec![0, 2, 6]],
        vec![(0, 1, 2)],
    )
    .unwrap()
}

#[test]
fn der_37_all_declared_steps_and_partial_runs_preserved() {
    use pt::Change::*;
    use pt::Relation::{R, S};
    let start = state3();
    let changes = [
        Identify(0, 1),
        Identify(1, 2),
        Identify(1, 1),
        Identify(0, 3),
        Remove(R, 0, 1),
        Remove(R, 0, 2),
        Remove(S, 2, 2),
        Fill(0, 2, 1),
        Fill(0, 1, 2),
        Fill(1, 2, 0),
        AddTerm,
        AddAssertion(R, 2, 2),
        AddAssertion(S, 0, 3),
    ];
    // all_declared_steps_preserved_and_reflected: equal results, refusals included.
    let mut refused = 0;
    for &change in &changes {
        let source = pt::source_step(&start, change).unwrap();
        assert_eq!(pt::native_formula_step(&start, change).unwrap(), source);
        assert_eq!(source.is_some(), pt::enabled(&start, change));
        refused += usize::from(source.is_none());
    }
    assert_eq!(refused, 6);
    // The identification 0 = 1 sums the two endpoint fibres and drops the collapsed triple.
    let merged = pt::source_step(&start, Identify(0, 1)).unwrap().unwrap();
    assert_eq!(merged.n, 2);
    assert_eq!(merged.r, vec![vec![8, 7], vec![4, 0]]);
    assert_eq!(merged.s, vec![vec![1, 3], vec![2, 6]]);
    assert!(merged.filled.is_empty());
    // A new term adds an empty row and column.
    let grown = pt::source_step(&start, AddTerm).unwrap().unwrap();
    assert_eq!(grown.r[3], vec![0, 0, 0, 0]);
    assert_eq!(grown.r[1], vec![0, 5, 7, 0]);
    // every_partial_run_and_paid_trace_preserved
    let events =
        [AddTerm, AddAssertion(S, 3, 0), Fill(0, 3, 1), Remove(R, 1, 2), Identify(1, 3), AddTerm, AddAssertion(R, 0, 0)];
    let source = pt::execute(pt::fiber_push, &start, &events).unwrap().unwrap();
    assert_eq!(pt::execute(pt::matrix_push, &start, &events).unwrap().unwrap(), source);
    assert_eq!(source.states.len(), events.len() + 1);
    assert_eq!(source.occurrences, events);
    assert_eq!((source.term_additions, source.assertion_additions), (2, 2));
    assert_eq!(source.last.n, 4);
    // Under 3 -> 1 the triple (0,3,1) collapses and is dropped; (0,1,2) stays.
    assert_eq!(source.last.filled, vec![(0, 1, 2)]);
    assert_eq!(pt::way_round(2, 0, 1), (0, 1, 2));
    assert_eq!(pt::way_round(1, 2, 0), (0, 1, 2));
    // Every prefix agrees, and a refused event aborts both runs.
    for cut in 0..=events.len() {
        assert_eq!(
            pt::execute(pt::matrix_push, &start, &events[..cut]).unwrap(),
            pt::execute(pt::fiber_push, &start, &events[..cut]).unwrap()
        );
    }
    let refusing = [AddTerm, Remove(R, 0, 2), AddTerm];
    assert_eq!(pt::execute(pt::fiber_push, &start, &refusing).unwrap(), None);
    assert_eq!(pt::execute(pt::matrix_push, &start, &refusing).unwrap(), None);
}

fn transposed_push(
    vertices: &[usize],
    q: &dyn Fn(usize) -> usize,
    table: &pt::Table,
    i: usize,
    j: usize,
) -> Result<u64, &'static str> {
    pt::fiber_push(vertices, q, table, j, i)
}

#[test]
fn tfq_0628_mutation_wrong_pair_transport_changes_the_trace() {
    use pt::Change::*;
    let start = state3();
    // A transport that swaps the two endpoints is detected by the same comparison.
    let events = [Identify(0, 1)];
    let wrong = pt::execute(transposed_push, &start, &events).unwrap().unwrap();
    let source = pt::execute(pt::fiber_push, &start, &events).unwrap().unwrap();
    assert_ne!(wrong, source);
    assert_eq!(wrong.occurrences, source.occurrences);
    assert_ne!(wrong.last.r, source.last.r);
    assert!(pt::State::new(2, vec![vec![0]], vec![vec![0, 0], vec![0, 0]], vec![]).is_err());
}

// ===========================================================================
// TFQ-0657 GenerativeHistoryCompression
// ===========================================================================

/// Two objects; generators a : 0 -> 0, b : 0 -> 1, c : 1 -> 0.
fn graph() -> hi::Signature {
    hi::Signature::new(2, vec![(0, 0), (0, 1), (1, 0)]).unwrap()
}

#[test]
fn tfq_0657_path_composition_laws() {
    let s = graph();
    let paths = s.paths(2).unwrap();
    assert_eq!(paths.len(), 2 + 3 + 5);
    for p in &paths {
        // Path.nil_comp, Path.comp_nil
        assert_eq!(s.comp(&s.nil(p.source).unwrap(), p).unwrap(), *p);
        assert_eq!(s.comp(p, &s.nil(p.target).unwrap()).unwrap(), *p);
        for q in paths.iter().filter(|q| q.source == p.target) {
            for r in paths.iter().filter(|r| r.source == q.target) {
                // Path.comp_assoc
                assert_eq!(
                    s.comp(&s.comp(p, q).unwrap(), r).unwrap(),
                    s.comp(p, &s.comp(q, r).unwrap()).unwrap()
                );
            }
        }
    }
}

#[test]
fn tfq_0657_replay_and_transition_events() {
    let step = vec![vec![Some(1), None], vec![Some(2), Some(0)], vec![None, Some(2)]];
    let (sig, event_of) = hi::transition_signature(&step).unwrap();
    assert_eq!(sig.gens, vec![(0, 1), (1, 2), (1, 0), (2, 2)]);
    let events = |p: &hi::Path| -> Vec<usize> { p.edges.iter().map(|&e| event_of[e]).collect() };
    let paths = sig.paths(3).unwrap();
    for p in &paths {
        // replay_transitionEvents
        assert_eq!(hi::replay(&step, &events(p), p.source), Ok(Some(p.target)));
        for q in paths.iter().filter(|q| q.source == p.target) {
            // transitionEvents_comp
            let joined = sig.comp(p, q).unwrap();
            assert_eq!(events(&joined), [events(p), events(q)].concat());
        }
    }
    // A refused event has no replay, hence no typed history.
    assert_eq!(hi::replay(&step, &[0, 0, 0], 0), Ok(None));
}

#[test]
fn tfq_0657_fold_comp_and_uniqueness() {
    let s = graph();
    let weight = [5i64, -2, 11];
    let paths = s.paths(3).unwrap();
    // Two interpretations: integer weights under addition and edge words under concatenation.
    let total = |p: &hi::Path| s.fold(p, |_| 0i64, |a, b| a + b, |e| weight[e]).unwrap();
    let word = |p: &hi::Path| {
        s.fold(p, |_| Vec::new(), |a: &Vec<usize>, b: &Vec<usize>| [a.as_slice(), b.as_slice()].concat(), |e| vec![e])
            .unwrap()
    };
    for p in &paths {
        // Path.fold_unique: a left-to-right evaluation satisfying the same recursion agrees.
        assert_eq!(total(p), p.edges.iter().map(|&e| weight[e]).sum::<i64>());
        assert_eq!(word(p), p.edges);
        for q in paths.iter().filter(|q| q.source == p.target) {
            // Path.fold_comp
            let joined = s.comp(p, q).unwrap();
            assert_eq!(total(&joined), total(p) + total(q));
            assert_eq!(word(&joined), [word(p), word(q)].concat());
        }
    }
}

/// Number of `a` edges modulo 2: invariant under every context.
fn parity_question(p: &hi::Path) -> u64 {
    (p.edges.iter().filter(|&&e| e == 0).count() % 2) as u64
}

/// Does the history contain two consecutive `a` edges? Context-sensitive.
fn double_a_question(p: &hi::Path) -> u64 {
    u64::from(p.edges.windows(2).any(|w| w == [0, 0]))
}

#[test]
fn tfq_0657_context_equivalence_laws() {
    let s = graph();
    let paths = s.paths(2).unwrap();
    let ctx = s.paths(1).unwrap();
    let questions: [&dyn Fn(&hi::Path) -> u64; 2] = [&parity_question, &double_a_question];
    for ask in questions {
        let eq = |p: &hi::Path, q: &hi::Path, bound: usize| s.context_eq(ask, p, q, bound).unwrap();
        for p in &paths {
            // contextEq_refl
            assert!(eq(p, p, 2));
            // compressedAsk_mk: the empty context of the class profile is the answer itself.
            assert_eq!(s.context_profile(ask, p, 2).unwrap()[0], ask(p));
            for q in paths.iter().filter(|q| q.source == p.source && q.target == p.target) {
                // contextEq_symm
                assert_eq!(eq(p, q, 2), eq(q, p, 2));
                if !eq(p, q, 2) {
                    continue;
                }
                // contextEq_preserves_question
                assert_eq!(ask(p), ask(q));
                for r in paths.iter().filter(|r| r.source == p.source && r.target == p.target) {
                    // contextEq_trans
                    if eq(q, r, 2) {
                        assert!(eq(p, r, 2));
                    }
                }
                // contextEq_prefix, contextEq_suffix: one unit of context is spent on u or v.
                for u in ctx.iter().filter(|u| u.target == p.source) {
                    assert!(eq(&s.comp(u, p).unwrap(), &s.comp(u, q).unwrap(), 1));
                }
                for v in ctx.iter().filter(|v| v.source == p.target) {
                    assert!(eq(&s.comp(p, v).unwrap(), &s.comp(q, v).unwrap(), 1));
                }
            }
        }
    }
    // greatest_question_preserving_congruence: "same parity of a" preserves the
    // parity question and is closed under prefixes and suffixes, so it lies
    // inside contextual equivalence.
    let mut related = 0;
    for p in &paths {
        for q in paths.iter().filter(|q| q.source == p.source && q.target == p.target) {
            if parity_question(p) == parity_question(q) {
                related += 1;
                assert!(s.context_eq(&parity_question, p, q, 2).unwrap());
            }
        }
    }
    assert!(related > paths.len());
}

#[test]
fn tfq_0657_vertex_boundary_telescopes() {
    let s = graph();
    for p in &s.paths(4).unwrap() {
        for vertex in 0..2 {
            // Path.vertexBoundary_telescopes
            let ends = i128::from(vertex == p.target) - i128::from(vertex == p.source);
            assert_eq!(s.vertex_boundary(p, vertex), Ok(ends));
        }
    }
    // parallel_comparison_boundary_zero
    let (p, q) = (s.path(0, &[1, 2]).unwrap(), s.path(0, &[0, 0, 0]).unwrap());
    for vertex in 0..2 {
        assert_eq!(s.vertex_boundary(&q, vertex).unwrap() - s.vertex_boundary(&p, vertex).unwrap(), 0);
    }
}

#[test]
fn tfq_0657_mutation_context_separates_equal_current_answers() {
    let s = graph();
    // a and b;c are parallel loops at 0 with the same current answer to the
    // double-a question, but the prefix a separates them: "same current
    // answer" is not prefix-closed and is not inside contextual equivalence.
    let (a, bc) = (s.path(0, &[0]).unwrap(), s.path(0, &[1, 2]).unwrap());
    assert_eq!(double_a_question(&a), double_a_question(&bc));
    assert!(s.context_eq(&double_a_question, &a, &bc, 0).unwrap());
    assert!(!s.context_eq(&double_a_question, &a, &bc, 1).unwrap());
    // Ill-typed histories and incompatible compositions are refused.
    assert!(s.path(0, &[2]).is_err());
    assert!(s.path(0, &[1, 1]).is_err());
    let b = s.path(0, &[1]).unwrap();
    assert!(s.comp(&b, &b).is_err());
    assert!(s.context_eq(&parity_question, &a, &b, 1).is_err());
    assert!(hi::Signature::new(1, vec![(0, 1)]).is_err());
}

// ===========================================================================
// TFQ-0664 NativeFutureCompression, TFQ-0575 WdpBatch3 (general horizon)
// ===========================================================================

/// All count vectors of the given length with entries at most `cap` and total at most `total`.
fn count_vectors(len: usize, cap: usize, total: u64) -> Vec<Vec<u64>> {
    all_maps(len, cap + 1)
        .unwrap()
        .into_iter()
        .map(|v| v.into_iter().map(|e| e as u64).collect::<Vec<u64>>())
        .filter(|v| v.iter().sum::<u64>() <= total)
        .collect()
}

#[test]
fn tfq_0664_sum_laws_and_normalization() {
    let is = [0usize, 1, 2];
    let table = [[3i128, -1, 4], [1, -5, 9], [2, 6, -5]];
    let potential = [7i128, -2, 11];
    let f = |i: usize| table[0][i];
    let g = |i: usize| potential[i];
    let sum = |h: &dyn Fn(usize) -> i128| hi::sum_int(&is, |i| Ok(h(i))).unwrap();
    // sumOn_add, sumOn_sub, sumOn_zero
    assert_eq!(sum(&|i| f(i) + g(i)), sum(&f) + sum(&g));
    assert_eq!(sum(&|i| f(i) - g(i)), sum(&f) - sum(&g));
    assert_eq!(sum(&|_| 0), 0);
    // sumOn_swap
    let double = |order: &[usize]| hi::sum_int(order, |i| hi::sum_int(order, |j| Ok(table[i][j]))).unwrap();
    assert_eq!(
        hi::sum_int(&is, |i| hi::sum_int(&is, |j| Ok(table[i][j]))),
        hi::sum_int(&is, |j| hi::sum_int(&is, |i| Ok(table[i][j])))
    );
    // normalization_preserves_signed_sum
    let normalized =
        hi::sum_int(&is, |i| hi::sum_int(&is, |j| Ok(table[i][j] - potential[i] + potential[j]))).unwrap();
    assert_eq!(normalized, double(&is));
    assert_eq!(double(&is), 14);
    // sumOn_permutation, square_sum_permutation
    assert_eq!(double(&[2, 0, 1]), double(&is));
    assert!(hi::sum_int(&is, |_| Ok(i128::MAX)).is_err());
}

#[test]
fn tfq_0664_clipped_signed_counts_unique_at_bound_four() {
    for len in 1..=3 {
        let vectors = count_vectors(len, 4, 4);
        for sign_bits in all_maps(len, 2).unwrap() {
            let signs = bools(&sign_bits);
            for xs in &vectors {
                let report = hi::count_report(&signs, xs).unwrap();
                // The decoder inverts the clipped report on every admitted count vector.
                let total = hi::signed_sum(&signs, xs).unwrap();
                assert_eq!(hi::decode_clipped(2, &signs, &hi::clipped_at(2, xs), total).as_ref(), Ok(xs));
                for ys in &vectors {
                    // clipped_signed_counts_unique
                    if hi::clipped_at(2, xs) == hi::clipped_at(2, ys) && total == hi::signed_sum(&signs, ys).unwrap() {
                        assert_eq!(xs, ys);
                    }
                    // count_report_injective, unequal_counts_have_separating_observation
                    assert_eq!(report == hi::count_report(&signs, ys).unwrap(), xs == ys);
                }
            }
        }
    }
    for x in 0..8u64 {
        for y in 0..8u64 {
            // two_removal_answers_determine_clip
            if hi::removal_answers(x) == hi::removal_answers(y) {
                assert_eq!(x.min(2), y.min(2));
            }
        }
    }
    // clipped_eq_self_of_sum_le_two
    for xs in count_vectors(3, 2, 2) {
        assert_eq!(hi::clipped_at(2, &xs), xs);
    }
    // bound_five_clipped_collision
    assert_eq!(hi::clipped_at(2, &[2, 3]), hi::clipped_at(2, &[3, 2]));
    assert_eq!(hi::signed_sum(&[true, true], &[2, 3]), hi::signed_sum(&[true, true], &[3, 2]));
    assert_eq!(hi::count_report(&[true, true], &[2, 3]), hi::count_report(&[true, true], &[3, 2]));
}

#[test]
fn tfq_0664_price_monoid() {
    let prices = [(0u64, 0u64), (1, 0), (0, 1), (3, 2)];
    for &p in &prices {
        // priceAdd_zero, zero_priceAdd
        assert_eq!(hi::price_add(p, (0, 0)), Ok(p));
        assert_eq!(hi::price_add((0, 0), p), Ok(p));
        for &q in &prices {
            for &r in &prices {
                // priceAdd_assoc
                assert_eq!(
                    hi::price_add(hi::price_add(p, q).unwrap(), r),
                    hi::price_add(p, hi::price_add(q, r).unwrap())
                );
            }
        }
    }
    assert!(hi::price_add((u64::MAX, 0), (1, 0)).is_err());
}

/// Four states, two actions; states 2 and 3 have the same readouts and offers.
fn layered() -> hi::Layered {
    use hi::Offer::*;
    hi::Layered::new(
        vec![
            vec![Admitted((1, 0), 1), Excluded((0, 1))],
            vec![Admitted((0, 0), 2), Admitted((0, 1), 3)],
            vec![Disabled, Admitted((1, 1), 0)],
            vec![Disabled, Admitted((1, 1), 0)],
        ],
        vec![0, 1, 2, 2],
        vec![0, 0, 1, 1],
    )
    .unwrap()
}

#[test]
fn tfq_0664_layered_signature_projection_reflection_and_lifting() {
    let m = layered();
    for h in 0..3 {
        for s in 0..4 {
            let hi::Sig::Node(present, offers) = m.signature(h + 1, s).unwrap() else { panic!("node expected") };
            assert_eq!(present, m.present[s]);
            for a in 0..2 {
                // step_projection and step_reflection: the signature edge is
                // admitted exactly when the step is, with the same price and
                // the signature of the successor.
                match (&m.step[s][a], &offers[a]) {
                    (hi::Offer::Admitted(p, t), hi::Offer::Admitted(sp, child)) => {
                        assert_eq!(p, sp);
                        assert_eq!(*child, m.signature(h, *t).unwrap());
                    }
                    (hi::Offer::Excluded(p), hi::Offer::Excluded(sp)) => assert_eq!(p, sp),
                    (hi::Offer::Disabled, hi::Offer::Disabled) => {}
                    other => panic!("offer outcome changed: {other:?}"),
                }
            }
        }
    }
    let mut admitted_paths = 0;
    for actions in words(3, 2) {
        for s in 0..4 {
            for remaining in 0..2 {
                let source = m.signature(remaining + actions.len(), s).unwrap();
                let layer = hi::layer_path(&source, &actions).unwrap().map(|(p, sig)| (p, sig.clone()));
                // project_fine_path, layer_path_length
                let fine = m.fine_path(s, &actions).unwrap();
                admitted_paths += usize::from(fine.is_some());
                assert_eq!(layer, fine.map(|(p, t)| (p, m.signature(remaining, t).unwrap())));
                // lift_layer_path: from any state with the same signature the
                // layer path lifts with the same price and target signature.
                for other in 0..4 {
                    if m.signature(remaining + actions.len(), other).unwrap() == source {
                        let lifted = m.fine_path(other, &actions).unwrap();
                        assert_eq!(lifted.map(|(p, t)| (p, m.signature(remaining, t).unwrap())), layer);
                    }
                }
            }
        }
    }
    assert!(admitted_paths > 20);
    assert_eq!(m.signature(2, 2), m.signature(2, 3));
    // fine_path_append, layer_path_append, fine_path_deterministic
    for left in words(2, 2) {
        for right in words(2, 2) {
            for s in 0..4 {
                let whole = m.fine_path(s, &[left.as_slice(), right.as_slice()].concat()).unwrap();
                let split = m.fine_path(s, &left).unwrap().and_then(|(p, t)| {
                    m.fine_path(t, &right).unwrap().map(|(q, u)| (hi::price_add(p, q).unwrap(), u))
                });
                assert_eq!(whole, split);
            }
        }
    }
    // lifted_empty_path_is_identity
    assert_eq!(m.fine_path(1, &[]), Ok(Some(((0, 0), 1))));
    // zero_price_step_retains_occurrence: a zero-price step is still one occurrence.
    assert_eq!(m.fine_path(1, &[0]), Ok(Some(((0, 0), 2))));
    // horizon_two_composition_bound: no layer path of length three at horizon two.
    for s in 0..4 {
        let source = m.signature(2, s).unwrap();
        for actions in all_maps(3, 2).unwrap() {
            assert_eq!(hi::layer_path(&source, &actions).unwrap(), None);
        }
    }
    assert_eq!(m.fine_path(0, &[0, 1, 1]).unwrap(), Some(((2, 2), 0)));
}

#[test]
fn tfq_0664_mutation_inconsistent_report_and_dropped_answers() {
    let signs = [true, false, true];
    // A report whose signed total does not match its caps is refused.
    assert!(hi::decode_clipped(2, &signs, &[2, 1, 0], 0).is_err());
    assert!(hi::decode_clipped(2, &signs, &[3, 0, 0], 3).is_err());
    assert_eq!(hi::decode_clipped(2, &signs, &[2, 1, 0], 2), Ok(vec![3, 1, 0]));
    // Dropping the removal answers leaves a non-injective report already within the bound.
    assert_eq!(hi::signed_sum(&signs, &[1, 0, 1]), hi::signed_sum(&signs, &[2, 0, 0]));
    assert_ne!(hi::count_report(&signs, &[1, 0, 1]), hi::count_report(&signs, &[2, 0, 0]));
    // Changing one offer outcome changes the signature at horizon one.
    let mut altered = layered();
    altered.step[3][0] = hi::Offer::Excluded((0, 0));
    assert_ne!(altered.signature(1, 2), altered.signature(1, 3));
    assert!(hi::Layered::new(vec![vec![hi::Offer::Admitted((0, 0), 1)]], vec![0], vec![0]).is_err());
}

#[test]
fn tfq_0575_clipped_counts_injective_exactly_up_to_twice_the_horizon() {
    for h in 0..=3u64 {
        for len in 2..=3 {
            let vectors = count_vectors(len, 2 * h as usize, 2 * h);
            for sign_bits in all_maps(len, 2).unwrap() {
                let signs = bools(&sign_bits);
                for xs in &vectors {
                    let total = hi::signed_sum(&signs, xs).unwrap();
                    let caps = hi::clipped_at(h, xs);
                    assert_eq!(hi::decode_clipped(h, &signs, &caps, total).as_ref(), Ok(xs));
                    for ys in &vectors {
                        // general_horizon_clipped_signed_counts_unique
                        if caps == hi::clipped_at(h, ys) && total == hi::signed_sum(&signs, ys).unwrap() {
                            assert_eq!(xs, ys);
                        }
                    }
                    // clippedAt_eq_self_of_sum_le
                    if hi::nat_sum(xs).unwrap() <= h {
                        assert_eq!(&caps, xs);
                    }
                }
            }
        }
    }
    // general_horizon_sharp_collision: at total 2h + 1 the report collides, for every h.
    for h in 0..200u64 {
        let (xs, ys) = ([h, h + 1], [h + 1, h]);
        assert_eq!(hi::clipped_at(h, &xs), hi::clipped_at(h, &ys));
        assert_eq!(hi::signed_sum(&[true, true], &xs), hi::signed_sum(&[true, true], &ys));
        assert_ne!(xs, ys);
        assert_eq!(hi::nat_sum(&xs), Ok(2 * h + 1));
    }
    // general_horizon_composition_bound: at horizon h no layer path is longer than h.
    let m = layered();
    for h in 0..=3usize {
        let source = m.signature(h, 1).unwrap();
        for actions in all_maps(h + 1, 2).unwrap() {
            assert_eq!(hi::layer_path(&source, &actions).unwrap(), None);
        }
    }
}

#[test]
fn tfq_0575_mutation_decoder_refuses_counts_above_the_bound() {
    // [h, h+1] has total 2h + 1: its report decodes to nothing admitted.
    for h in 1..6u64 {
        let xs = [h, h + 1];
        let total = hi::signed_sum(&[true, true], &xs).unwrap();
        assert!(hi::decode_clipped(h, &[true, true], &hi::clipped_at(h, &xs), total).is_err());
    }
    assert!(hi::decode_clipped(2, &[true], &[1, 1], 2).is_err());
}

// ===========================================================================
// TFQ-0571 WdpBatch2 (sharp observer completion)
// ===========================================================================

fn e(i: usize) -> Vec<i128> {
    (0..4).map(|j| i128::from(i == j)).collect()
}

#[test]
fn tfq_0571_completion_dimension_bounds_from_matrices() {
    // V = Q^4, observer row e0 (kernel K = <e1, e2, e3>), R = <e1, e3>, B = <e1, e2>.
    let (q, r, b, rb) = (vec![e(0)], vec![e(1), e(3)], vec![e(1), e(2)], vec![e(1)]);
    // Completion rows e1, e3: raw-sound on R and quotient-sound modulo B.
    let pkg = hi::CompletionDimensionPackage::from_matrices(4, &q, &[e(1), e(3)], &r, &b, &rb).unwrap();
    assert_eq!(
        pkg,
        hi::CompletionDimensionPackage { m: 2, dim_k: 3, dim_kb: 2, dim_rk: 2, dim_rkb: 1, dim_kl: 1, dim_rkl: 0 }
    );
    // raw_completion_lower_bound, quotient_completion_lower_bound,
    // sharp_joint_completion_lower_bound: all three hold and the joint one is attained.
    assert_eq!(pkg.raw_bound_holds(), Ok(true));
    assert_eq!(pkg.quotient_bound_holds(), Ok(true));
    assert_eq!(pkg.joint_bound_holds(), Ok(true));
    assert_eq!((pkg.raw_minimum(), pkg.quotient_minimum(), pkg.joint_minimum()), (2, 1, 2));
    assert_eq!(pkg.joint_minimum(), pkg.m);
    // sharp_joint_gap_identity
    assert_eq!(pkg.raw_minimum() + pkg.quotient_minimum() - pkg.joint_minimum(), pkg.gap());
    assert_eq!(pkg.gap(), 1);
    // The three bounds over every package with dimensions up to 3 (the Lean
    // theorems, with their hypotheses as the refusal conditions).
    let mut packages = 0;
    for d in all_maps(7, 4).unwrap() {
        let Ok(p) = hi::CompletionDimensionPackage::new(d[0], d[1], d[2], d[3], d[4], d[5], d[6]) else { continue };
        packages += 1;
        for bound in [p.raw_bound_holds(), p.quotient_bound_holds(), p.joint_bound_holds()] {
            assert_ne!(bound, Ok(false));
        }
        assert_eq!(p.raw_minimum() + p.quotient_minimum() - p.joint_minimum(), p.gap());
        // equal_image_regime_reduction
        if p.dim_rkb == p.dim_kb {
            assert_eq!(p.joint_minimum(), p.dim_k);
        }
        if p.dim_rkb == p.dim_rk {
            assert_eq!(p.gap(), 0);
        }
    }
    assert!(packages > 100);
    // sharp_observer_completion_formula_gen_wdp_70
    for dim in 0..6 {
        for kernel in 0..=dim {
            let rows = hi::observer_completion_rows(dim, kernel).unwrap();
            assert_eq!(rows + kernel, dim);
        }
    }
    // native_repair_realization_iff_preimage: Ds' u = (0,0), Dr' 1 = (0,1).
    assert_eq!(hi::native_preimage(&[(0i64, 0i64)], &(0, 1)), None);
    assert_eq!(hi::native_preimage(&[(0i64, 0i64), (0, 1)], &(0, 1)), Some(1));
    // The rank kernel behind the dimensions.
    assert_eq!(rank(&[vec![1, 2, 3], vec![2, 4, 6], vec![0, 1, 1]]), Ok(2));
    assert_eq!(rank(&[vec![2, 1], vec![1, 3]]), Ok(2));
}

#[test]
fn tfq_0571_mutation_one_row_completion_is_not_jointly_sound() {
    let (q, r, b, rb) = (vec![e(0)], vec![e(1), e(3)], vec![e(1), e(2)], vec![e(1)]);
    // One row cannot be both raw-sound and quotient-sound here: m = 1 < 2.
    let pkg = hi::CompletionDimensionPackage::from_matrices(4, &q, &[e(1)], &r, &b, &rb).unwrap();
    assert_eq!(pkg.m, 1);
    assert!(pkg.joint_bound_holds().is_err());
    assert!(pkg.raw_bound_holds().is_err()); // e3 lies in R, K and L
    // A wrong declared intersection is refused, as is an impossible package.
    assert!(hi::CompletionDimensionPackage::from_matrices(4, &q, &[e(1)], &r, &b, &[e(2)]).is_err());
    assert!(hi::CompletionDimensionPackage::new(0, 3, 2, 2, 1, 1, 0).is_err());
    assert!(hi::observer_completion_rows(1, 2).is_err());
}

// ===========================================================================
// TFQ-0573 WdpBatch3 (eight-state realizable observation)
// ===========================================================================

#[test]
fn tfq_0573_eight_state_disturb_restore_recovers_the_future_class() {
    for branch in [false, true] {
        for val in [false, true] {
            let s0 = hi::EightState { branch, val, mode: false };
            let s1 = hi::flip_read_step(s0);
            let (s2, recovered, cost) = hi::disturb_read_restore(s0).unwrap();
            // eight_state_realizable_observation_gen_wdp_71
            assert_eq!(s2, s0);
            assert_eq!(recovered, hi::future_class(s0));
            assert_eq!(hi::future_class(s2), hi::future_class(s0));
            assert_ne!(hi::future_class(s1), hi::future_class(s0));
            // 15/4 < 4 < 6 in quarter units, for these three declared policies.
            assert_eq!(cost, 15);
            assert_eq!(hi::COST_READ_BRANCH + hi::COST_READ_COND, 16);
            assert!(cost < hi::COST_READ_BRANCH + hi::COST_READ_COND);
            assert!(hi::COST_READ_BRANCH + hi::COST_READ_COND < hi::COST_READ_ALL);
        }
    }
}

#[test]
fn tfq_0573_handoff_class_is_unique_on_nonempty_pairs() {
    // obs_decoder_unique_on_nonempty
    let k = [0u8, 0, 1, 1];
    assert_eq!(hi::handoff_class(&k, &[(0, 1), (1, 0), (0, 0)]), Ok(Some(0)));
    assert_eq!(hi::handoff_class(&k, &[(2, 3)]), Ok(Some(1)));
    // On the empty relation every class is vacuously good: nothing is decoded.
    assert_eq!(hi::handoff_class(&k, &[]), Ok(None));
}

#[test]
fn tfq_0573_mutation_wrong_restore_or_wrong_reader() {
    for val in [false, true] {
        let s0 = hi::EightState { branch: false, val, mode: false };
        let s1 = hi::flip_read_step(s0);
        // Restoring the mode without flipping the branch back does not return to s0.
        let wrong = hi::EightState { mode: false, ..s1 };
        assert_ne!(wrong, s0);
        // The reader of the original branch reads nothing after the flip.
        assert!(!hi::read_a(s1));
    }
    let s0 = hi::EightState { branch: false, val: true, mode: false };
    assert_ne!((false, hi::read_a(hi::flip_read_step(s0))), hi::future_class(s0));
    assert!(hi::disturb_read_restore(hi::EightState { branch: false, val: true, mode: true }).is_err());
    assert!(hi::handoff_class(&[0u8, 1], &[(0, 1)]).is_err());
    assert!(hi::handoff_class(&[0u8, 1], &[(0, 0), (1, 1)]).is_err());
}

// ---------------------------------------------------------------------------
// Shared helper checks (used by every group above).
// ---------------------------------------------------------------------------

#[test]
fn finite_helpers_refuse_mismatched_carriers() {
    assert!(fiber_constant(&[0, 1], &[0]).is_err());
    assert!(factor_through(&[0, 0], &[1, 2]).is_err());
    assert_eq!(all_maps(2, 3).unwrap().len(), 9);
    assert!(all_maps(40, 2).is_err());
    assert_eq!(canonical(&[5, 5, 2, 5, 9]), vec![0, 0, 1, 0, 2]);
}

// ---------------------------------------------------------------------------
// DER-600 (OmegaCodex.Presentation): two-presentation sameness, decided by
// refinement on the n x m product table. Finite checks only.
// ---------------------------------------------------------------------------
mod der_600 {
    use omega_codex_kernels::presentation::sameness::{
        all_words_agree, brute_force_distinguish, decide_same, lookup_budget, rounds, FinPres,
    };

    fn parity(n: usize) -> FinPres {
        FinPres::new(n, vec![(0..n).map(|x| (x + 1) % n).collect()], (0..n).map(|x| (x % 2) as u64).collect()).unwrap()
    }
    fn is_three4() -> FinPres {
        FinPres::new(4, vec![(0..4).map(|x| (x + 1) % 4).collect()], (0..4).map(|x| (x == 3) as u64).collect()).unwrap()
    }

    /// Every presentation on `n` states over `k` contexts with Bool readouts.
    fn all_pres(n: usize, k: usize) -> Vec<FinPres> {
        let rows: Vec<Vec<usize>> = {
            let mut out = vec![vec![]];
            for _ in 0..n {
                out = out.into_iter().flat_map(|r: Vec<usize>| (0..n).map(move |t| { let mut r2 = r.clone(); r2.push(t); r2 })).collect();
            }
            out
        };
        let mut acts: Vec<Vec<Vec<usize>>> = vec![vec![]];
        for _ in 0..k {
            acts = acts.into_iter().flat_map(|a| rows.iter().map(move |r| { let mut a2 = a.clone(); a2.push(r.clone()); a2 })).collect();
        }
        let mut out = Vec::new();
        for a in &acts {
            for mask in 0..(1u64 << n) {
                out.push(FinPres::new(n, a.clone(), (0..n).map(|x| (mask >> x) & 1).collect()).unwrap());
            }
        }
        out
    }

    #[test]
    fn der_600_parity2_same_parity4() {
        let r = decide_same(&parity(2), &parity(4), 0, 0).unwrap();
        assert!(r.same);
        assert!(all_words_agree(&parity(2), &parity(4), 0, 0, 8));
    }

    #[test]
    fn der_600_parity2_not_same_is_three4_with_one_letter_word() {
        let (a, b) = (parity(2), is_three4());
        assert!(!decide_same(&a, &b, 0, 0).unwrap().same);
        assert_eq!(a.emit(0, &[0]), 1);
        assert_eq!(b.emit(0, &[0]), 0);
        assert_eq!(brute_force_distinguish(&a, &b, 0, 0, 8), Some(vec![0]));
    }

    #[test]
    fn der_600_different_carrier_sizes_mod3_against_mod6() {
        let a = FinPres::new(3, vec![(0..3).map(|x| (x + 1) % 3).collect()], vec![1, 0, 0]).unwrap();
        let b = FinPres::new(6, vec![(0..6).map(|x| (x + 1) % 6).collect()], (0..6).map(|x| (x % 3 == 0) as u64).collect()).unwrap();
        for y in 0..6 {
            let r = decide_same(&a, &b, 0, y).unwrap();
            assert_eq!(r.same, y % 3 == 0);
            assert_eq!(r.same, all_words_agree(&a, &b, 0, y, 18));
        }
    }

    #[test]
    fn der_600_instrumented_counts_match_lean_expressions() {
        for (a, b) in [(parity(2), parity(4)), (parity(2), is_three4()), (parity(3), parity(5))] {
            let r = decide_same(&a, &b, 0, 0).unwrap();
            let (n, m, k) = (a.n, b.n, a.contexts());
            assert_eq!(r.rounds_executed, rounds(n, m));
            assert_eq!(r.readout_comparisons, n * m); // Lean readoutComparisons_eq
            assert_eq!(r.table_lookups, lookup_budget(n, m, k)); // this code, no short-circuit
            assert!(r.readout_comparisons + r.table_lookups <= n * m * (n * m * (1 + k))); // price_total shape
            assert!(r.first_stable_round <= rounds(n, m)); // price_rounds, observed
        }
    }

    /// Declared enumeration: every presentation and start pair for (n, m) = (1, 1), (1, 2), (2, 2) over 2 contexts,
    /// and every pair with n = 3, m = 2 over 1 context, Bool readouts, every start pair.
    /// Checks decideSame_correct (against literal all-words comparison up to n*m) and
    /// distinguishing_word_lt (a shortest difference has length < n*m).
    #[test]
    fn der_600_paired_machine_enumeration_agrees_with_brute_force() {
        let mut cases = 0usize;
        let mut differing = 0usize;
        let groups: [(usize, usize, usize); 4] = [(1, 1, 2), (1, 2, 2), (2, 2, 2), (3, 2, 1)];
        for (n, m, k) in groups {
            let (pa, pb) = (all_pres(n, k), all_pres(m, k));
            for a in &pa {
                for b in &pb {
                    for x in 0..n {
                        for y in 0..m {
                            let r = decide_same(a, b, x, y).unwrap();
                            let far = brute_force_distinguish(a, b, x, y, 4 * n * m);
                            assert_eq!(r.same, far.is_none());
                            assert_eq!(r.same, all_words_agree(a, b, x, y, n * m));
                            if let Some(w) = far {
                                assert!(w.len() < n * m);
                                assert_ne!(a.emit(x, &w), b.emit(y, &w));
                                differing += 1;
                            }
                            cases += 1;
                        }
                    }
                }
            }
        }
        // |pres(n,k)| = n^(n*k) * 2^n: 4 + 2*64*2 + 64*64*4 + 216*16*6.
        assert_eq!(cases, 4 + 256 + 16384 + 20736);
        assert!(differing > 0);
    }

    #[test]
    fn der_600_refuses_mismatched_tables() {
        assert!(FinPres::new(0, vec![], vec![]).is_err());
        assert!(FinPres::new(2, vec![vec![0, 2]], vec![0, 1]).is_err());
        assert!(FinPres::new(2, vec![vec![0]], vec![0, 1]).is_err());
        let a = parity(2);
        let b = FinPres::new(2, vec![vec![1, 0], vec![0, 1]], vec![0, 1]).unwrap();
        assert!(decide_same(&a, &b, 0, 0).is_err());
        assert!(decide_same(&a, &a, 2, 0).is_err());
    }

    /// Mutation: stopping after round 0 (readout equality only) is not a sameness test.
    #[test]
    fn der_600_mutation_zero_rounds_is_wrong_somewhere() {
        let (a, b) = (parity(2), is_three4());
        assert_eq!(a.obs[0], b.obs[0]); // round-0 table says "same" at (0, 0)
        assert!(!decide_same(&a, &b, 0, 0).unwrap().same);
    }
}
