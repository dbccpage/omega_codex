use num_traits::Zero;
use omega_general_relativity::two_ships::circuit::*;
use omega_general_relativity::two_ships::field::*;
use omega_general_relativity::two_ships::records::*;
use omega_general_relativity::two_ships::residual::*;
use omega_general_relativity::two_ships::rivals::*;
use omega_general_relativity::two_ships::scales::*;

fn chi(n: i64, d: i64) -> Cx {
    Cx::phase_pi(&rat(n, d)).unwrap()
}
fn state(it: Itinerary, joint: &Cx) -> State {
    run(&itinerary_pulses(it), joint).unwrap().0
}
fn some_phases() -> Vec<Cx> {
    let mut v: Vec<Cx> = (0..8).map(|k| chi(k, 4)).collect();
    v.extend([(1, 3), (-2, 5), (7, 4), (-3, 1)].map(|(n, d)| Cx::unit(&rat(n, d))));
    v
}

#[test]
fn three_photograph_scores() {
    let s = |r: &Rho| score(r);
    assert_eq!(s(&state(Itinerary::AliceTravels, &chi(1, 1)).rho()), Surd::root2(2, 1));
    assert_eq!(s(&state(Itinerary::BobTravels, &chi(1, 1)).rho()), Surd::root2(-2, 1));
    let q = run(&quarter_turn_on_alice(), &chi(1, 1)).unwrap().0;
    assert_eq!(s(&q.rho()), Surd::root2(1, 1));
}

#[test]
fn nulls() {
    for it in [Itinerary::AliceTravels, Itinerary::BobTravels, Itinerary::NobodyTravels] {
        assert_eq!(score(&state(it, &chi(0, 1)).rho()), Surd::zero(), "no interaction");
    }
    for c in some_phases() {
        assert_eq!(score(&state(Itinerary::NobodyTravels, &c).rho()), Surd::zero(), "no aging");
    }
}

#[test]
fn score_law_on_every_phase() {
    for c in some_phases() {
        let u = u_of(&c);
        let two_root2_u = &Surd::root2(2, 1) * &u;
        let a = state(Itinerary::AliceTravels, &c);
        let b = state(Itinerary::BobTravels, &c);
        assert_eq!(score(&a.rho()), two_root2_u);
        assert_eq!(score(&b.rho()), -&two_root2_u);
        assert_eq!(a.concurrence2(), u);
        assert_eq!(b.concurrence2(), u);
        // sign of χ: invisible to the score, visible to one extra setting. On the
        // Alice itinerary ⟨YZ⟩ = +sin χ/2; without the detour it is −sin χ/2.
        let half = c.im.scale(&rat(1, 2));
        assert_eq!(correlator(&a.rho(), 'Y', 'Z'), half);
        let n = state(Itinerary::NobodyTravels, &c);
        assert_eq!(correlator(&n.rho(), 'Y', 'Z'), -&half);
        assert_eq!(score(&state(Itinerary::AliceTravels, &c.conj()).rho()), two_root2_u);
    }
}

#[test]
fn two_ways_to_the_half_score_are_told_apart_by_settings() {
    let quarter = run(&quarter_turn_on_alice(), &chi(1, 1)).unwrap().0.rho();
    let dwell = state(Itinerary::AliceTravels, &chi(1, 2)).rho();
    assert_eq!(score(&quarter), Surd::root2(1, 1));
    assert_eq!(score(&dwell), Surd::root2(1, 1));
    let h = Surd::from(rat(1, 2));
    assert_eq!((correlator(&quarter, 'X', 'Z'), correlator(&quarter, 'Z', 'X')), (Surd::zero(), Surd::one()));
    assert_eq!((correlator(&dwell, 'X', 'Z'), correlator(&dwell, 'Z', 'X')), (-&h, h));
    // the setting-resolved tables differ
    assert_ne!(outcome_table(&quarter, false, false), outcome_table(&dwell, false, false));
}

#[test]
fn retained_records_do_not_see_the_joint_phase() {
    let p = itinerary_pulses(Itinerary::AliceTravels);
    let (s0, l0) = run(&p, &chi(0, 1)).unwrap();
    let (s1, l1) = run(&p, &chi(1, 1)).unwrap();
    assert_eq!(l0, l1);
    assert_eq!(s0.energy_photograph(), s1.energy_photograph());
    assert_eq!(s0.energy_photograph(), [(); 4].map(|_| Surd::from(rat(1, 4))));
    assert_ne!(score(&s0.rho()), score(&s1.rho()));
}

#[test]
fn local_resets_keep_the_mixed_phase_and_move_the_score() {
    for c in some_phases() {
        let base = state(Itinerary::AliceTravels, &c);
        for a in some_phases() {
            let mut p = itinerary_pulses(Itinerary::AliceTravels);
            p.push(Pulse { ship: Ship::Alice, pointer_tick: 2, phase: a.clone() });
            p.push(Pulse { ship: Ship::Bob, pointer_tick: 2, phase: a.conj() });
            let s = run(&p, &c).unwrap().0;
            assert_eq!(s.mixed_product(), base.mixed_product());
            assert_eq!(s.concurrence2(), base.concurrence2());
            assert_eq!(visibility2(&s.rho(), Ship::Alice), visibility2(&base.rho(), Ship::Alice));
        }
    }
}

/// Two readings, no coupling constant: local visibility² plus S/(2√2) is one.
#[test]
fn visibility_and_score_are_linked_without_a_coupling() {
    let linked = |r: &Rho, sh: Ship| &visibility2(r, sh) + &(&score(r) * &Surd::root2(1, 4));
    for c in some_phases() {
        let r = state(Itinerary::AliceTravels, &c).rho();
        for sh in [Ship::Alice, Ship::Bob] {
            assert_eq!(linked(&r, sh), Surd::one());
        }
    }
    // the feedback rival misses it on both ships
    let f = measure_and_feedback(&itinerary_pulses(Itinerary::AliceTravels)).unwrap();
    assert_eq!(linked(&f, Ship::Alice), Surd::from(rat(1, 2)));
    assert_eq!(linked(&f, Ship::Bob), Surd::from(rat(1, 2)));
    // the entangling simulator meets it: the link certifies coherence, not gravity
    let (s, _) = entangling_simulator(&itinerary_pulses(Itinerary::AliceTravels), &chi(3, 4)).unwrap();
    assert_eq!(linked(&s.rho(), Ship::Bob), Surd::one());
}

#[test]
fn rivals() {
    let a = itinerary_pulses(Itinerary::AliceTravels);
    let b = itinerary_pulses(Itinerary::BobTravels);
    let q = quarter_turn_on_alice();
    for p in [&a, &b, &q] {
        assert_eq!(score(&independent_clocks(p).unwrap()), Surd::zero());
    }
    // feedback follows the aging sign and also gives √2 on the quarter-turn run
    let f = |p: &[Pulse]| score(&measure_and_feedback(p).unwrap());
    assert_eq!((f(&a), f(&b), f(&q)), (Surd::root2(1, 1), Surd::root2(-1, 1), Surd::root2(1, 1)));
    // the simulator is the same state on every protocol and phase
    for p in [&a, &b, &q] {
        for c in some_phases() {
            assert_eq!(entangling_simulator(p, &c).unwrap(), run(p, &(&c * &c)).unwrap());
        }
    }
}

/// With trusted analyzers a product state gives |S| ≤ √2, below Bell's 2.
#[test]
fn separable_bound_with_these_analyzers() {
    let pts: Vec<(Surd, Surd)> = some_phases().into_iter().map(|c| (c.re, c.im)).collect();
    let mut best = Surd::zero();
    for (za, xa) in &pts {
        for (zb, xb) in &pts {
            let s = &Surd::root2(1, 1) * &(&(za * xb) - &(xa * zb));
            assert!(s.abs() <= Surd::root2(1, 1));
            best = best.max(s.abs());
        }
    }
    assert_eq!(best, Surd::root2(1, 1));
}

#[test]
fn coherence_budget() {
    let r = state(Itinerary::AliceTravels, &chi(1, 1)).rho();
    for (va, vb) in [(1, 1), (9, 10), (8, 10), (7, 10), (5, 10), (0, 10)] {
        let (va, vb) = (rat(va, if va == 1 { 1 } else { 10 }), rat(vb, if vb == 1 { 1 } else { 10 }));
        let d = dephase(&r, &va, &vb).unwrap();
        assert_eq!(score(&d), Surd::new(rat(0, 1), &va + &vb));
    }
    let eq = |v: i64| score(&dephase(&r, &rat(v, 100), &rat(v, 100)).unwrap());
    assert!(eq(71) > Surd::int(2) && eq(70) < Surd::int(2), "Bell needs coherence above 1/√2");
    assert!(eq(51) > Surd::root2(1, 1) && eq(50) == Surd::root2(1, 1), "witness needs above 1/2");
    assert_eq!(dephase(&r, &rat(2, 1), &rat(1, 1)), Err(CircuitError::CoherenceOutOfRange));
}

#[test]
fn sampled_records_joined_by_trial_id() {
    let tol = rat(1, 5);
    let near = |s: R, t: &Surd| (&Surd::from(s) - t).abs() < Surd::from(tol.clone());
    for (it, target) in [
        (Itinerary::AliceTravels, Surd::root2(2, 1)),
        (Itinerary::BobTravels, Surd::root2(-2, 1)),
        (Itinerary::NobodyTravels, Surd::zero()),
    ] {
        let logs = sample(&state(it, &chi(1, 1)).rho(), 4000, 20261231, None);
        assert!(near(reunion_score(&logs).unwrap(), &target));
        // a reordered log joins to the same score; a duplicated ID is refused
        let mut l2 = logs.clone();
        l2.bob.reverse();
        assert_eq!(reunion_score(&l2), reunion_score(&logs));
        l2.bob[0].id = l2.bob[1].id;
        assert!(reunion_score(&l2).is_err());
    }
    // failures are kept and scored as +1,+1, which lowers S toward 2, never raises it
    let r = state(Itinerary::AliceTravels, &chi(1, 1)).rho();
    let logs = sample(&r, 4000, 20261231, Some(4));
    assert_eq!((logs.alice.len(), logs.failed.len()), (4000, 1000));
    let expected = &Surd::root2(2, 1).scale(&rat(3, 4)) + &Surd::from(rat(1, 2));
    assert!(near(reunion_score(&logs).unwrap(), &expected));
}

#[test]
fn table_is_normalized_with_uniform_marginals_at_pi() {
    let r = state(Itinerary::AliceTravels, &chi(1, 1)).rho();
    for (x, y) in [(false, false), (false, true), (true, false), (true, true)] {
        let t = outcome_table(&r, x, y);
        let h = Surd::from(rat(1, 2));
        assert_eq!(&t[0][0] + &t[0][1], h);
        assert_eq!(&t[0][0] + &t[1][0], h);
        assert_eq!(&t[1][0] + &t[1][1], h);
        assert!(t.iter().flatten().all(|p| *p > Surd::zero()));
    }
}

#[test]
fn archive_triangle_does_not_fix_its_amplitude() {
    // 3/π is the mean phase over a sixth of a turn; a three-step cycle has thirds.
    let six = spread_over_deficit(6, Spread::TwoSphere, 20).unwrap();
    let three = spread_over_deficit(3, Spread::TwoSphere, 20).unwrap();
    let six3 = spread_over_deficit(6, Spread::ThreeSphere, 20).unwrap();
    let within = |i: &omega_general_relativity::alpha_from_topology::Interval, lo, hi| {
        i.lo > rat(lo, 1000) && i.hi < rat(hi, 1000)
    };
    assert!(within(&six, 142_622, 142_623));
    assert!(within(&three, 39_756, 39_758), "{} {}", three.lo, three.hi);
    assert!(within(&six3, 224_030, 224_031), "{} {}", six3.lo, six3.hi);
    let d6 = arc_deficit(6, 20).unwrap();
    let d3 = arc_deficit(3, 20).unwrap();
    assert!(d6.hi < d3.lo);
}

#[test]
fn the_clocks_use_the_same_operation_with_a_two_point_measure() {
    for c in some_phases() {
        let d = partner_bit_deficit(&c);
        assert_eq!(d, u_of(&c));
        let r = state(Itinerary::AliceTravels, &c).rho();
        assert_eq!(&Surd::one() - &visibility2(&r, Ship::Bob), d);
        assert_eq!(score(&r), &Surd::root2(2, 1) * &d);
    }
}

/// Reversing one charge gap gives an electromagnetic and a gravitational reading
/// from one intervention. Free couplings fit both, whatever they are.
#[test]
fn two_free_couplings_fit_the_two_linked_readings() {
    let (e1, e2, q1, q2, s) = (rat(3, 1), rat(5, 1), rat(1, 1), rat(2, 1), rat(7, 1));
    let neg = -&q2;
    for (g, a) in [(rat(1, 9), rat(1, 137)), (rat(2, 7), rat(1, 142)), (rat(0, 1), rat(5, 3))] {
        let plus = two_channel_phase(&g, &a, (&e1, &e2), (&q1, &q2), &s);
        let minus = two_channel_phase(&g, &a, (&e1, &e2), (&q1, &neg), &s);
        assert_eq!(solve_couplings(&plus, &minus, (&e1, &e2), (&q1, &q2), &s), (g, a));
    }
    // four clocks: one shared coupling obeys χ_AB χ_CD = χ_AC χ_BD
    let m = [rat(2, 1), rat(3, 1), rat(5, 1), rat(7, 1)];
    let z = R::zero();
    let c = |i: usize, j: usize| two_channel_phase(&rat(1, 9), &z, (&m[i], &m[j]), (&z, &z), &s);
    assert_eq!(c(0, 1) * c(2, 3), c(0, 2) * c(1, 3));
    // a rival with its own coupling per pair fails it
    assert_ne!(c(0, 1) * rat(2, 1) * c(2, 3), c(0, 2) * c(1, 3));
}

#[test]
fn interaction_time_in_si() {
    let mm = rat(1, 1000);
    // strontium optical clock, 429.228 THz, one millimetre apart
    let sr = gap_of_frequency(&rat(429_228_004_229_873, 1));
    let t = seconds_to_pi(&sr, &sr, &mm);
    let ten = |n: usize| R::from(num_traits::pow(num_bigint::BigInt::from(10), n));
    assert!(t > rat(49, 10) * ten(44) && t < rat(5, 1) * ten(44), "{}", t.to_integer());
    // gap needed for one second and for one Julian year at one millimetre
    let second = gap_product_for(&rat(1, 1), &mm);
    let year = gap_product_for(&rat(31_557_600, 1), &mm);
    assert!(second > rat(40_000_000, 1) && second < rat(40_100_000, 1)); // about 6.3 kJ per clock
    assert!(year > rat(127, 100) && year < rat(1_271, 1000)); // about 1.13 J per clock
    assert_eq!(chi_over_pi(&sr, &sr, &mm, &t), rat(1, 1));
    // quadratic in the gap, linear in the dwell, inverse in the distance
    let two = rat(2, 1);
    assert_eq!(seconds_to_pi(&(&sr * &two), &(&sr * &two), &mm) * rat(4, 1), t);
    assert_eq!(seconds_to_pi(&sr, &sr, &(&mm * &two)), &t * &two);
}
