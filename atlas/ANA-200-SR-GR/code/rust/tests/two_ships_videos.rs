//! Twin-ship films, frame closure, Bell joins and the comparison of comparisons, exact.
use omega_general_relativity::two_ships_videos::*;

fn q(n: i128, d: i128) -> Q {
    Q::new(n, d).unwrap()
}
fn i(n: i128) -> Q {
    Q::int(n)
}
fn leg(k: Q, tau: Q) -> Leg {
    Leg { k, tau }
}

/// Measured rate of a film between two frames: sender ticks per receiver tick.
fn measured_rate(film: &[Frame], from: usize, to: usize) -> Q {
    let df = i(film[to].sender_tick - film[from].sender_tick);
    let dt = film[to].received_at.sub(film[from].received_at).unwrap();
    df.div(dt).unwrap()
}

/// All two-leg reuniting trips out at k1 > 1, back at k2 < 1, small rationals.
fn two_leg_census() -> Vec<Trip> {
    let mut out = Vec::new();
    for a in 2..=6 {
        for b in 1..a {
            for c in 1..=5 {
                for d in (c + 1)..=6 {
                    let (k1, k2) = (q(a, b), q(c, d));
                    // t1 (k1 - 1/k1) = t2 (1/k2 - k2)
                    let r = k2
                        .recip()
                        .unwrap()
                        .sub(k2)
                        .unwrap()
                        .div(k1.sub(k1.recip().unwrap()).unwrap())
                        .unwrap();
                    for t2 in 1..=12 {
                        let t1 = r.mul(i(t2)).unwrap();
                        if let Ok(t) = Trip::new(vec![leg(k1, t1), leg(k2, i(t2))]) {
                            out.push(t);
                        }
                    }
                }
            }
        }
    }
    out
}

#[test]
fn symmetric_counts_and_mismatch() {
    for k in 1..=7 {
        for j in 1..=4 {
            let t = Trip::symmetric(k, j).unwrap();
            assert_eq!(t.home_ticks(), i((k * k + 1) * j));
            assert_eq!(t.trav_ticks(), i(2 * k * j));
            assert_eq!(t.mismatch().unwrap(), i((k - 1) * (k - 1) * j));
        }
    }
}

#[test]
fn hour_and_year_with_exact_calibration() {
    let k = 17532;
    let t = Trip::symmetric(k, 1).unwrap();
    assert_eq!(t.trav_ticks(), i(35064));
    assert_eq!(t.home_ticks(), i(307_371_025));
    assert_eq!(t.mismatch().unwrap(), i(307_335_961));
    // 3600/35064 s per tick: the traveller's elapsed time is exactly one hour
    let sec_per_tick = q(3600, 35064);
    assert_eq!(t.trav_ticks().mul(sec_per_tick).unwrap(), i(3600));
    // home's elapsed time in hours: 307371025 / 35064, between 8766 and 8766.0001
    let hours = t.home_ticks().mul(sec_per_tick).unwrap().div(i(3600)).unwrap();
    assert_eq!(hours, q(307_371_025, 35064));
    assert!(hours > i(8766) && hours < q(87_660_001, 10_000));
    // the traveller films 1 home tick on the way out; home sees the turn at tick k^2
    assert_eq!(t.trav_sees_home_tick(i(1)).unwrap(), i(k));
    assert_eq!(t.home_sees_trav_tick(i(k)).unwrap(), i(k * k));
    assert_eq!(switch_fractions(&t).unwrap().unwrap(), (q(1, 2), q(k * k, k * k + 1)));
}

#[test]
fn films_hold_the_other_clock_and_the_same_doppler_pair() {
    let (k, j) = (3, 2);
    let t = Trip::symmetric(k, j).unwrap();
    let hv = home_video(&t).unwrap();
    let tv = trav_video(&t).unwrap();
    assert_eq!(hv.len() as i128 - 1, 2 * k * j);
    assert_eq!(tv.len() as i128 - 1, (k * k + 1) * j);
    assert_eq!(hv.last().unwrap().received_at, t.home_ticks());
    assert_eq!(tv.last().unwrap().received_at, t.trav_ticks());
    assert!(hv.windows(2).all(|w| w[0].received_at < w[1].received_at));
    assert!(tv.windows(2).all(|w| w[0].received_at < w[1].received_at));
    let half = (k * j) as usize;
    assert_eq!(measured_rate(&hv, 0, half), q(1, k));
    assert_eq!(measured_rate(&hv, half, 2 * half), i(k));
    let first = j as usize;
    assert_eq!(tv[first].received_at, i(k * j));
    assert_eq!(measured_rate(&tv, 0, first), q(1, k));
    assert_eq!(measured_rate(&tv, first, tv.len() - 1), i(k));
    assert_eq!(video_rates(&t).unwrap(), vec![q(1, k), i(k)]);
}

#[test]
fn frame_closure_is_not_the_leg_doppler_product() {
    // reviewer's trip: (k, tau) = (2, 16), (1/3, 9)
    let t = Trip::new(vec![leg(i(2), i(16)), leg(q(1, 3), i(9))]).unwrap();
    assert_eq!(t.corners()[1], (i(32), i(8), i(16)));
    assert_eq!(t.corners()[2], (i(35), i(35), i(25)));
    assert_eq!(t.leg_doppler_product().unwrap(), q(2, 3));
    assert_eq!(t.frame_loop().unwrap(), i(1));
    // every accepted trip in the census closes its frame loop
    let census = two_leg_census();
    assert!(census.len() > 100);
    for trip in &census {
        assert_eq!(trip.frame_loop().unwrap(), i(1));
    }
    // a three-leg trip whose leg product happens to be 1, and one where it is not
    let a = Trip::new(vec![leg(i(2), i(4)), leg(i(1), i(3)), leg(q(1, 2), i(4))]).unwrap();
    assert_eq!((a.home_ticks(), a.trav_ticks()), (i(13), i(11)));
    assert_eq!(a.frame_loop().unwrap(), i(1));
    let b = Trip::new(vec![leg(i(2), i(16)), leg(i(1), i(5)), leg(q(1, 3), i(9))]).unwrap();
    assert_eq!(b.leg_doppler_product().unwrap(), q(2, 3));
    assert_eq!(b.frame_loop().unwrap(), i(1));
    assert_eq!(home_video(&b).unwrap().last().unwrap().received_at, b.home_ticks());
    assert_eq!(trav_video(&b).unwrap().last().unwrap().received_at, b.trav_ticks());
}

#[test]
fn films_alone_decode_the_switch_under_the_sampling_condition() {
    // symmetric trips: films decode exactly the trajectory fractions
    for k in 2..=5 {
        for j in 1..=3 {
            let t = Trip::symmetric(k, j).unwrap();
            assert!(sampling_condition(&t));
            let from_films = switch_fractions_from_films(&t).unwrap().unwrap();
            assert_eq!(from_films, switch_fractions(&t).unwrap().unwrap());
            assert!(from_films.0 < from_films.1);
        }
    }
    // reviewer's sub-tick trip: accepted, but the films hold only the tick-zero frame
    let sub = Trip::new(vec![leg(i(2), q(1, 4)), leg(q(1, 2), q(1, 4))]).unwrap();
    assert_eq!(switch_fractions(&sub).unwrap().unwrap(), (q(1, 2), q(4, 5)));
    assert!(!sampling_condition(&sub));
    assert_eq!(home_video(&sub).unwrap().len(), 1);
    assert_eq!(trav_video(&sub).unwrap().len(), 1);
    assert_eq!(switch_fractions_from_films(&sub).unwrap(), None);
    // reviewer's second trip: both switches visible, but reunion falls after the last
    // sampled frames; the trajectory gives (9/14, 27/32) and the films must refuse
    let late = Trip::new(vec![leg(q(3, 2), i(3)), leg(q(1, 2), q(5, 3))]).unwrap();
    assert_eq!(switch_fractions(&late).unwrap().unwrap(), (q(9, 14), q(27, 32)));
    assert!(!sampling_condition(&late));
    assert_eq!(switch_fractions_from_films(&late).unwrap(), None);
    // stationary trip: no switch to decode, so the condition fails
    for j in 1..=3 {
        let still = Trip::symmetric(1, j).unwrap();
        assert!(!sampling_condition(&still));
        assert_eq!(switch_fractions_from_films(&still).unwrap(), None);
    }
    // asymmetric census: wherever the condition holds, films agree with the
    // trajectory and the turner's switch comes first in its own record
    let mut sampled = 0;
    for trip in two_leg_census() {
        let (ft, fh) = switch_fractions(&trip).unwrap().unwrap();
        assert!(ft < fh, "continuous model: turner first");
        if sampling_condition(&trip) {
            sampled += 1;
            assert_eq!(switch_fractions_from_films(&trip).unwrap(), Some((ft, fh)));
        }
    }
    assert!(sampled >= 20, "{sampled}");
}

#[test]
fn reverse_triangle_and_tick_holonomy_on_the_census() {
    for trip in two_leg_census() {
        assert!(trip.mismatch().unwrap().is_positive());
        assert_eq!(tick_cochain_period(&trip).unwrap(), trip.mismatch().unwrap().neg().unwrap());
    }
}

#[test]
fn no_area_law() {
    let t = Trip::symmetric(2, 1).unwrap();
    let t2 = t.scaled(2).unwrap();
    assert_eq!((t.mismatch().unwrap(), t.area2().unwrap()), (i(1), i(15)));
    assert_eq!((t2.mismatch().unwrap(), t2.area2().unwrap()), (i(2), i(60)));
    let a = Trip::new(vec![leg(q(4, 3), i(10)), leg(q(2, 3), i(7))]).unwrap();
    let b = Trip::new(vec![leg(q(3, 2), i(9)), leg(q(1, 4), i(2))]).unwrap();
    assert_eq!((a.area2().unwrap(), b.area2().unwrap()), (i(105), i(105)));
    assert_eq!((a.mismatch().unwrap(), b.mismatch().unwrap()), (i(1), i(3)));
}

#[test]
fn checked_rationals_refuse_instead_of_panicking() {
    assert_eq!(Q::new(1, 0), Err(ModelError::ZeroDenominator));
    assert_eq!(Q::new(i128::MIN, -1), Err(ModelError::Overflow));
    let h = Q::new(i128::MAX, 2).unwrap();
    // documented bound: the intermediate sum MAX + MAX does not fit, so it is refused
    assert_eq!(h.add(h), Err(ModelError::Overflow));
    assert_eq!(Q::int(i128::MAX).mul(i(2)), Err(ModelError::Overflow));
    // comparison stays exact past the cross-multiplication range
    assert!(h < Q::int(i128::MAX));
    // 1 - 1/MAX > 1 - 1/(MAX-1), decided without overflow
    assert!(Q::new(i128::MAX - 1, i128::MAX).unwrap() > Q::new(i128::MAX - 2, i128::MAX - 1).unwrap());
    // negative limits: same floor, remainder taken without floor*d overflow
    let lo = Q::new(i128::MIN, 3).unwrap();
    let lo1 = Q::new(i128::MIN + 1, 3).unwrap();
    assert!(lo < lo1);
    assert!(lo1 > lo);
    assert_eq!(lo.cmp(&lo), std::cmp::Ordering::Equal);
    assert!(Q::new(i128::MIN + 1, i128::MAX).unwrap() < Q::new(i128::MIN + 2, i128::MAX).unwrap());
    // normalization is enforced: equal values compare and hash equal
    assert_eq!(Q::new(6, -4).unwrap(), q(-3, 2));
    assert_eq!((q(-3, 2).numer(), q(-3, 2).denom()), (-3, 2));
}

#[test]
fn trip_refusals() {
    assert!(matches!(Trip::new(vec![leg(i(2), i(1))]), Err(ModelError::NoReunion { .. })));
    assert_eq!(
        Trip::new(vec![leg(q(1, 2), i(1)), leg(i(2), i(1))]),
        Err(ModelError::LeftOfHome)
    );
    assert_eq!(Trip::new(vec![]), Err(ModelError::EmptyTrip));
    assert_eq!(Trip::new(vec![leg(i(0), i(1))]), Err(ModelError::NonPositiveDoppler));
    assert_eq!(Trip::symmetric(i128::MAX, 2), Err(ModelError::Overflow));
}

fn shuffle<T: Clone>(v: &[T], seed: &mut u64) -> Vec<T> {
    let mut out = v.to_vec();
    for k in (1..out.len()).rev() {
        *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let j = (*seed >> 33) as usize % (k + 1);
        out.swap(k, j);
    }
    out
}

#[test]
fn bell_tables_with_a_fixed_trial_id_join() {
    let trials = eta_sample();
    assert_eq!(trials.len(), 40);
    assert_eq!(chsh(&table(&trials)).unwrap(), q(12, 5));
    let trip = Trip::symmetric(2, 8).unwrap(); // home 40 ticks, traveller 32
    let (home, trav) = schedule(&trip, &trials).unwrap();
    assert!(home.iter().all(|r| r.tick < trip.home_ticks()));
    assert!(trav.iter().all(|r| r.tick < trip.trav_ticks()));
    // the traveller's ticks follow its film of home (light keeps v)
    for (h, b) in home.iter().zip(&trav) {
        assert_eq!(b.tick, trip.trav_sees_home_tick(h.tick).unwrap());
    }
    let joined = join(&home, &trav).unwrap();
    assert_eq!(table(&joined), table(&trials));
    // reorder each local log independently and retimestamp: same table
    let mut seed: u64 = 0x9e37_79b9_7f4a_7c15;
    for round in 0..50 {
        let mut h2 = shuffle(&home, &mut seed);
        let t2 = shuffle(&trav, &mut seed);
        for r in &mut h2 {
            r.tick = r.tick.mul(i(round + 2)).unwrap().add(i(7)).unwrap();
        }
        assert_eq!(table(&join(&h2, &t2).unwrap()), table(&trials), "round {round}");
    }
    // break the join: swap Bob's outcomes between a (0,0,0,0) and a (0,0,1,1) trial
    assert_eq!((trials[0], trials[1]), ((false, false, false, false), (false, false, true, true)));
    let mut broken = trav.clone();
    let (o0, o1) = (broken[0].outcome, broken[1].outcome);
    broken[0].outcome = o1;
    broken[1].outcome = o0;
    let count = |rows: &[LocalRow], s: bool, o: bool| {
        rows.iter().filter(|r| r.setting == s && r.outcome == o).count()
    };
    for s in [false, true] {
        for o in [false, true] {
            assert_eq!(count(&broken, s, o), count(&trav, s, o));
        }
    }
    assert_eq!(chsh(&table(&join(&home, &broken).unwrap())).unwrap(), i(2));
    // refusals
    let mut dup = trav.clone();
    dup[1].id = dup[0].id;
    assert_eq!(join(&home, &dup), Err(ModelError::DuplicateTrialId(0)));
    assert_eq!(join(&home, &trav[1..]), Err(ModelError::TrialCountMismatch));
}

#[test]
fn bell_table_cannot_see_who_aged() {
    let trials = eta_sample();
    let aged = Trip::symmetric(2, 8).unwrap();
    let still = Trip::symmetric(1, 20).unwrap();
    assert_eq!(aged.mismatch().unwrap(), i(8));
    assert_eq!(still.mismatch().unwrap(), i(0));
    let (ha, ta) = schedule(&aged, &trials).unwrap();
    let (hs, ts) = schedule(&still, &trials).unwrap();
    assert_eq!(table(&join(&ha, &ta).unwrap()), table(&join(&hs, &ts).unwrap()));
    let ticks = |rows: &[LocalRow]| rows.iter().map(|r| r.tick).collect::<Vec<_>>();
    assert_ne!(ticks(&ta), ticks(&ts));
}

#[test]
fn eta_table_has_a_rational_quantum_realization() {
    let trials = eta_sample();
    let t = table(&trials);
    let mut total = Q::zero();
    for x in [false, true] {
        for y in [false, true] {
            let mut sum = Q::zero();
            for a in [false, true] {
                for b in [false, true] {
                    let p = quantum_eta_probability(x, y, a, b).unwrap();
                    let cell = (x as usize) << 3 | (y as usize) << 2 | (a as usize) << 1 | (b as usize);
                    assert_eq!(p, q(t[cell] as i128, 10), "cell {x} {y} {a} {b}");
                    sum = sum.add(p).unwrap();
                }
                // Alice's marginal is 1/2 whatever Bob measures
                let pa = quantum_eta_probability(x, y, false, false)
                    .unwrap()
                    .add(quantum_eta_probability(x, y, false, true).unwrap())
                    .unwrap();
                assert_eq!(pa, q(1, 2));
            }
            assert_eq!(sum, i(1));
            total = total.add(sum).unwrap();
        }
    }
    assert_eq!(total, i(4));
}
