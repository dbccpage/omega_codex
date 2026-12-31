use num_traits::{Signed, Zero};
use omega_general_relativity::two_ships::circuit::*;
use omega_general_relativity::two_ships::field::*;
use omega_general_relativity::two_ships::regge::*;

fn m(n: i64, d: i64) -> R {
    rat(n, d)
}

#[test]
fn kernel_identities_hold_as_polynomials() {
    let k = Kernel::build();
    assert!(k.is_hermitian());
    assert!(k.vertex_moves_are_null());
    assert!(k.newtonian_identity());
}

#[test]
fn a_changed_entry_breaks_the_identities() {
    let mut k = Kernel::build();
    let e = *k.h[1][1].keys().next().unwrap();
    *k.h[1][1].get_mut(&e).unwrap() += m(1, 100);
    assert!(!k.vertex_moves_are_null());
    assert!(!k.newtonian_identity());
}

#[test]
fn full_solve_at_generic_wave_vectors() {
    let k = Kernel::build();
    for t in [[m(1, 2), m(0, 1), m(0, 1)], [m(1, 8), m(-1, 3), m(2, 5)], [m(1, 64), m(1, 32), m(0, 1)]] {
        let w = [Cx::int(1), Cx::unit(&t[0]), Cx::unit(&t[1]), Cx::unit(&t[2])];
        let mut j = vec![Cx::int(0); 15];
        j[0] = Cx::int(1);
        let x = k.solve(&w, &j).unwrap();
        let k2 = w[1..].iter().fold(Surd::zero(), |a, c| &a + &(&Surd::int(2) - &c.re.scale(&m(2, 1))));
        assert_eq!(&x[0].re * &k2, Surd::int(-2));
        assert!(x[0].im.is_zero());
    }
}

fn one_plus(site: Site, rest: R, eps: R) -> [Source; 2] {
    [Source::mass(site, rest.clone()), Source::mass(site, rest + eps)]
}

#[test]
fn four_branch_actions_reduce_to_the_lattice_newton_energy() {
    let k = Kernel::build();
    let (a, b) = ([0, 0, 0], [1, 0, 0]);
    let app = |supports| Apparatus {
        supports,
        alice: one_plus(a, m(7, 1), m(1, 2)),
        bob: one_plus(b, m(5, 1), m(1, 3)),
    };
    let bare = branch_energies(&k, 4, &app(Source::default())).unwrap();
    let g = green(4, [1, 0, 0]).unwrap();
    // −4πG ε_A ε_B G(R): rest masses and self-energies drop out
    assert_eq!(bare.mixed(), -(&g * m(1, 6)));
    assert!(bare.mixed().is_negative(), "attraction, so χ > 0");
    let (pa, pb) = bare.source_probe();
    assert_eq!((pa, pb), (bare.mixed(), bare.mixed()));
    // balanced supports change every total and leave the mixed difference alone
    let sup = Source::mass([2, 1, 3], m(11, 1)).plus(&Source::taut_line(4, [0, 2, 2], 0, m(3, 1)));
    let held = branch_energies(&k, 4, &app(sup)).unwrap();
    for i in 0..2 {
        for j in 0..2 {
            assert_ne!(held.e[i][j], bare.e[i][j]);
        }
    }
    assert_eq!(held.mixed(), bare.mixed());
}

#[test]
fn unbalanced_supports_and_boxes_are_refused() {
    let k = Kernel::build();
    let strut = Source { masses: vec![], tensions: vec![([0, 0, 0], 0, m(1, 1))] };
    assert_eq!(static_energy(&k, 4, &strut), Err(ReggeError::SourceNotConserved));
    assert_eq!(static_energy(&k, 5, &strut), Err(ReggeError::UnsupportedBox(5)));
    let bad = Source { masses: vec![], tensions: vec![([0, 0, 0], 3, m(1, 1))] };
    assert_eq!(static_energy(&k, 4, &bad), Err(ReggeError::BadEdge));
}

#[test]
fn a_battery_beside_the_clock_removes_the_effect() {
    let k = Kernel::build();
    let eps = m(1, 1);
    // low: energy in the battery; high: energy in the clock. Total never changes.
    let ship = |clock: Site, battery: Site| {
        [Source::mass(battery, eps.clone()), Source::mass(clock, eps.clone())]
    };
    let run = |ba: Site, bb: Site| {
        let app = Apparatus {
            supports: Source::default(),
            alice: ship([0, 0, 0], ba),
            bob: ship([1, 0, 0], bb),
        };
        branch_energies(&k, 4, &app).unwrap().mixed()
    };
    let g = |r| green(4, r).unwrap();
    assert!(run([0, 0, 0], [1, 0, 0]).is_zero());
    assert!(run([0, 0, 0], [3, 2, 2]).is_zero(), "one local battery is enough");
    // batteries moved away on opposite sides: the four-point difference survives
    let far = run([0, 2, 0], [1, 0, 2]);
    assert_eq!(far, -(g([1, 0, 0]) - g([1, 0, 2]) - g([1, 2, 0]) + g([1, 2, 2])));
    assert!(!far.is_zero());
}

/// Rates are fixed by source–probe runs, then the held-out scores are predicted.
#[test]
fn held_out_scores_from_a_frozen_coefficient() {
    let k = Kernel::build();
    let rate = |r: Site, ea: R, eb: R| {
        let app = Apparatus {
            supports: Source::default(),
            alice: one_plus([0, 0, 0], m(1, 1), ea),
            bob: one_plus(r, m(1, 1), eb),
        };
        -branch_energies(&k, 4, &app).unwrap().source_probe().0
    };
    let near = rate([1, 0, 0], m(1, 1), m(1, 1));
    // freeze: dwell giving half a turn in the calibration geometry
    let t_pi = m(1, 1) / &near;
    let predict = |rate: R, dwell: R| {
        let joint = Cx::phase_pi(&(rate * dwell)).expect("eighth turns");
        score(&run(&itinerary_pulses(Itinerary::AliceTravels), &joint).unwrap().0.rho())
    };
    assert_eq!(predict(near.clone(), t_pi.clone()), Surd::root2(2, 1));
    assert_eq!(predict(near.clone(), &t_pi / m(2, 1)), Surd::root2(1, 1));
    assert_eq!(predict(near.clone(), &t_pi * m(2, 1)), Surd::zero());
    // held out: other gaps at the same frozen dwell
    let half_gap = rate([1, 0, 0], m(1, 2), m(1, 1));
    assert_eq!(predict(half_gap, t_pi.clone()), Surd::root2(1, 1));
    let double = rate([1, 0, 0], m(2, 1), m(2, 1));
    assert_eq!(predict(double, t_pi), Surd::zero());
}

#[test]
fn larger_box_and_mesh() {
    // eight sites a side uses the √2 characters; the answer is rational again
    let k = Kernel::build();
    let pair = Source::mass([0, 0, 0], m(1, 1)).plus(&Source::mass([2, 1, 0], m(1, 1)));
    let one = Source::mass([0, 0, 0], m(1, 1));
    let e = static_energy(&k, 8, &pair).unwrap() - static_energy(&k, 8, &one).unwrap() * m(2, 1);
    assert_eq!(e, -green(8, [2, 1, 0]).unwrap());
    // mesh: fixed wave, spacing shrunk; the bracket closes on one quadratically
    let mut last = m(1, 1);
    for n in [4, 8, 16, 32, 64] {
        let (lo, hi) = continuum_ratio(&m(1, n));
        assert!(lo > m(1, 1) && hi < &m(1, 1) + &last);
        let gap = &hi - m(1, 1);
        assert_eq!(gap, m(1, n * n));
        last = gap * m(11, 10);
    }
}
