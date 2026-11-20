//! Exact witnesses for recovered DAG claims. Include the two self-contained WDP
//! kernels so their original private unit tests also run on this target.
#[allow(dead_code)]
#[path = "../../src/tfqm_import/wdp/derivation_controls/wdp_appw_all_m_inertia.rs"]
mod inertia;
#[allow(dead_code)]
#[path = "../../src/tfqm_import/wdp/po000_exact.rs"]
mod spectrum;

use engine_quantum_physics::stabilizer_code_distance::{
    pauli_string, pauli_weight, StabilizerCode,
};
use engine_solvers::solver_sat_dpll::BooleanOutcome;
use linear_algebra::gauge_pair_transport::{GaugeDescent, GaugePairTransport};
use num_rational::BigRational;

#[test]
fn stabilizer_distance() {
    let cases: &[(&[&str], usize, usize, usize)] = &[
        (
            &[
                "ZZIIIIIII",
                "IZZIIIIII",
                "IIIZZIIII",
                "IIIIZZIII",
                "IIIIIIZZI",
                "IIIIIIIZZ",
                "XXXXXXIII",
                "IIIXXXXXX",
            ],
            9,
            1,
            3,
        ),
        (&["XXXX", "ZZZZ"], 4, 2, 2),
        (
            &[
                "IIIXXXX", "IXXIIXX", "XIXIXIX", "IIIZZZZ", "IZZIIZZ", "ZIZIZIZ",
            ],
            7,
            1,
            3,
        ),
        (&["XZZXI", "IXZZX", "XIXZZ", "ZXIXZ"], 5, 1, 3),
        (&["ZZI", "IZZ"], 3, 1, 1),
        (&["XXXX", "ZZZZ", "YYYY"], 4, 2, 2),
    ];
    for &(generators, n, k, d) in cases {
        let code = StabilizerCode::try_new(
            generators
                .iter()
                .map(|s| pauli_string(s).unwrap())
                .collect(),
        )
        .unwrap();
        let distance = code.distance().unwrap();
        assert_eq!((code.n(), code.k(), distance.distance()), (n, k, d));
        assert!(code.is_logical(distance.witness()).unwrap());
        assert_eq!(pauli_weight(distance.witness()), d);
    }
}

#[test]
fn gradient_descent_criterion() {
    for n in 0..=5 {
        for m in 1_usize..=4 {
            for mut encoding in 0..m.pow(n) {
                let mut image = Vec::new();
                for _ in 0..n {
                    image.push(encoding % m);
                    encoding /= m;
                }
                let map = GaugePairTransport::new(image, m).unwrap();
                let sizes = map.fibers();
                let expected = m <= 2
                    || sizes.iter().filter(|&&v| v != 0).count() <= 1
                    || sizes.iter().all(|&v| v == sizes[0]);
                match map.descent() {
                    GaugeDescent::Descends => assert!(expected),
                    GaugeDescent::Obstructed(w) => {
                        assert!(!expected);
                        assert!(map.verify_obstruction(&w).unwrap());
                    }
                }
            }
        }
    }
}

#[test]
fn rational_sphere_colouring() {
    use theory_of_finite_qm::qm::born_effect_valuation::{
        parity_frame_check, parity_quadratic_system, LinearSystemOutcome, PARITY_WITNESS_RAYS,
    };
    let frames = parity_frame_check(5).unwrap();
    assert!(frames.nonvacuous && frames.all_sum_to_one);
    assert_eq!(frames.values.len(), 2);
    let system = parity_quadratic_system(&PARITY_WITNESS_RAYS).unwrap();
    assert_eq!(system.rays.len(), 6);
    assert_eq!(system.status, LinearSystemOutcome::Inconsistent);
}

#[test]
fn peres_and_cabello() {
    let system = engine_quantum_physics::kochen_specker::peres_33().unwrap();
    assert_eq!(
        (system.rays.len(), system.pairs.len(), system.contexts.len()),
        (33, 72, 16)
    );
    assert!(matches!(
        system.decide(1_000_000).unwrap(),
        BooleanOutcome::Unsat { .. }
    ));
    let w = theory_of_finite_qm::qm::campaigns::gleason::verify_non_psd_cabello_witness();
    assert_eq!(w.trace, BigRational::from_integer(1.into()));
    assert_eq!(w.ray_expectations.len(), 18);
    assert!(
        w.all_expectations_in_unit_interval && w.all_contexts_sum_to_one && w.eigenvector_verified
    );
    assert_eq!(
        w.negative_eigenvalue,
        BigRational::new((-1).into(), 2.into())
    );
}

#[test]
fn helstrom_transport() {
    use engine_number_theory::{cyclotomic::GaussianRat, rational::rq};
    use engine_quantum_physics::{
        difference_transport_channel::DifferenceTransport, trace_norm_certificate::SignCertificate,
    };
    use linear_algebra::exact_field::matrix;
    let diagonal = |a, b| {
        matrix::diagonal(&[GaussianRat::from_rational(a), GaussianRat::from_rational(b)]).unwrap()
    };
    let x = diagonal(rq(1, 1), rq(-1, 1));
    let y = diagonal(rq(-1, 3), rq(1, 3));
    let source = SignCertificate::new(x.clone(), x.clone()).unwrap();
    let target = SignCertificate::new(y.clone(), diagonal(rq(-1, 1), rq(1, 1))).unwrap();
    let transport = DifferenceTransport::new(&source, &target).unwrap();
    assert_eq!(transport.apply(&x).unwrap(), y);
}

#[test]
fn rotation_half_step() {
    use theory_of_finite_qm::qm::discrete_time_stone::{
        commutant_half_step_candidates, has_rational_half_step, r345,
    };
    assert!(commutant_half_step_candidates(&r345())
        .unwrap()
        .roots
        .is_empty());
    let q = |a: i64, b: i64| BigRational::new(a.into(), b.into());
    for (c, s, expected) in [
        (q(3, 5), q(4, 5), false),
        (q(-7, 25), q(24, 25), true),
        (q(-1, 1), q(0, 1), true),
    ] {
        assert_eq!(has_rational_half_step(&c, &s).unwrap(), expected);
    }
}
