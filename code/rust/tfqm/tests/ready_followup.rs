//! Exact computations for the ready queue after OWE-3068.
pub use engine_majorana::{gf2_terminalizer, majorana_fock_algebra, repair_limit, tetron};
#[allow(dead_code)]
#[path = "../../src/tfqm_import/engine/engine_majorana/src/braid_action.rs"]
mod braid;
#[allow(dead_code)]
#[path = "../../src/tfqm_import/engine/engine_majorana/src/harmonic.rs"]
mod harmonic;
#[allow(dead_code)]
#[path = "../../src/tfqm_import/engine/engine_majorana/src/sparse_kitaev.rs"]
mod kitaev;

use num_rational::BigRational as Q;
use num_traits::{One, Zero};

fn q(n: i64, d: i64) -> Q {
    Q::new(n.into(), d.into())
}

#[test]
fn cabello_vertex_census() {
    use engine_quantum_physics::kochen_specker::{CABELLO_18_VECTORS, CABELLO_9_CONTEXTS};
    use tfqm_finite_probability::cabello_certificates::{certify, quadratic};
    let rays = CABELLO_18_VECTORS.iter().map(|r| r.to_vec()).collect();
    let frames = CABELLO_9_CONTEXTS.iter().map(|r| r.to_vec()).collect();
    let c = certify(rays, frames, 48620, 3).unwrap();
    assert_eq!(
        (
            c.basis_supports_examined,
            c.incidence_rank,
            c.projector_span_rank
        ),
        (48620, 9, 10)
    );
    assert_eq!(
        (c.vertices.len(), c.at_minus_half, c.above_minus_quarter),
        (146, 26, 120)
    );
    for v in c.vertices {
        assert_eq!(
            quadratic(&v.representative, &v.negative_vector),
            v.quadratic_value
        );
        assert!(v.quadratic_value < Q::zero());
    }
}

// Reuse the original tests, including their independently constructed adversarial inputs.
#[allow(dead_code)]
#[path = "../../src/tfqm_import/engine/engine_measurement/src/affine_calibration.rs"]
mod calibration;
#[allow(dead_code)]
#[path = "../../src/finite_probability/entropy_exact.rs"]
mod entropy;
#[allow(dead_code)]
#[path = "../../src/finite_probability/pfp_realification_j.rs"]
mod realification;
#[allow(dead_code)]
#[path = "../../src/finite_probability/bell_separator_extension.rs"]
mod separator;
pub use tfqm_finite_probability::{error, joint_table, simplex, stochastic_map};
#[allow(dead_code)]
#[path = "../../src/finite_probability/log_form.rs"]
mod logs;
#[allow(dead_code)]
#[path = "../../src/finite_probability/test_support.rs"]
mod test_support;

#[test]
fn ising_associators() {
    use engine_fusion_categories::{
        catalog,
        fusion_category::{FSymbols, FusionCategory},
        scalar::sqrt_two,
    };
    use engine_general_relativity::spin_foam::ising_f;
    use engine_number_theory::cyclotomic_field::Cyclotomic;
    type K = Cyclotomic<16>;
    let ribbon = catalog::ising::<K>().unwrap();
    let cat = ribbon.braided().category();
    let root = sqrt_two::<K>().unwrap();
    let racah = FSymbols::from_fn(cat.ring(), |[a, b, c, d], e, f| {
        let x = ising_f(a as u8, b as u8, c as u8, d as u8, e as u8, f as u8).unwrap();
        K::one().scale(&x.a).add(&root.scale(&x.b))
    })
    .unwrap();
    let other = FusionCategory::validated(cat.ring().clone(), racah).unwrap();
    assert!(cat.pentagon_defects().is_empty() && other.pentagon_defects().is_empty());
    let mut changed = 0;
    for (labels, _) in cat.f_symbols().blocks() {
        for e in 0..3 {
            for f in 0..3 {
                if cat.f_symbols().entry(*labels, e, f) != other.f_symbols().entry(*labels, e, f) {
                    changed += 1;
                }
            }
        }
    }
    assert_eq!(changed, 6);
    assert_eq!(root.mul(&cat.f_entry([1; 4], 0, 0)), K::one());
    assert_eq!(
        root.mul(&other.f_entry([1; 4], 0, 0)),
        K::one().scale(&q(-1, 1))
    );
}

#[test]
fn maximal_capacity_faces() {
    // The face type of the task permutohedron is an ordered partition. Here the
    // block sizes suffice. Every positive composition occurs as a face type.
    for n in 2..=12 {
        for cuts in 0usize..(1 << (n - 1)) {
            let mut sizes = vec![1];
            for i in 0..n - 1 {
                if cuts & (1 << i) != 0 {
                    sizes.push(1);
                } else {
                    *sizes.last_mut().unwrap() += 1;
                }
            }
            assert_eq!(sizes.iter().all(|&size| size < n), sizes.len() > 1);
        }
    }
}

use engine_sheaf_theory::empirical_presheaf::{EmpiricalModel, ParityCycle, Scenario};

#[test]
fn hull_and_packing() {
    use engine_sheaf_theory::empirical_presheaf::{
        l1_distance_to_convex_hull, verify_l1_defect_receipt,
    };
    let gens = vec![vec![q(0, 1), q(0, 1)], vec![q(1, 1), q(1, 1)]];
    let target = vec![q(1, 1), q(0, 1)];
    let mut receipt = l1_distance_to_convex_hull(&gens, &target, 1000).unwrap();
    assert!(verify_l1_defect_receipt(&gens, &target, &receipt));
    assert_eq!(receipt.defect, Q::one());
    receipt.dual_offset += Q::one();
    assert!(!verify_l1_defect_receipt(&gens, &target, &receipt));
    for (bits, val) in [(vec![0, 0, 0], 1), (vec![0, 0, 1], 0)] {
        let model = ParityCycle::new(bits).unwrap().model().unwrap();
        let mut cert = model.noncontextual_fraction(5000).unwrap();
        assert!(model.verify_noncontextual_fraction(&cert));
        assert_eq!(cert.noncontextual_fraction, q(val, 1));
        cert.noncontextual_fraction += Q::one();
        assert!(!model.verify_noncontextual_fraction(&cert));
    }
}

#[test]
fn cech_coboundary() {
    let bell = Scenario::binary(4, vec![vec![0, 2], vec![0, 3], vec![1, 2], vec![1, 3]]).unwrap();
    assert_eq!(bell.nerve_pairs().len(), 4);
    assert!(bell.nerve_triples().is_empty());
    let distributions = vec![vec![q(1, 2), q(0, 1), q(0, 1), q(1, 2)]; 4];
    let model = EmpiricalModel::new(bell.clone(), distributions.clone()).unwrap();
    let mut omega = bell.delta0(&model.cochain()).unwrap();
    assert!(model.is_no_signalling().unwrap());
    assert!(omega.values().flatten().all(Q::is_zero));
    *omega.get_mut(&(0, 1)).unwrap() = vec![Q::one(); 2];
    let receipt = model.cech_quotient_defect(&omega, 5000).unwrap();
    assert_eq!(*receipt.value(), q(2, 1));
    let mut signalling = distributions;
    signalling[0] = vec![q(1, 1), q(0, 1), q(0, 1), q(0, 1)];
    let bad = EmpiricalModel::new(bell.clone(), signalling).unwrap();
    assert!(!bad.is_no_signalling().unwrap());
    for (edge, delta) in bell.delta0(&bad.cochain()).unwrap() {
        for (w, x) in omega.get_mut(&edge).unwrap().iter_mut().zip(delta) {
            *w += x;
        }
    }
    assert_eq!(
        *model.cech_quotient_defect(&omega, 5000).unwrap().value(),
        q(2, 1)
    );
    let triple = Scenario::binary(4, vec![vec![0, 1], vec![0, 2], vec![0, 3]]).unwrap();
    let alpha = vec![vec![Q::one(); 4], vec![q(2, 1); 4], vec![q(4, 1); 4]];
    let differential = triple.delta0(&alpha).unwrap();
    assert!(differential.values().flatten().any(|x| !x.is_zero()));
    let square = triple.delta1(&differential).unwrap();
    assert_eq!(square.len(), 1);
    assert!(square.values().flatten().all(Q::is_zero));
}

#[test]
fn parity_cycles() {
    let mut cases = 0;
    for n in 3..=5 {
        for word in 0u32..1 << n {
            let bits = (0..n).map(|i| ((word >> i) & 1) as u8).collect();
            let cycle = ParityCycle::new(bits).unwrap();
            let r = cycle.report().unwrap();
            let even = word.count_ones() % 2 == 0;
            assert_eq!(r.global_support, if even { 2 } else { 0 });
            assert_eq!(r.descent.matching_families, 2);
            assert_eq!(r.descent.unique, if even { 2 } else { 0 });
            assert_eq!(r.descent.no_global_extension, if even { 0 } else { 2 });
            let model = cycle.model().unwrap();
            let cert = model.noncontextual_fraction(5000).unwrap();
            assert!(model.verify_noncontextual_fraction(&cert));
            assert_eq!(
                cert.noncontextual_fraction,
                if even { Q::one() } else { Q::zero() }
            );
            cases += 1;
        }
    }
    assert_eq!(cases, 56);
}

#[test]
fn signed_reports() {
    use tfqm_finite_probability::signed_representation::{
        SignedInstrumentQuotient, SignedValuation,
    };
    let w = SignedValuation::from_weights(vec![q(2, 1), q(-1, 1), q(0, 1)]).unwrap();
    assert!(w.report_state(&[0, 0, 1], 2).is_ok());
    assert!(w.report_state(&[0, 1, 1], 2).is_err());
    let b = w
        .expectation_negativity_bound(&[q(1, 1), q(-1, 1), q(1, 1)], Q::one())
        .unwrap();
    assert_eq!((b.expectation, b.upper_bound), (q(3, 1), q(3, 1)));
    let a = vec![
        vec![q(2, 1), q(-1, 1), q(0, 1)],
        vec![q(0, 1), q(1, 1), q(0, 1)],
        vec![q(0, 1), q(0, 1), q(1, 1)],
    ];
    let mut bad = a.clone();
    bad[1] = vec![q(0, 1), q(0, 1), q(1, 1)];
    assert!(SignedInstrumentQuotient::try_new(vec![0, 0, 1], 2, vec![bad]).is_err());
    assert!(SignedInstrumentQuotient::try_new(vec![0, 0, 1], 2, vec![a.clone()]).is_ok());
    assert!(SignedInstrumentQuotient::try_new(vec![0, 1, 2], 3, vec![a]).is_err());
}

#[test]
fn pr_box_completions() {
    use num_traits::Signed;
    let contexts = [(0, 2), (0, 3), (1, 2), (1, 3)];
    let mut mixture = vec![0i64; 16];
    let mut witnesses = 0;
    let mut subcover = vec![0i64; 8];
    let mut sub_witnesses = 0;
    for word in 0..16 {
        let bits = |i: usize| (word >> i) & 1usize;
        let cells: Vec<_> = contexts
            .iter()
            .map(|&(a, b)| 2 * bits(a) + bits(b))
            .collect();
        let misses: Vec<_> = cells
            .iter()
            .enumerate()
            .map(|(i, &cell)| ((cell / 2) ^ (cell % 2)) != usize::from(i == 3))
            .collect();
        let violations = misses.iter().filter(|&&fail| fail).count();
        assert!(violations >= 1); // A Bell functional bounded by 2 on every generator.
        if violations == 1 {
            witnesses += 1;
            for (i, &cell) in cells.iter().enumerate() {
                mixture[4 * i + cell] += 1;
            }
        }
        if !misses[0] && !misses[1] {
            sub_witnesses += 1;
            for (i, &cell) in cells[..2].iter().enumerate() {
                subcover[4 * i + cell] += 1;
            }
        }
    }
    assert_eq!((witnesses, sub_witnesses), (8, 4));
    let pr: Vec<_> = (0usize..16)
        .map(|j| {
            let cell = j % 4;
            if ((cell / 2) ^ (cell % 2)) == usize::from(j / 4 == 3) {
                q(1, 2)
            } else {
                Q::zero()
            }
        })
        .collect();
    let defect: Q = pr
        .iter()
        .zip(mixture)
        .map(|(v, m)| (v - q(m, witnesses)).abs())
        .sum();
    assert_eq!(defect, q(2, 1));
    for (v, m) in pr.iter().zip(subcover) {
        assert_eq!(*v, q(m, sub_witnesses));
    }
    let bell = Scenario::binary(4, contexts.iter().map(|&(a, b)| vec![a, b]).collect()).unwrap();
    let model = EmpiricalModel::new(bell, pr.chunks(4).map(|c| c.to_vec()).collect()).unwrap();
    assert!(model.is_no_signalling().unwrap());
    assert!(model.global_support().unwrap().is_empty());
    assert_eq!(q(2, 1) * &defect, q(4, 1));
    let exact_at_zero = defect.is_zero();
    let exact_below_three = defect < q(3, 1);
    assert_eq!((exact_at_zero, exact_below_three), (false, true));
}
