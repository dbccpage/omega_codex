//! Exact algebra from Examples 3.7 and 3.8 of doi:10.1098/rspa.2025.0413.
//! Continuum sine completeness and the interface conditions are separate paper terms.

use num_rational::BigRational;
use num_traits::Zero;
use tfqm_classical_action_wave::cases::constant_amplitude_1d;
use tfqm_classical_action_wave::laurent::{rat, Poly, Verdict};
use tfqm_classical_action_wave::wave::residuals;

#[test]
fn reflection_sign_selects_the_sine_product() {
    // u = exp(i*pi*k*x/L), v = exp(i*pi*k*y/L). The four lengths
    // on p. 11 reduce to these terms once exp(2*pi*i*k) = 1.
    let u = Poly::gen("u", 1);
    let v = Poly::gen("v", 1);
    let u_inv = Poly::gen("u", -1);
    let v_inv = Poly::gen("v", -1);
    let direct = u.mul(&v_inv).add(&u_inv.mul(&v));
    let reflected = u_inv.mul(&v_inv).add(&u.mul(&v));
    let cosine_product = u.add(&u_inv).mul(&v.add(&v_inv));
    let sine_product = u.sub(&u_inv).mul(&v.sub(&v_inv)).neg();
    assert_eq!(direct.add(&reflected), cosine_product);
    assert_eq!(direct.sub(&reflected), sine_product);
    assert_ne!(cosine_product, sine_product);
}

#[test]
fn the_printed_box_prefactor_doubles_each_test_mode_at_length_eight() {
    // The product of two sines is even. Its integral on [0,L] is L
    // times its constant Fourier coefficient on the doubled interval.
    let twice_i_sine = |k| Poly::gen("z", k).sub(&Poly::gen("z", -k));
    let length = rat(8, 1).unwrap();
    let printed = rat(1, 2).unwrap(); // sqrt(2/8)
    let kernel = rat(2, 8).unwrap(); // reciprocal squared norm
    for k in 1..=6 {
        for j in 1..=6 {
            let product = twice_i_sine(k).mul(&twice_i_sine(j)).frac(-1, 4);
            assert!(product.poison_error().is_none());
            let constant = product
                .terms()
                .find(|(m, _)| m.is_unit())
                .map_or_else(BigRational::zero, |(_, c)| c.clone());
            let overlap = &length * constant;
            let identity = rat(i64::from(j == k), 1).unwrap();
            assert_eq!(&kernel * &overlap, identity);
            assert_eq!(&printed * &overlap, rat(2, 1).unwrap() * identity);
        }
    }
}

#[test]
fn printed_step_density_system_is_invertible_for_interior_momentum_ratios() {
    // Divide the three equations on p. 12 by their incident momentum
    // factors. Columns are incident, transmitted and reflected density.
    // q = transmitted momentum / incident momentum, with 0 < q < 1.
    let q = Poly::gen("q", 1);
    let one = Poly::one();
    let flux = [one.clone(), one.neg(), q.neg()];
    let first_force = [one.clone(), one.neg(), one.neg()];
    let second_force = [one.clone(), one.add(&q.pow(2)).neg(), one.clone()];
    let minor = |i: usize, j: usize| {
        first_force[i]
            .mul(&second_force[j])
            .sub(&first_force[j].mul(&second_force[i]))
    };
    let determinant = flux[0]
        .mul(&minor(1, 2))
        .sub(&flux[1].mul(&minor(0, 2)))
        .add(&flux[2].mul(&minor(0, 1)));
    assert_eq!(determinant, q.pow(2).mul(&q.sub(&one)));
}

#[test]
fn transmitted_phase_requires_the_potential_energy_on_the_right() {
    let mut branch = constant_amplitude_1d().unwrap();
    branch.pres.constants(&["step"]).unwrap();
    branch.point.insert("step".into(), rat(8, 1).unwrap());
    branch.v = Poly::gen("step", 1);
    let medium = branch.build().unwrap();
    let residual = |phi| residuals(medium.pres(), medium.a(), phi, medium.v()).unwrap();
    let zero = |p: &Poly| assert_eq!(medium.pres().decide(p), Verdict::Zero);

    // The imported engine uses doubled residuals. Amplitude is one here.
    let kinetic_only = residual(medium.phi());
    let twice_step = medium.v().frac(2, 1);
    zero(&kinetic_only.hj.sub(&twice_step));
    zero(&kinetic_only.continuity);
    zero(&kinetic_only.schrodinger_over_e.add(&twice_step));
    assert_eq!(
        kinetic_only
            .schrodinger_over_e
            .eval_complex(medium.point())
            .unwrap(),
        (rat(-16, 1).unwrap(), BigRational::zero())
    );

    let total_energy_phase = medium.phi().sub(&medium.v().mul(&Poly::gen("t", 1)));
    let repaired = residual(&total_energy_phase);
    zero(&repaired.hj);
    zero(&repaired.continuity);
    zero(&repaired.schrodinger_over_e);
}

#[test]
fn matched_step_amplitudes_preserve_value_derivative_and_flux() {
    // Unit incoming amplitude, common time phase. Clear the nonzero
    // denominator (1+q) from r and t before doing polynomial arithmetic.
    let q = Poly::gen("q", 1);
    let denominator = Poly::one().add(&q);
    let reflected = Poly::one().sub(&q);
    let transmitted = Poly::int(2);
    assert_eq!(denominator.add(&reflected), transmitted);
    assert_eq!(denominator.sub(&reflected), q.mul(&transmitted));
    assert_eq!(
        denominator.pow(2),
        reflected.pow(2).add(&q.mul(&transmitted.pow(2)))
    );
}
