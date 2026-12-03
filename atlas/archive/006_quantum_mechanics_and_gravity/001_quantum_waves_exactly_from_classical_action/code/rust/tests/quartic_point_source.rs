//! Independent check of the central-ray coefficient in the quartic point-source example.
//! For fixed endpoints the action through degree four is the free action minus the
//! integral of the quartic potential on the straight path. Higher degrees vanish
//! under the four endpoint derivatives at the origin.

use tfqm_classical_action_wave::laurent::{rat, Derivations, Poly};

#[test]
fn quartic_endpoint_action_reproduces_the_central_ray_residual() {
    let x = Poly::gen("x", 1);
    let y = Poly::gen("y", 1);
    let s = Poly::gen("s", 1);
    let mut derivatives = Derivations::new();
    for coord in ["x", "y"] {
        for generator in ["x", "y", "s"] {
            let value = if generator == coord {
                Poly::one()
            } else {
                Poly::zero()
            };
            derivatives.set(generator, coord, value);
        }
    }
    let d = |p: &Poly, coord: &str| derivatives.d(p, coord).unwrap();
    let mixed = |p: &Poly| d(&d(p, "x"), "y");

    // D = -S_xy. The free term in D is m/t.
    let free = x.sub(&y).pow(2).frac(1, 2);
    assert_eq!(mixed(&free).neg(), Poly::one());

    // The quartic term in S is -lambda*t times the integral from s=0 to s=1.
    let path = Poly::one().sub(&s).mul(&y).add(&s.mul(&x));
    let integrand = d(&d(&mixed(&path.pow(4)), "x"), "x");
    let mut integral = rat(0, 1).unwrap();
    for (monomial, coefficient) in integrand.terms() {
        assert!(monomial
            .exponents()
            .all(|(name, power)| name == "s" && *power >= 0));
        integral += coefficient * rat(1, monomial.exponent("s") + 1).unwrap();
    }
    // D_xx(0) is lambda*t times this number. Symmetry gives D_x(0)=0.
    assert_eq!(integral, rat(6, 5).unwrap());

    // For a = sqrt(D), a_xx/a = D_xx/(2D). The undoubled residual
    // divided by the wave is hbar^2/(2m) times this curvature.
    let scale = Poly::gen("lambda", 1)
        .mul(&Poly::gen("t", 2))
        .mul(&Poly::gen("hbar", 2))
        .mul(&Poly::gen("m", -2));
    let residual_over_wave = scale.scale(&integral).frac(1, 4);
    assert_eq!(residual_over_wave, scale.frac(3, 10));
}
