//! Exact coefficient and presentation-boundary regressions from the manuscript review.
use tfqm_classical_action_wave::{cases::gaussian_ensemble_at_rest, laurent::rat, Derivations, Poly, Presentation, PresentationError};

#[test]
fn coordinate_table_is_checked_after_edits() {
    let mut draft = gaussian_ensemble_at_rest().unwrap();
    assert_eq!(
        draft.pres.constants(&["x"]),
        Err(PresentationError::ReservedName { name: "x".into() })
    );
    assert_eq!(draft.pres.derivative("x", "x"), Some(&Poly::one()));
    draft.pres.set_derivative("x", "x", Poly::zero());
    let diagonal = draft.build().unwrap_err();
    assert_eq!(diagonal.describe(), "coordinate_derivative:x:x");
    assert_eq!(
        diagonal,
        PresentationError::CoordinateDerivative { generator: "x".into(), var: "x".into() }
    );
    let mut draft = gaussian_ensemble_at_rest().unwrap();
    draft.pres = draft.pres.with_time_generator();
    draft.pres.set_derivative("t", "x", Poly::one());
    let off_diagonal = draft.build().unwrap_err();
    assert_eq!(off_diagonal.describe(), "coordinate_derivative:t:x");
    assert_eq!(
        off_diagonal,
        PresentationError::CoordinateDerivative { generator: "t".into(), var: "x".into() }
    );
    let mut draft = gaussian_ensemble_at_rest().unwrap();
    draft.pres.set_derivative("G", "xx", Poly::one());
    assert_eq!(
        draft.build().err(),
        Some(PresentationError::NoSuchDerivative { generator: "G".into(), var: "xx".into() })
    );
}

#[test]
fn invalid_entries_leave_existing_declaration_intact() {
    let mut p = Presentation::new(&["x"]).unwrap();
    p.declare("g", &[("x", Poly::one())]).unwrap();
    assert_eq!(
        p.declare("g", &[("xx", Poly::one())]),
        Err(PresentationError::NoSuchDerivative { generator: "g".into(), var: "xx".into() })
    );
    let duplicate = p.declare("g", &[("x", Poly::zero()), ("x", Poly::one())]).unwrap_err();
    assert_eq!(duplicate.describe(), "duplicate_derivative:g:x");
    assert_eq!(
        duplicate,
        PresentationError::DuplicateDerivative { generator: "g".into(), var: "x".into() }
    );
    assert_eq!(
        p.declare("g", &[("x", Poly::zero()), ("xx", Poly::one())]),
        Err(PresentationError::NoSuchDerivative { generator: "g".into(), var: "xx".into() })
    );
    assert_eq!(p.derivative("g", "x"), Some(&Poly::one()));
}

#[test]
fn bounded_potential_has_quartic_jet_and_the_claimed_hessian() {
    // u is the dimensionless coordinate, h = 1/(1+u²).
    let u = Poly::gen("u", 1);
    let h = Poly::gen("h", 1);
    let mut table = Derivations::new();
    table.set("u", "u", Poly::one());
    table.set("h", "u", u.mul(&h.pow(2)).frac(-2, 1));
    let d = |p: &Poly| table.d(p, "u").unwrap();
    let potential = u.pow(4).mul(&h.pow(2));
    let hessian = d(&d(&potential));
    // Clear powers of h using h(1+u²)=1, then compare polynomial identities.
    let denominator = Poly::one().add(&u.pow(2));
    let mut cleared = Poly::zero();
    for (mono, c) in hessian.terms() {
        let exponent = mono.exponent("h");
        assert!((0..=4).contains(&exponent));
        let numerator = Poly::gen("u", mono.exponent("u"));
        cleared = cleared.add(&numerator.mul(&denominator.pow((4-exponent) as u32)).scale(c));
    }
    assert_eq!(cleared, u.pow(2).mul(&Poly::one().sub(&u.pow(2))).frac(12, 1));
    let at = [("u".into(), rat(0,1).unwrap()), ("h".into(), rat(1,1).unwrap())].into();
    for (derivative, expected) in [(hessian.clone(), 0), (d(&hessian), 0), (d(&d(&hessian)), 24)] {
        assert_eq!(derivative.eval_complex(&at).unwrap(), (rat(expected,1).unwrap(), rat(0,1).unwrap()));
    }
}

#[test]
fn cubic_coefficient_from_the_variational_forcing() {
    // m=B=1. Integrate each monomial forcing twice with zero initial data.
    let integrate = |k: i64| rat(1,(k+1)*(k+2)).unwrap();
    let w = -integrate(2);
    let z = -rat(3,1).unwrap()*w.clone()*integrate(5);
    let curvature = rat(5,4).unwrap()*w.clone()*w - z*rat(1,2).unwrap();
    assert_eq!(curvature, rat(23,4032).unwrap());
}

#[test]
fn planar_square_map_transforms_the_laplacian_with_its_metric_factor() {
    let u = Poly::gen("u", 1);
    let v = Poly::gen("v", 1);
    let x = u.pow(2).sub(&v.pow(2));
    let y = u.mul(&v).frac(2, 1);
    // f(x,y) = x²y + 2xy² - 3x has Laplacian 2y + 4x.
    let pullback = x.pow(2).mul(&y).add(&x.mul(&y.pow(2)).frac(2, 1)).sub(&x.frac(3, 1));
    let mut table = Derivations::new();
    for coord in ["u", "v"] {
        for generator in ["u", "v"] {
            table.set(generator, coord, if coord == generator { Poly::one() } else { Poly::zero() });
        }
    }
    let second = |axis: &str| table.d(&table.d(&pullback, axis).unwrap(), axis).unwrap();
    let actual = second("u").add(&second("v"));
    let physical = y.frac(2, 1).add(&x.frac(4, 1));
    assert_ne!(actual, physical);
    assert_eq!(actual, u.pow(2).add(&v.pow(2)).frac(4, 1).mul(&physical));
}
