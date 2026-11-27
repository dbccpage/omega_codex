//! The generator i (the imaginary unit) is among the generators of the radial and oscillator properties.
//! Property tests with a small deterministic generator (xorshift64, fixed seeds, no dependency):
//! (1) the normal form keeps its value at random rational points that satisfy the relations;
//! (2) the Leibniz rule D(f g) = D(f) g + f D(g) holds for the derivation table on random products.

use num_rational::BigRational;
use tfqm_classical_action_wave::cases::*;
use tfqm_classical_action_wave::laurent::{rat, Poly};
use tfqm_classical_action_wave::{Assignment, ValidatedPresentation};

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    /// An integer in lo..=hi.
    fn range(&mut self, lo: i64, hi: i64) -> i64 {
        lo + (self.next() % ((hi - lo + 1) as u64)) as i64
    }
}

fn r(n: i64, d: i64) -> BigRational {
    rat(n, d).unwrap()
}

/// A random polynomial: `terms` terms, each a nonzero small coefficient times a monomial whose
/// exponent of each listed generator lies in its range.
fn random_poly(rng: &mut Rng, gens: &[(&str, i64, i64)], terms: usize) -> Poly {
    let mut out = Poly::zero();
    for _ in 0..terms {
        let mut t = Poly::int(rng.range(1, 3) * if rng.range(0, 1) == 0 { 1 } else { -1 });
        for (name, lo, hi) in gens {
            t = t.mul(&Poly::gen(name, rng.range(*lo, *hi)));
        }
        out = out.add(&t);
    }
    out
}

fn same_value_after_normal_form(vp: &ValidatedPresentation, p: &Poly, at: &Assignment) {
    let nf = vp.rewrites().normal_form(p).unwrap();
    assert_eq!(p.eval_complex(at), nf.eval_complex(at), "normal form changed the value of {:?}", p);
}

fn extend(base: &Assignment, items: &[(&str, BigRational)]) -> Assignment {
    let mut out = base.clone();
    for (k, v) in items {
        out.insert(k.to_string(), v.clone());
    }
    out
}

#[test]
fn normal_form_keeps_value_radial_2d() {
    let spec = stationary_outgoing_radial_2d().unwrap().build().unwrap();
    let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
    for _ in 0..40 {
        // r = k^2, q = 1/k, (x, y) = k^2 (3/5, 4/5) or (5/13, 12/13): x^2 + y^2 = r^2.
        let k = r(rng.range(1, 9), rng.range(1, 5));
        let (cx, cy) = if rng.range(0, 1) == 0 { (r(3, 5), r(4, 5)) } else { (r(5, 13), r(12, 13)) };
        let r2 = k.clone() * k.clone();
        let at = extend(
            spec.point(),
            &[
                ("r", r2.clone()),
                ("q", k.recip()),
                ("x", r2.clone() * cx),
                ("y", r2 * cy),
                ("p", r(rng.range(1, 7), rng.range(1, 4))),
                ("m", r(rng.range(1, 7), rng.range(1, 4))),
            ],
        );
        let gens = [("x", 0, 3), ("y", 0, 3), ("q", -3, 3), ("r", -3, 3), ("p", 0, 2), ("i", 0, 5)];
        let p = random_poly(&mut rng, &gens, 5);
        same_value_after_normal_form(spec.pres(), &p, &at);
    }
}

#[test]
fn normal_form_keeps_value_point_hole_3d() {
    let spec = point_hole_3d().unwrap().build().unwrap();
    let mut rng = Rng(0xD1B5_4A32_D192_ED03);
    for _ in 0..40 {
        // (x, y, z) = s (2, 3, 6), r = 7 s.
        let s = r(rng.range(1, 9), rng.range(1, 5));
        let at = extend(
            spec.point(),
            &[
                ("x", s.clone() * r(2, 1)),
                ("y", s.clone() * r(3, 1)),
                ("z", s.clone() * r(6, 1)),
                ("r", s * r(7, 1)),
            ],
        );
        let gens = [("x", 0, 3), ("y", 0, 3), ("z", 0, 4), ("r", -3, 3)];
        let p = random_poly(&mut rng, &gens, 5);
        same_value_after_normal_form(spec.pres(), &p, &at);
    }
}

#[test]
fn normal_form_keeps_value_constant_start() {
    let spec = constant_start_classical_evolution().unwrap().build().unwrap();
    let mut rng = Rng(0x2545_F491_4F6C_DD1D);
    for _ in 0..40 {
        // w = 1/(1 + c x t^2) with c = 3 lambda/(2 m).
        let (x, t) = (r(rng.range(1, 6), rng.range(1, 4)), r(rng.range(1, 6), rng.range(1, 4)));
        let (lam, m) = (r(rng.range(1, 6), rng.range(1, 4)), r(rng.range(1, 6), rng.range(1, 4)));
        let c = r(3, 2) * lam.clone() / m.clone();
        let w = (BigRational::from_integer(1.into()) + c * x.clone() * t.clone() * t.clone()).recip();
        let at = extend(spec.point(), &[("x", x), ("t", t), ("lam", lam), ("m", m), ("w", w)]);
        let gens = [("x", 0, 4), ("t", 0, 5), ("w", 0, 3), ("lam", -1, 2), ("m", -1, 2)];
        let p = random_poly(&mut rng, &gens, 5);
        same_value_after_normal_form(spec.pres(), &p, &at);
    }
}

fn leibniz_holds(vp: &ValidatedPresentation, gens: &[(&str, i64, i64)], seed: u64) {
    let mut rng = Rng(seed);
    for _ in 0..60 {
        let f = random_poly(&mut rng, gens, 3);
        let h = random_poly(&mut rng, gens, 3);
        for var in vp.variables() {
            let lhs = vp.d(&f.mul(&h), &var).unwrap();
            let rhs = vp.d(&f, &var).unwrap().mul(&h).add(&f.mul(&vp.d(&h, &var).unwrap()));
            assert_eq!(lhs, rhs, "Leibniz rule failed for {:?} * {:?} in {}", f, h, var);
        }
    }
}

#[test]
fn leibniz_rule_on_random_products() {
    let radial = stationary_outgoing_radial_2d().unwrap().build().unwrap();
    leibniz_holds(radial.pres(), &[("x", 0, 3), ("y", 0, 3), ("q", -3, 3), ("r", -3, 3), ("t", 0, 2)], 0xA5A5_1234_5678_9ABC);
    let cs = constant_start_classical_evolution().unwrap().build().unwrap();
    leibniz_holds(cs.pres(), &[("x", 0, 3), ("t", 0, 3), ("w", -2, 3), ("lam", -2, 2), ("m", -2, 2)], 0x0123_4567_89AB_CDEF);
    let osc = oscillator_point_source_1d().unwrap().build().unwrap();
    leibniz_holds(osc.pres(), &[("x", 0, 3), ("s", -2, 2), ("c", 0, 3), ("q", -3, 3), ("w", -1, 2), ("i", 0, 3)], 0xFEDC_BA98_7654_3210);
}
