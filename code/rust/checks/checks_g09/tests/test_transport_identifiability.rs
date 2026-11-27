//! DER-9162. Adapted from the user-supplied transport audit, preserved byte-for-byte
//! under dag/derivations/03_finite_obstruction/transport_identifiability/sources/.
//! Independent matrix arithmetic checks the Lean unit-pair representation.
//! Run: cargo test --offline -p checks_g09 --test test_transport_identifiability
//! Finite tests are receipts for instances, not proofs for all integers.

use std::ops::{Add, Mul, Neg, Sub};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Q {
    n: i128,
    d: i128,
}

fn gcd(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}
fn cmul(a: i128, b: i128) -> i128 {
    a.checked_mul(b).expect("integer overflow")
}
impl Q {
    const ZERO: Self = Self { n: 0, d: 1 };
    const ONE: Self = Self { n: 1, d: 1 };
    fn new(n: i128, d: i128) -> Self {
        assert_ne!(d, 0);
        // All fixtures are far from i128::MIN; checked operations fail closed.
        assert_ne!(n, i128::MIN);
        assert_ne!(d, i128::MIN);
        let g = gcd(n, d);
        let (n, d) = (n / g, d / g);
        if d < 0 {
            Self { n: -n, d: -d }
        } else {
            Self { n, d }
        }
    }
}
impl Add for Q {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        let g = gcd(self.d, rhs.d);
        let l = self.d / g;
        let r = rhs.d / g;
        let n = cmul(self.n, r)
            .checked_add(cmul(rhs.n, l))
            .expect("integer overflow");
        Self::new(n, cmul(l, rhs.d))
    }
}
impl Neg for Q {
    type Output = Self;
    fn neg(self) -> Self {
        Self::new(-self.n, self.d)
    }
}
impl Sub for Q {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        self + (-rhs)
    }
}
impl Mul for Q {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        let g = gcd(self.n, rhs.d);
        let h = gcd(rhs.n, self.d);
        Self::new(cmul(self.n / g, rhs.n / h), cmul(self.d / h, rhs.d / g))
    }
}
fn q(n: i128, d: i128) -> Q {
    Q::new(n, d)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Mat<const N: usize>([[Q; N]; N]);
impl<const N: usize> Mat<N> {
    fn identity() -> Self {
        let mut a = [[Q::ZERO; N]; N];
        for i in 0..N {
            a[i][i] = Q::ONE;
        }
        Self(a)
    }
    fn t(self) -> Self {
        let mut a = [[Q::ZERO; N]; N];
        for i in 0..N {
            for j in 0..N {
                a[i][j] = self.0[j][i];
            }
        }
        Self(a)
    }
    fn mul(self, b: Self) -> Self {
        let mut a = [[Q::ZERO; N]; N];
        for i in 0..N {
            for j in 0..N {
                for k in 0..N {
                    a[i][j] = a[i][j] + self.0[i][k] * b.0[k][j];
                }
            }
        }
        Self(a)
    }
    fn apply(self, x: [Q; N]) -> [Q; N] {
        let mut y = [Q::ZERO; N];
        for i in 0..N {
            for j in 0..N {
                y[i] = y[i] + self.0[i][j] * x[j];
            }
        }
        y
    }
    fn pow_nat(self, n: u32) -> Self {
        let mut out = Self::identity();
        for _ in 0..n {
            out = out.mul(self);
        }
        out
    }
    fn orthogonal(self) -> bool {
        self.t().mul(self) == Self::identity()
    }
    fn pow_int_orthogonal(self, n: i32) -> Self {
        assert!(self.orthogonal());
        assert_ne!(n, i32::MIN);
        if n < 0 {
            self.t().pow_nat((-n) as u32)
        } else {
            self.pow_nat(n as u32)
        }
    }
}
type M2 = Mat<2>;
fn rot(a: Q, b: Q) -> M2 {
    Mat([[a, -b], [b, a]])
}
fn det2(a: M2) -> Q {
    a.0[0][0] * a.0[1][1] - a.0[0][1] * a.0[1][0]
}
fn det3(a: Mat<3>) -> Q {
    let m = a.0;
    m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
}
fn dot<const N: usize>(x: [Q; N], y: [Q; N]) -> Q {
    let mut out = Q::ZERO;
    for i in 0..N {
        out = out + x[i] * y[i];
    }
    out
}
fn plus<const N: usize>(x: [Q; N], y: [Q; N]) -> [Q; N] {
    let mut out = [Q::ZERO; N];
    for i in 0..N {
        out[i] = x[i] + y[i];
    }
    out
}
fn e0() -> [Q; 2] {
    [Q::ONE, Q::ZERO]
}
fn e1() -> [Q; 2] {
    [Q::ZERO, Q::ONE]
}
fn a_plus() -> M2 {
    rot(q(3, 5), q(4, 5))
}
fn a_minus() -> M2 {
    rot(q(3, 5), q(-4, 5))
}
fn other() -> M2 {
    rot(q(5, 13), q(12, 13))
}
fn reflection() -> M2 {
    Mat([[Q::ONE, Q::ZERO], [Q::ZERO, -Q::ONE]])
}
fn relative(a: M2, r: i32, s: i32) -> M2 {
    a.pow_int_orthogonal(r).t().mul(a.pow_int_orthogonal(s))
}

#[test]
fn graph_cycle_is_an_exact_obstruction_receipt() {
    // Vertices s=0,u=1,v=2,t=3. Edges ordered p0,p1,q0,q1.
    let edges = [(0usize, 1usize), (1, 3), (0, 2), (2, 3)];
    let w = [1_i64, 1, 1, 2];
    let z = [-1_i64, -1, 1, 1]; // q minus p
    let mut boundary = [0_i64; 4];
    let mut pairing = 0;
    for i in 0..4 {
        boundary[edges[i].0] -= z[i];
        boundary[edges[i].1] += z[i];
        pairing += z[i] * w[i];
    }
    assert_eq!(boundary, [0; 4]);
    assert_eq!(pairing, 1);
    assert_eq!(w[0] + w[1], 2);
    assert_eq!(w[2] + w[3], 3);
    // Therefore z dot d(phi) = boundary(z) dot phi = 0, but z dot w = 1.
    // Distinct endpoints remove this witness: exact potentials on a tree.
    let phi = [0_i64, 1, 2, 1, 3];
    let tree = [(0usize, 1usize), (1, 2), (0, 3), (3, 4)];
    for i in 0..4 {
        assert_eq!(phi[tree[i].1] - phi[tree[i].0], w[i]);
    }
}

#[test]
fn exact_integer_representation_instances_and_relative_identity() {
    let models = [
        M2::identity(),
        rot(-Q::ONE, Q::ZERO),
        rot(Q::ZERO, Q::ONE),
        a_plus(),
        a_minus(),
        other(),
    ];
    for a in models {
        assert!(a.orthogonal());
        assert_eq!(det2(a), Q::ONE);
        assert_eq!(a.pow_int_orthogonal(0), M2::identity());
        for n in -4..=4 {
            assert_eq!(a.pow_int_orthogonal(-n), a.pow_int_orthogonal(n).t());
            for m in -4..=4 {
                assert_eq!(
                    a.pow_int_orthogonal(n + m),
                    a.pow_int_orthogonal(n).mul(a.pow_int_orthogonal(m))
                );
                assert_eq!(relative(a, n, m), a.pow_int_orthogonal(m - n));
            }
        }
        assert_eq!(relative(a, 2, 3), a);
    }
}

#[test]
fn identical_records_have_different_overlap_and_interference_predictions() {
    for (a, x, intensity) in [
        (M2::identity(), Q::ONE, q(4, 1)),
        (rot(-Q::ONE, Q::ZERO), -Q::ONE, Q::ZERO),
        (a_plus(), q(3, 5), q(16, 5)),
        (other(), q(5, 13), q(36, 13)),
    ] {
        let u = a.pow_int_orthogonal(2).apply(e0());
        let v = a.pow_int_orthogonal(3).apply(e0());
        assert_eq!(dot(u, v), x);
        let sum = plus(u, v);
        assert_eq!(dot(sum, sum), intensity);
        assert_eq!(dot(u, u) + dot(v, v), q(2, 1));
    }
}

#[test]
fn calibration_and_all_tested_same_reference_moments_preserve_sign_ambiguity() {
    for a in [a_plus(), a_minus()] {
        assert_eq!(dot(e0(), a.apply(e0())), q(3, 5));
        let b = dot(e1(), a.apply(e0()));
        assert_eq!(b * b, q(16, 25));
        assert_eq!((b - q(4, 5)) * (b + q(4, 5)), Q::ZERO);
    }
    for n in -8..=8 {
        assert_eq!(
            dot(e0(), a_plus().pow_int_orthogonal(n).apply(e0())),
            dot(e0(), a_minus().pow_int_orthogonal(n).apply(e0()))
        );
    }
    assert_eq!(dot(e1(), a_plus().apply(e0())), q(4, 5));
    assert_eq!(dot(e1(), a_minus().apply(e0())), q(-4, 5));
}

#[test]
fn proper_frame_example_and_reflection_conjugacy() {
    let q_frame = other();
    let s = reflection();
    assert_eq!(q_frame.mul(a_plus()).mul(q_frame.t()), a_plus());
    assert_eq!(s.mul(a_plus()).mul(s.t()), a_minus());
    assert_eq!(s.apply(e0()), e0());
    assert_eq!(a_plus().0[0][0] + a_plus().0[1][1], q(6, 5));
    assert_eq!(other().0[0][0] + other().0[1][1], q(10, 13));
}

#[test]
fn passive_reflection_preserves_a_calibrated_second_component() {
    let s = reflection();
    let reflected_a = s.mul(a_plus()).mul(s.t());
    let old_y = dot(e1(), a_plus().apply(e0()));
    let passive_y = dot(s.apply(e1()), reflected_a.apply(s.apply(e0())));
    let fixed_detector_y = dot(e1(), reflected_a.apply(e0()));
    assert_eq!(old_y, q(4, 5));
    assert_eq!(passive_y, old_y);
    assert_eq!(fixed_detector_y, -old_y);
}

#[test]
fn dropping_determinant_one_leaves_another_first_column_completion() {
    let a = a_plus();
    let h = Mat([[q(3, 5), q(4, 5)], [q(4, 5), q(-3, 5)]]);
    assert!(h.orthogonal());
    assert_eq!(det2(h), -Q::ONE);
    assert_eq!(a.apply(e0()), h.apply(e0()));
    assert_ne!(a, h);
    assert_eq!(h.mul(h), M2::identity());
    assert_ne!(a.mul(a), M2::identity());
}

#[test]
fn dimension_three_leaves_freedom_even_after_the_full_first_column() {
    let a = Mat([
        [q(3, 5), q(-4, 5), Q::ZERO],
        [q(4, 5), q(3, 5), Q::ZERO],
        [Q::ZERO, Q::ZERO, Q::ONE],
    ]);
    let c = Mat([
        [Q::ONE, Q::ZERO, Q::ZERO],
        [Q::ZERO, -Q::ONE, Q::ZERO],
        [Q::ZERO, Q::ZERO, -Q::ONE],
    ]);
    let b = a.mul(c);
    let v = [Q::ONE, Q::ZERO, Q::ZERO];
    assert!(a.orthogonal());
    assert!(b.orthogonal());
    assert_eq!(det3(a), Q::ONE);
    assert_eq!(det3(b), Q::ONE);
    assert_eq!(a.apply(v), b.apply(v));
    assert_ne!(a, b);
}

#[test]
fn dropping_composition_breaks_discrepancy_factorization() {
    let f = |n: i32| {
        if n == 3 {
            a_plus()
        } else if n == -3 {
            a_plus().t()
        } else {
            M2::identity()
        }
    };
    assert_eq!(f(0), M2::identity());
    for n in -5..=5 {
        assert!(f(n).orthogonal());
        assert_eq!(f(-n), f(n).t());
    }
    assert_ne!(f(2).t().mul(f(3)), f(1));
}

#[test]
fn transpose_is_not_inverse_without_orthogonality() {
    let a = Mat([[q(2, 1), Q::ZERO], [Q::ZERO, q(1, 2)]]);
    let inv = Mat([[q(1, 2), Q::ZERO], [Q::ZERO, q(2, 1)]]);
    assert_eq!(det2(a), Q::ONE);
    assert!(!a.orthogonal());
    assert_eq!(inv.mul(a), M2::identity());
    assert_eq!(inv.pow_nat(2).mul(a.pow_nat(3)), a);
    assert_eq!(a.pow_nat(2).t().mul(a.pow_nat(3)), a.pow_nat(5));
    assert_ne!(a.pow_nat(5), a);
}

#[test]
fn missing_gain_calibration_and_a_poor_readout_hide_the_generator() {
    let y_identity = q(3, 5) * dot(e0(), M2::identity().apply(e0()));
    let y_rotation = Q::ONE * dot(e0(), a_plus().apply(e0()));
    assert_eq!(y_identity, y_rotation);
    for a in [M2::identity(), a_plus(), other()] {
        let v = a.apply(e0());
        assert_eq!(dot(v, v), Q::ONE);
    }
    // A non-generator comparison aliases at least I and -I.
    assert_eq!(M2::identity().pow_nat(2), rot(-Q::ONE, Q::ZERO).pow_nat(2));
}

#[test]
fn held_out_composition_predictions_are_exact_falsification_targets() {
    let a = a_plus();
    assert_eq!(a.pow_nat(2), rot(q(-7, 25), q(24, 25)));
    assert_eq!(a.pow_nat(3), rot(q(-117, 125), q(44, 125)));
    let u = e0();
    let v = a.pow_nat(2).apply(e0());
    let sum = plus(u, v);
    assert_eq!(dot(u, v), q(-7, 25));
    assert_eq!(dot(sum, sum), q(36, 25));
    assert_eq!(a.t().apply(e0()), [q(3, 5), q(-4, 5)]);
}

#[test]
fn direct_matrix_enumeration_classifies_so2_and_the_calibrated_fibre() {
    let mut matrices = 0;
    let mut rotations = Vec::new();
    let mut calibrated = Vec::new();
    // All four entries are chosen independently: this does not assume rotation form.
    for d in 1_i128..=6 {
        for a in -d..=d {
            for b in -d..=d {
                for c in -d..=d {
                    for e in -d..=d {
                        matrices += 1;
                        let m = Mat([[q(a, d), q(b, d)], [q(c, d), q(e, d)]]);
                        let admitted = m.orthogonal() && det2(m) == Q::ONE;
                        let classified = a * a + c * c == d * d && b == -c && e == a;
                        assert_eq!(admitted, classified, "matrix {m:?}");
                        if admitted {
                            assert_eq!(m, rot(q(a, d), q(c, d)));
                            if !rotations.contains(&m) {
                                rotations.push(m);
                            }
                            if m.0[0][0] == q(3, 5) && !calibrated.contains(&m) {
                                calibrated.push(m);
                            }
                        }
                    }
                }
            }
        }
    }
    assert_eq!(calibrated.len(), 2);
    assert!(calibrated.contains(&a_plus()));
    assert!(calibrated.contains(&a_minus()));
    assert_ne!(calibrated[0].0[1][0], calibrated[1].0[1][0]);
    for a in &rotations {
        for r in -4..=4 {
            for s in -4..=4 {
                let direct = a.pow_int_orthogonal(r).t().mul(a.pow_int_orthogonal(s));
                assert_eq!(direct, a.pow_int_orthogonal(s - r));
                let u = a.pow_int_orthogonal(r).apply(e0());
                let v = a.pow_int_orthogonal(s).apply(e0());
                assert_eq!(dot(u, v), direct.0[0][0]);
            }
        }
        assert_eq!(
            a.pow_nat(2).apply(e0()) == a.pow_nat(3).apply(e0()),
            *a == M2::identity()
        );
    }
    println!("direct_matrix_classification: {matrices} matrices; {} distinct rotations; {} relative/overlap cases; {} calibrated branches",
        rotations.len(),rotations.len()*81,calibrated.len());
}

#[test]
fn calibrated_detector_pair_is_injective_on_bounded_rational_circle() {
    let mut generators = Vec::new();
    for d in 1_i128..=40 {
        for a in -d..=d {
            for b in -d..=d {
                if a * a + b * b == d * d {
                    let m = rot(q(a, d), q(b, d));
                    if !generators.contains(&m) {
                        generators.push(m);
                    }
                }
            }
        }
    }
    for a in &generators {
        for b in &generators {
            let same_readout = dot(e0(), a.apply(e0())) == dot(e0(), b.apply(e0()))
                && dot(e1(), a.apply(e0())) == dot(e1(), b.apply(e0()));
            assert_eq!(same_readout, a == b);
            if same_readout {
                for n in -4..=4 {
                    assert_eq!(a.pow_int_orthogonal(n), b.pow_int_orthogonal(n));
                }
            }
        }
    }
    println!(
        "two_readout_identification: {} generators; {} ordered comparisons",
        generators.len(),
        generators.len() * generators.len()
    );
}
