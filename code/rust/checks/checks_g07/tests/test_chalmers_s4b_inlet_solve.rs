//! Inlet-driven S4b replay.
//!
//! Gravity intervals are supplied by the Python oriented-branch solve.
//! This test recomputes the cosine-formula spin readout and stress.
//! It does not recompute Gram inertia.

use engine_number_theory::certified_angles::{sqrt_enclosure, RationalInterval as Interval};
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use serde_json::Value;

const FIXTURE: &str = include_str!(
    "../../../../../experiments/chalmers/evidence/s4b_inlet_solve_fixture.json"
);

type Complex = [Interval; 2];

fn q(n: i64, d: i64) -> Q {
    Q::new(n.into(), d.into())
}

fn parse_q(text: &str) -> Q {
    text.parse().unwrap()
}

fn enclosure(row: &Value) -> Interval {
    Interval::try_new(
        row[0].as_str().unwrap().parse().unwrap(),
        row[1].as_str().unwrap().parse().unwrap(),
    )
    .unwrap()
}

fn mul(left: &Complex, right: &Complex) -> Complex {
    [
        left[0].mul(&right[0]).sub(&left[1].mul(&right[1])),
        left[0].mul(&right[1]).add(&left[1].mul(&right[0])),
    ]
}

fn metric_matter(offset: &Q) -> (Interval, Interval) {
    let one = q(1, 1);
    let two = q(2, 1);
    let four = q(4, 1);
    let six = Interval::point(q(6, 1));
    let precision = Q::new(BigInt::from(1), BigInt::from(1) << 64);
    let root = |x: &Q| sqrt_enclosure(x, &precision).unwrap();
    let det_mag = q(16, 1) + offset * offset;
    let t = offset * offset / &det_mag;
    let t_prime = q(32, 1) * offset / (&det_mag * &det_mag);
    let mut product = [Interval::point(one.clone()), Interval::point(q(0, 1))];
    let mut product_prime = [Interval::point(q(0, 1)), Interval::point(q(0, 1))];
    for c0 in [q(3, 5), q(4, 5), q(0, 1)].into_iter().cycle().take(6) {
        let cosine = (&c0 + &t) / (&one + &t);
        let cp = (&one - &c0) * &t_prime / (&one + &t).pow(2);
        let a = root(&((&one + &cosine) / &two));
        let b = root(&((&one - &cosine) / &two)).mul_scalar(&q(-1, 1));
        let cp = Interval::point(cp);
        let lift_prime = [
            cp.try_divide(&a.mul_scalar(&four)).unwrap(),
            cp.try_divide(&b.mul_scalar(&-four.clone())).unwrap(),
        ];
        let lift = [a, b];
        let [x, y] = mul(&product_prime, &lift);
        let [u, v] = mul(&product, &lift_prime);
        product_prime = [x.add(&u), y.add(&v)];
        product = mul(&product, &lift);
    }
    let two_point = Interval::point(two);
    let mismatch = two_point.sub(&product[0].mul_scalar(&q(2, 1)));
    let mismatch_prime = product_prime[0].mul_scalar(&q(-2, 1));
    let den = six.add(&mismatch);
    let area = root(&det_mag).mul_scalar(&q(1, 4));
    let area_prime = Interval::point(offset * q(1, 16)).try_divide(&area).unwrap();
    let stress = area_prime
        .mul(&mismatch)
        .try_divide(&den)
        .unwrap()
        .add(
            &six.mul(&area)
                .mul(&mismatch_prime)
                .try_divide(&den.sq())
                .unwrap(),
        )
        .mul_scalar(&q(-1, 2));
    let readout = two_point.add(&product[0].mul_scalar(&q(2, 1)));
    (readout, stress)
}

#[test]
fn inlet_solve_replays_readout_and_residual_sign_without_gram_inertia() {
    let fixture: Value = serde_json::from_str(FIXTURE).unwrap();
    assert_eq!(fixture["authority_effect"], "None");
    assert_eq!(fixture["capstone"], "UNRESOLVED");
    assert_eq!(fixture["existence"], true);
    assert_eq!(fixture["local_uniqueness"], "unresolved");
    assert_eq!(fixture["discharges_obligation"], false);
    let cases = fixture["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 2);
    let mut readout_bounds = Vec::new();
    for case in cases {
        let inlet = parse_q(case["declared_inlet"].as_str().unwrap());
        let signs = case["residual_signs"].as_array().unwrap();
        let mut endpoint_readouts = Vec::new();
        for (index, endpoint) in case["bracket"].as_array().unwrap().iter().enumerate() {
            let offset = parse_q(endpoint.as_str().unwrap());
            let (readout, stress) = metric_matter(&offset);
            let python_readout = enclosure(&case["endpoint_readout"][index]);
            assert!(readout.lo() <= python_readout.hi() && python_readout.lo() <= readout.hi());
            let gravity = enclosure(&case["endpoint_gravity"][index]);
            let residual = gravity.add(&stress.mul_scalar(&inlet));
            let sign = signs[index].as_i64().unwrap();
            if sign > 0 {
                assert!(residual.is_strictly_positive());
            } else {
                assert!(residual.hi() < &q(0, 1));
            }
            endpoint_readouts.push(readout);
        }
        let bound = enclosure(&case["readout_enclosure"]);
        for endpoint in &endpoint_readouts {
            assert!(bound.lo() <= endpoint.lo());
            assert!(endpoint.hi() <= bound.hi());
        }
        readout_bounds.push(bound);
    }
    assert!(readout_bounds[0].hi() < readout_bounds[1].lo());
}
