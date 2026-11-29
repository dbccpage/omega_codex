use engine_number_theory::certified_angles::{sqrt_enclosure, RationalInterval as Interval};
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use serde_json::Value;

const FIXTURE: &str = include_str!(
    "../../../../../experiments/chalmers_gr_sr_qm_qualia_review/evidence/s4b_fixture.json"
);

type Complex = [Interval; 2];

fn q(n: i64, d: i64) -> Q {
    Q::new(n.into(), d.into())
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

fn metric_matter(offset: &Q) -> (Interval, Interval, Interval) {
    let one = q(1, 1);
    let two = q(2, 1);
    let four = q(4, 1);
    let six = Interval::point(q(6, 1));
    let precision = Q::new(BigInt::from(1), BigInt::from(1) << 64);
    let root = |x: &Q| sqrt_enclosure(x, &precision).unwrap();
    // The selected hinge determinant in doubled Gram coordinates is -16-d².
    // Each projected rim Gram entry gains 2 d²/(16+d²).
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
    let two_point = Interval::point(two.clone());
    let mismatch = two_point.sub(&product[0].mul_scalar(&two));
    let mismatch_prime = product_prime[0].mul_scalar(&-two.clone());
    let den = six.add(&mismatch);
    let area = root(&det_mag).mul_scalar(&q(1, 4));
    let area_prime = Interval::point(offset * q(1, 16)).try_divide(&area).unwrap();
    let stress = area_prime
        .mul(&mismatch)
        .try_divide(&den)
        .unwrap()
        .add(&six.mul(&area).mul(&mismatch_prime).try_divide(&den.sq()).unwrap())
        .mul_scalar(&q(-1, 2));
    let readout = two_point.add(&product[0].mul_scalar(&two));
    let opposite_sheet = two_point.sub(&product[0].mul_scalar(&two));
    (readout, opposite_sheet, stress)
}

#[test]
fn replay_spin_stress_and_boundary_load_comparison() {
    let fixture: Value = serde_json::from_str(FIXTURE).unwrap();
    let fixture_offsets = fixture["offsets"].as_array().unwrap();
    let expected = fixture["expected"].as_array().unwrap();
    assert_eq!(fixture_offsets.len(), 2);
    assert_eq!(expected.len(), 2);
    let mut loads = Vec::new();
    let mut readouts = Vec::new();
    let mut stresses = Vec::new();
    for (offset, row) in fixture_offsets.iter().zip(expected) {
        let (phase, wrong_sheet, stress) = metric_matter(&offset.as_str().unwrap().parse().unwrap());
        assert!(phase.subset_of(&enclosure(&row["phase_readout"])));
        assert!(wrong_sheet.lo() > &q(2, 1));
        assert!(phase.hi() < &q(2, 1)); // incoherent arms give this constant
        assert!(stress.subset_of(&enclosure(&row["stress_per_intensity"])));
        // The gravity interval is supplied by the Python oriented-branch replay.
        let gravity = enclosure(&row["gravity"]);
        let balance = gravity.mul_scalar(&q(-1, 1)).try_divide(&stress).unwrap();
        assert!(balance.subset_of(&enclosure(&row["candidate_intensity"])));
        assert!(balance.is_strictly_positive());
        loads.push(balance);
        readouts.push(phase);
        stresses.push(stress);
    }
    assert!(readouts[1].lo() > readouts[0].hi());
    let cross_residual = loads[1].sub(&loads[0]).mul(&stresses[0]);
    assert!(cross_residual.is_strictly_positive());
}
