// SPDX-License-Identifier: Apache-2.0
//! Replay the T0 vector exclusion on one sign cell of the gauge-fixed torus.
use engine_number_theory::rational::{ri, rq, Rational};
use num_traits::Zero;
use serde_json::{json, Value};

#[derive(Clone)]
struct Interval(Rational, Rational);

impl Interval {
    fn add(&self, rhs: &Self) -> Self {
        Self(&self.0 + &rhs.0, &self.1 + &rhs.1)
    }
    fn neg(&self) -> Self {
        Self(-&self.1, -&self.0)
    }
    fn mul(&self, rhs: &Self) -> Self {
        let products = [
            &self.0 * &rhs.0,
            &self.1 * &rhs.0,
            &self.0 * &rhs.1,
            &self.1 * &rhs.1,
        ];
        Self(
            products.iter().min().unwrap().clone(),
            products.into_iter().max().unwrap(),
        )
    }
    fn square(&self) -> Self {
        let a = &self.0 * &self.0;
        let b = &self.1 * &self.1;
        let lo = if self.0 <= ri(0) && self.1 >= ri(0) {
            ri(0)
        } else {
            a.clone().min(b.clone())
        };
        Self(lo, a.max(b))
    }
    fn divided(&self, d: i64) -> Self {
        Self(&self.0 / ri(d), &self.1 / ri(d))
    }
}

fn sqrt_bracket(n: i64) -> Interval {
    let (mut lo, mut hi) = (ri(1), ri(n));
    for _ in 0..50 {
        let mid = (&lo + &hi) / ri(2);
        if &mid * &mid <= ri(n) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    Interval(lo, hi)
}

type Column = Vec<(Interval, Interval)>;

fn flat_columns() -> (Interval, Vec<Column>) {
    let six = sqrt_bracket(6);
    let c0 = six.divided(6);
    let c1 = sqrt_bracket(2).divided(4);
    let c2 = six.divided(12);
    let zero = Interval(ri(0), ri(0));
    let cos = [
        c0.clone(),
        c1.clone(),
        c2.clone(),
        zero.clone(),
        c2.neg(),
        c1.neg(),
        c0.neg(),
        c1.neg(),
        c2.neg(),
        zero,
        c2,
        c1,
    ];
    let mut columns = Vec::new();
    for slope in 0..2 {
        for bit in 0..2 {
            for freq in 0..3 {
                let column = (0..6)
                    .map(|i| {
                        let (a, r) = (i / 3, i % 3);
                        let k: i32 = -(a * (3 * slope + 6 * bit) + 4 * (slope * r * r + freq * r));
                        (
                            cos[k.rem_euclid(12) as usize].clone(),
                            cos[(k - 3).rem_euclid(12) as usize].clone(),
                        )
                    })
                    .collect();
                columns.push(column);
            }
        }
    }
    (c0, columns)
}

fn lower_bound(columns: &[Column], region: &[Interval]) -> Rational {
    let target = rq(1, 6);
    columns
        .iter()
        .map(|col| {
            let mut re = Interval(ri(0), ri(0));
            let mut im = re.clone();
            for ((a, b), xy) in col.iter().zip(region.chunks_exact(2)) {
                re = re.add(&a.mul(&xy[0])).add(&b.mul(&xy[1]).neg());
                im = im.add(&a.mul(&xy[1])).add(&b.mul(&xy[0]));
            }
            let modulus = re.square().add(&im.square());
            Interval(modulus.0 - &target, modulus.1 - &target)
                .square()
                .0
        })
        .sum()
}

pub fn replay() -> Result<Value, &'static str> {
    let (pivot, columns) = flat_columns();
    let mut region = vec![Interval(ri(0), rq(41, 100)); 12];
    region[0] = pivot;
    region[1] = Interval(ri(0), ri(0));
    let mut stack = vec![(region, 0)];
    let (mut certified, mut off, mut examined, mut max_depth) = (0, 0, 0, 0);
    let mut min_gap: Option<Rational> = None;
    let sixth = rq(1, 6);
    while let Some((region, depth)) = stack.pop() {
        examined += 1;
        max_depth = max_depth.max(depth);
        if region.chunks_exact(2).any(|xy| {
            let r = xy[0].square().add(&xy[1].square());
            r.0 > sixth || r.1 < sixth
        }) {
            off += 1;
            continue;
        }
        let gap = rq(6, 5) * lower_bound(&columns, &region);
        if !gap.is_zero() {
            certified += 1;
            min_gap = Some(min_gap.map_or_else(|| gap.clone(), |old| old.min(gap.clone())));
            continue;
        }
        if depth >= 60 {
            return Err("unresolved torus box");
        }
        // The canonical cover chooses the first free coordinate in a width tie.
        let axis = (2..12)
            .rev()
            .max_by_key(|&i| &region[i].1 - &region[i].0)
            .unwrap();
        let mid = (&region[axis].1 + &region[axis].0) / ri(2);
        let mut left = region.clone();
        left[axis].1 = mid.clone();
        let mut right = region;
        right[axis].0 = mid;
        stack.push((left, depth + 1));
        stack.push((right, depth + 1));
    }
    Ok(json!({
        "authority_effect": "None", "nodes_examined": examined,
        "coverage": {
            "region_label": "canonical T0 first-quadrant vector cell", "certified": certified,
            "off_torus": off, "uncertified": 0, "complete": true,
            "min_gap": min_gap.map(|g| g.to_string()), "max_depth_used": max_depth
        }
    }))
}
