//! Finite mirror of DER-12601 (`WitnessedDifference.ConeDilation`): the dilation
//! `(t, x) ↦ (L t, L x)` keeps the future cone and multiplies the interval by `L²`.
//! Exact rationals; `x` may have several spatial coordinates.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{Signed, Zero};

pub type Q = BigRational;

pub fn q(n: i64, d: i64) -> Q {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

/// An event displacement: time and spatial coordinates.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Event {
    pub t: Q,
    pub x: Vec<Q>,
}

impl Event {
    pub fn new(t: Q, x: Vec<Q>) -> Self {
        Event { t, x }
    }

    pub fn dilate(&self, l: &Q) -> Event {
        Event { t: l * &self.t, x: self.x.iter().map(|c| l * c).collect() }
    }

    /// `t² - |x|²` (Euclidean spatial square, `c = 1`).
    pub fn interval(&self) -> Q {
        &self.t * &self.t - self.euclid_sq()
    }

    pub fn euclid_sq(&self) -> Q {
        self.x.iter().fold(Q::zero(), |s, c| s + c * c)
    }

    pub fn l1(&self) -> Q {
        self.x.iter().fold(Q::zero(), |s, c| s + c.abs())
    }

    /// Future causal for the Euclidean cone: `0 ≤ t` and `|x|² ≤ t²`.
    pub fn future_causal(&self) -> bool {
        !self.t.is_negative() && self.euclid_sq() <= &self.t * &self.t
    }

    /// Future causal for the Manhattan cone: `0 ≤ t` and `|x|₁ ≤ t`.
    pub fn future_causal_l1(&self) -> bool {
        !self.t.is_negative() && self.l1() <= self.t
    }
}

/// Every event with `t, x_i ∈ {k/den : |k| ≤ range}` in `dims` spatial dimensions.
pub fn grid(dims: usize, range: i64, den: i64) -> Vec<Event> {
    let vals: Vec<Q> = (-range..=range).map(|k| q(k, den)).collect();
    let mut spatial: Vec<Vec<Q>> = vec![vec![]];
    for _ in 0..dims {
        spatial = spatial
            .into_iter()
            .flat_map(|v| vals.iter().map(move |c| {
                let mut w = v.clone();
                w.push(c.clone());
                w
            }))
            .collect();
    }
    vals.iter().flat_map(|t| spatial.iter().map(move |x| Event::new(t.clone(), x.clone()))).collect()
}
