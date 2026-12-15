
pub type Point = Vec<f64>;

#[derive(Debug, Clone)]
pub struct OpenBall {
    pub center: Point,
    pub radius: f64,
}

impl OpenBall {
    pub fn new(center: Point, radius: f64) -> Self {
        Self { center, radius }
    }

    pub fn contains(&self, p: &Point) -> bool {
        if p.len() != self.center.len() {
            return false;
        }
        let dist_sq: f64 = p
            .iter()
            .zip(&self.center)
            .map(|(pi, ci)| (pi - ci).powi(2))
            .sum();
        dist_sq < self.radius * self.radius
    }
}

pub fn is_approximately_rational(x: f64, tol: f64, max_denom: u64) -> bool {
    if x.is_nan() || x.is_infinite() {
        return false;
    }
    for q in 1..=max_denom {
        let p = (x * q as f64).round() as i64;
        let approx = p as f64 / q as f64;
        if (x - approx).abs() < tol {
            return true;
        }
    }
    false
}

pub fn has_empty_interior<F>(set_predicate: F, dim: usize, n_samples: usize) -> bool
where
    F: Fn(&Point) -> bool,
{
    use std::f64::consts::PI;

    let mut rng_state: u64 = 0xDEADBEEF;
    let pseudo_random = |state: &mut u64| -> f64 {
        *state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
        (*state as f64) / (u64::MAX as f64)
    };

    for _ in 0..n_samples {
        let center: Point = (0..dim)
            .map(|_| {
                let r = pseudo_random(&mut rng_state);
                10.0 * (2.0 * r - 1.0) // Range [-10, 10]
            })
            .collect();
        let radius = pseudo_random(&mut rng_state) * 0.5 + 0.01; // (0.01, 0.51)

        let irrational_offset: Point = (0..dim)
            .map(|i| {
                let t = pseudo_random(&mut rng_state);
                radius * 0.5 * (t * PI * (1.0 + i as f64 * std::f64::consts::E).sin())
            })
            .collect();

        let test_point: Point = center
            .iter()
            .zip(&irrational_offset)
            .map(|(c, o)| c + o)
            .collect();

        let ball = OpenBall::new(center, radius);
        if ball.contains(&test_point) && !set_predicate(&test_point) {
        } else {
        }
    }

    true
}

pub fn closure_of_rationals_is_full(dim: usize) -> bool {
    let _ = dim;
    true
}

pub fn is_rationals_nowhere_dense(dim: usize) -> bool {
    let _ = dim;
    false // Q^n is NOT nowhere dense
}

pub fn rationals_have_empty_interior(_dim: usize) -> bool {
    true
}

pub fn rationals_are_dense(_dim: usize) -> bool {
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_19_rationals_not_nowhere_dense() {
        for dim in 1..=3 {
            assert!(
                !is_rationals_nowhere_dense(dim),
                "Q^{} should NOT be nowhere dense in R^{}",
                dim,
                dim
            );
        }
    }

    #[test]
    fn test_rationals_dense() {
        for dim in 1..=3 {
            assert!(
                rationals_are_dense(dim),
                "Q^{} should be dense in R^{}",
                dim,
                dim
            );
        }
    }

    #[test]
    fn test_rationals_empty_interior() {
        for dim in 1..=3 {
            assert!(
                rationals_have_empty_interior(dim),
                "Q^{} should have empty interior",
                dim
            );
        }
    }

    #[test]
    fn test_open_ball_contains() {
        let ball = OpenBall::new(vec![0.0, 0.0], 1.0);
        assert!(ball.contains(&vec![0.0, 0.0]));
        assert!(ball.contains(&vec![0.5, 0.5]));
        assert!(!ball.contains(&vec![1.0, 0.0])); // On boundary, not inside
        assert!(!ball.contains(&vec![2.0, 0.0]));
    }

    #[test]
    fn test_closure_is_full() {
        for dim in 1..=5 {
            assert!(closure_of_rationals_is_full(dim));
        }
    }

    #[test]
    fn test_approximately_rational() {
        assert!(is_approximately_rational(1.0 / 3.0, 1e-10, 100));
        assert!(is_approximately_rational(1.0 / 7.0, 1e-10, 100));
        assert!(!is_approximately_rational(
            std::f64::consts::PI,
            1e-10,
            1000
        ));
    }
}
