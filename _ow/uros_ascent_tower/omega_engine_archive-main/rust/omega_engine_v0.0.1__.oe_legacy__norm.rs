
use crate::ascent::lambdas::l003::cmp::abs;

pub fn l1_norm(v: &[f64]) -> f64 {
    v.iter().map(|&x| abs(x)).sum()
}

pub fn l2_norm(v: &[f64]) -> f64 {
    v.iter().map(|x| x * x).sum::<f64>().sqrt()
}

pub fn linf_norm(v: &[f64]) -> f64 {
    v.iter().cloned().fold(0.0_f64, f64::max)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_l1_norm_zero_vector() {
        assert_eq!(l1_norm(&[0.0, 0.0, 0.0]), 0.0);
    }

    #[test]
    fn test_l1_norm_positive() {
        assert!((l1_norm(&[1.0, 2.0, 3.0]) - 6.0).abs() < 1e-12);
    }

    #[test]
    fn test_l1_norm_mixed_sign() {
        assert!((l1_norm(&[-1.0, 2.0, -3.0]) - 6.0).abs() < 1e-12);
    }

    #[test]
    fn test_l1_norm_empty() {
        assert_eq!(l1_norm(&[]), 0.0);
    }

    #[test]
    fn test_l1_norm_single() {
        assert!((l1_norm(&[-5.0]) - 5.0).abs() < 1e-12);
    }

    #[test]
    fn test_l2_norm_unit() {
        assert!((l2_norm(&[1.0, 0.0, 0.0]) - 1.0).abs() < 1e-12);
    }

    #[test]
    fn test_l2_norm_3_4_5() {
        assert!((l2_norm(&[3.0, 4.0]) - 5.0).abs() < 1e-12);
    }

    #[test]
    fn test_l2_norm_zero() {
        assert_eq!(l2_norm(&[0.0, 0.0]), 0.0);
    }

    #[test]
    fn test_l2_norm_empty() {
        assert_eq!(l2_norm(&[]), 0.0);
    }

    #[test]
    fn test_linf_norm_basic() {
        assert!((linf_norm(&[1.0, -5.0, 3.0]) - 3.0).abs() < 1e-12);
    }

    #[test]
    fn test_linf_norm_all_negative() {
        assert!((linf_norm(&[-1.0, -5.0, -3.0]) - 0.0).abs() < 1e-12);
    }

    #[test]
    fn test_linf_norm_single() {
        assert!((linf_norm(&[42.0]) - 42.0).abs() < 1e-12);
    }

    #[test]
    fn test_norm_inequality() {
        let v = [1.0, 2.0, 3.0];
        let n1 = l1_norm(&v);
        let n2 = l2_norm(&v);
        let ninf = linf_norm(&v);
        assert!(ninf <= n2 + 1e-12, "l∞ should ≤ l2");
        assert!(n2 <= n1 + 1e-12, "l2 should ≤ l1");
    }
}
