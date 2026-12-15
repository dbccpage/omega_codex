// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l020_1__sets.rs bytes=2454 sha256=8f6a5e189a8790dcea7a4d7c962a44b74a329b3716aa2de2d193bc15e11a403e
//! # L020_1 — Finite Set Operations
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Set Theory
//! substrate: Rust
//!
//! Extracted from L020 to maintain primitive purity.
//! Operations on finite sets represented as sorted Vec<usize>.

/// Finite set operations (on sorted Vec<usize>).
pub fn set_union(a: &[usize], b: &[usize]) -> Vec<usize> {
    let mut result = a.to_vec();
    result.extend_from_slice(b);
    result.sort_unstable();
    result.dedup();
    result
}

pub fn set_intersect(a: &[usize], b: &[usize]) -> Vec<usize> {
    let mut result: Vec<usize> = a.iter().filter(|x| b.contains(x)).cloned().collect();
    result.sort_unstable();
    result
}

pub fn set_diff(a: &[usize], b: &[usize]) -> Vec<usize> {
    a.iter().filter(|x| !b.contains(x)).cloned().collect()
}

pub fn is_subset(a: &[usize], b: &[usize]) -> bool {
    a.iter().all(|x| b.contains(x))
}

/// Power set of {0,1,...,n-1}. Returns 2ⁿ subsets.
pub fn power_set(n: usize) -> Vec<Vec<usize>> {
    (0..1usize.checked_shl(n as u32).unwrap_or(0))
        .map(|mask| (0..n).filter(|i| mask >> i & 1 == 1).collect())
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_union_disjoint() {
        let r = set_union(&[1, 3], &[2, 4]);
        assert_eq!(r, vec![1, 2, 3, 4]);
    }

    #[test]
    fn test_union_overlapping() {
        let r = set_union(&[1, 2, 3], &[2, 3, 4]);
        assert_eq!(r, vec![1, 2, 3, 4]);
    }

    #[test]
    fn test_intersect() {
        assert_eq!(set_intersect(&[1, 2, 3], &[2, 3, 4]), vec![2, 3]);
        assert_eq!(set_intersect(&[1, 2], &[3, 4]), Vec::<usize>::new());
    }

    #[test]
    fn test_diff() {
        let r = set_diff(&[1, 2, 3], &[2]);
        assert_eq!(r, vec![1, 3]);
    }

    #[test]
    fn test_is_subset() {
        assert!(is_subset(&[1, 2], &[1, 2, 3]));
        assert!(is_subset(&[], &[1]));
        assert!(!is_subset(&[4], &[1, 2, 3]));
    }

    #[test]
    fn test_power_set_size() {
        assert_eq!(power_set(0).len(), 1); // just the empty set
        assert_eq!(power_set(1).len(), 2);
        assert_eq!(power_set(3).len(), 8);
    }

    #[test]
    fn test_power_set_contains_empty_and_full() {
        let ps = power_set(3);
        assert!(ps.iter().any(|s| s.is_empty()));
        assert!(ps.iter().any(|s| *s == vec![0, 1, 2]));
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l020_1__sets.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__sets.rs bytes=2084 sha256=cbdf63882b1e080103d6c37f446c29c146ea5e7c7a6913c3c7898f77a8fd31d0

pub fn set_union(a: &[usize], b: &[usize]) -> Vec<usize> {
    let mut result = a.to_vec();
    result.extend_from_slice(b);
    result.sort_unstable();
    result.dedup();
    result
}

pub fn set_intersect(a: &[usize], b: &[usize]) -> Vec<usize> {
    let mut result: Vec<usize> = a.iter().filter(|x| b.contains(x)).cloned().collect();
    result.sort_unstable();
    result
}

pub fn set_diff(a: &[usize], b: &[usize]) -> Vec<usize> {
    a.iter().filter(|x| !b.contains(x)).cloned().collect()
}

pub fn is_subset(a: &[usize], b: &[usize]) -> bool {
    a.iter().all(|x| b.contains(x))
}

pub fn power_set(n: usize) -> Vec<Vec<usize>> {
    (0..1usize.checked_shl(n as u32).unwrap_or(0))
        .map(|mask| (0..n).filter(|i| mask >> i & 1 == 1).collect())
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_union_disjoint() {
        let r = set_union(&[1, 3], &[2, 4]);
        assert_eq!(r, vec![1, 2, 3, 4]);
    }

    #[test]
    fn test_union_overlapping() {
        let r = set_union(&[1, 2, 3], &[2, 3, 4]);
        assert_eq!(r, vec![1, 2, 3, 4]);
    }

    #[test]
    fn test_intersect() {
        assert_eq!(set_intersect(&[1, 2, 3], &[2, 3, 4]), vec![2, 3]);
        assert_eq!(set_intersect(&[1, 2], &[3, 4]), Vec::<usize>::new());
    }

    #[test]
    fn test_diff() {
        let r = set_diff(&[1, 2, 3], &[2]);
        assert_eq!(r, vec![1, 3]);
    }

    #[test]
    fn test_is_subset() {
        assert!(is_subset(&[1, 2], &[1, 2, 3]));
        assert!(is_subset(&[], &[1]));
        assert!(!is_subset(&[4], &[1, 2, 3]));
    }

    #[test]
    fn test_power_set_size() {
        assert_eq!(power_set(0).len(), 1); // just the empty set
        assert_eq!(power_set(1).len(), 2);
        assert_eq!(power_set(3).len(), 8);
    }

    #[test]
    fn test_power_set_contains_empty_and_full() {
        let ps = power_set(3);
        assert!(ps.iter().any(|s| s.is_empty()));
        assert!(ps.iter().any(|s| *s == vec![0, 1, 2]));
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__sets.rs
