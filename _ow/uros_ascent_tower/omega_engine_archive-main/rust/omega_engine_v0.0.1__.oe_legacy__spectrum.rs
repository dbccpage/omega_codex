
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Spectrum {
    pub name: String,
    pub homotopy_groups: Vec<(i32, i64)>,
    pub connective: bool,
}

impl Spectrum {
    pub fn sphere() -> Self {
        Self {
            name: "S".to_string(),
            homotopy_groups: vec![(0, 1)], // π_0(S) ≅ ℤ
            connective: true,
        }
    }

    pub fn eilenberg_maclane(group: &str, rank: i64) -> Self {
        Self {
            name: format!("H{}", group),
            homotopy_groups: vec![(0, rank)],
            connective: true,
        }
    }

    pub fn suspension_spectrum(space: &str) -> Self {
        Self {
            name: format!("Σ^∞{}", space),
            homotopy_groups: vec![],
            connective: true,
        }
    }

    pub fn shift(&self, k: i32) -> Self {
        Self {
            name: format!("Σ^{}{}", k, self.name),
            homotopy_groups: self
                .homotopy_groups
                .iter()
                .map(|&(n, r)| (n + k, r))
                .collect(),
            connective: if k > 0 { true } else { self.connective },
        }
    }

    pub fn pi(&self, n: i32) -> i64 {
        self.homotopy_groups
            .iter()
            .find(|&&(d, _)| d == n)
            .map(|&(_, r)| r)
            .unwrap_or(0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_sphere_spectrum() {
        let s = Spectrum::sphere();
        assert_eq!(s.pi(0), 1);
        assert!(s.connective);
    }

    #[test]
    fn test_eilenberg_maclane() {
        let hz = Spectrum::eilenberg_maclane("ℤ", 1);
        assert_eq!(hz.pi(0), 1);
        assert_eq!(hz.pi(1), 0);
    }

    #[test]
    fn test_shift() {
        let s = Spectrum::sphere();
        let s2 = s.shift(2);
        assert_eq!(s2.pi(2), 1);
        assert_eq!(s2.pi(0), 0);
    }
}
