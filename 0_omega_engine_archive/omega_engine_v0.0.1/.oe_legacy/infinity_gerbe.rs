
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct InfinityGerbe {
    pub name: String,
    pub band: String,
    pub degree: usize,
    pub dd_class: Option<i64>,
}

impl InfinityGerbe {
    pub fn bundle_gerbe(dd_class: i64) -> Self {
        Self {
            name: format!("BG(dd={})", dd_class),
            band: "U(1)".to_string(),
            degree: 1,
            dd_class: Some(dd_class),
        }
    }

    pub fn n_gerbe(n: usize, band: &str) -> Self {
        Self {
            name: format!("{}-Gerbe({})", n, band),
            band: band.to_string(),
            degree: n,
            dd_class: None,
        }
    }

    pub fn classifying_degree(&self) -> usize {
        self.degree + 1
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bundle_gerbe() {
        let g = InfinityGerbe::bundle_gerbe(1);
        assert_eq!(g.classifying_degree(), 2);
    }
}
