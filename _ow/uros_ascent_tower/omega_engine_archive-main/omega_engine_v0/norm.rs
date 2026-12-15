//! --- yaml
//! title: Formal \ell^1 Rigidity & Coboundary Norm
//! file_name: norm.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/single_obstruction/norm.rs
//! status: Crystallized
//! invariance_level: Tier 3
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

use std::collections::HashMap;

/// Represents a finite Poset, modeled as nodes with covering relations $E_{cov}$. 
#[derive(Debug, Clone)]
pub struct FinitePoset {
    pub nodes: Vec<String>,
    pub covering_edges: Vec<(String, String)>, 
}

/// A section assigned by a Banach Presheaf mapping nodes to scalar normed values.
#[derive(Debug, Clone)]
pub struct Section {
    pub values: HashMap<String, f64>,
}

pub struct CoboundaryNorm;

impl CoboundaryNorm {
    /// Axiom 1+2+3+4+5: Calculates the unique local faithful diagnostic via \ell^1 Norm.
    /// $I(s) = \sum_{e \in E_{cov}} \|\delta_e(s)\|_1$
    pub fn compute_l1_rigidity(poset: &FinitePoset, section: &Section) -> f64 {
        let mut total_defect = 0.0;
        
        for (a, b) in &poset.covering_edges {
            let val_a = section.values.get(a).unwrap_or(&0.0);
            let val_b = section.values.get(b).unwrap_or(&0.0);
            
            // Assuming nominal uniform restriction mapping r_{b,a} for this evaluation.
            // delta_e(s) = r_{b,a}(s(b)) - s(a)
            let delta = (val_b - val_a).abs();
            total_defect += delta;
        }
        
        total_defect
    }

    /// Calculates $C(t)$: The density obstruction scalar.
    pub fn per_bond_density(poset: &FinitePoset, total_norm: f64) -> f64 {
        assert!(total_norm >= 0.0, "Total norm cannot be negative");
        if poset.covering_edges.is_empty() {
            return 0.0;
        }
        total_norm / (poset.covering_edges.len() as f64)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_compute_l1_rigidity() {
        let poset = FinitePoset {
            nodes: vec!["A".into(), "B".into()],
            covering_edges: vec![("A".into(), "B".into())],
        };
        let mut values = HashMap::new();
        values.insert("A".into(), 1.0);
        values.insert("B".into(), 2.5);
        let section = Section { values };

        let norm = CoboundaryNorm::compute_l1_rigidity(&poset, &section);
        assert!((norm - 1.5).abs() < 1e-10);
    }

    #[test]
    #[should_panic(expected = "Total norm cannot be negative")]
    fn test_per_bond_density_negative_red_team() {
        let poset = FinitePoset {
            nodes: vec!["A".into(), "B".into()],
            covering_edges: vec![("A".into(), "B".into())],
        };
        CoboundaryNorm::per_bond_density(&poset, -1.0);
    }

    #[test]
    fn test_per_bond_density_empty() {
        let poset = FinitePoset { nodes: vec![], covering_edges: vec![] };
        let density = CoboundaryNorm::per_bond_density(&poset, 5.0);
        assert_eq!(density, 0.0);
    }
}
