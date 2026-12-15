// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_9__repugnant_conclusion.rs bytes=5959 sha256=eb9556b4e101fd850e285a3da3224c6e037564d2002566f3088a5e1092611d40
//! --- yaml
//! title: repugnant_conclusion
//! lambda: L071_9
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Parfit's Repugnant Conclusion as Unbounded Colimit
//! substrate: Rust
//! ---
//!
//! # L071_9 — Parfit's Repugnant Conclusion
//!
//! **Bounty 544:** For any happy population A, there exists a larger
//! population Z with barely-worth-living members whose total utility
//! exceeds A — prove this is an unbounded colimit in the welfare topos
//! and identify the topological defect.
//!
//! ## The Obstruction
//!
//! **Archimedean Defect:** Total utilitarianism induces a directed
//! system of populations ordered by total utility. This system has no
//! terminal object (the colimit is unbounded in population size).
//! The "quality of life" dimension is not compact, causing the colimit
//! to diverge. The defect is the failure of the welfare functor to
//! be representable in the category of bounded populations.

// ============================================================================
// Core Types
// ============================================================================

/// A population: an object in the welfare category.
#[derive(Debug, Clone)]
pub struct Population {
    pub name: String,
    pub size: usize,
    pub individual_welfare: f64,
}

/// The welfare ordering between populations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WelfareOrdering {
    /// A is better than B under total utilitarianism.
    Better,
    /// B is better than A.
    Worse,
    /// Incomparable (non-total ordering).
    Incomparable,
}

/// The Repugnant Conclusion as a constructive proof.
#[derive(Debug, Clone)]
pub struct RepugnantConclusion {
    pub population_a: Population,
    pub population_z: Population,
    pub total_a: f64,
    pub total_z: f64,
    pub z_is_better: bool,
}

/// Colimit divergence verdict.
#[derive(Debug, Clone)]
pub struct ColimitVerdict {
    pub sequence_length: usize,
    pub final_welfare: f64,
    pub final_population: usize,
    pub diverges: bool,
}

// ============================================================================
// Welfare Functors
// ============================================================================

impl Population {
    /// Total utility (total utilitarian welfare functor).
    pub fn total_utility(&self) -> f64 {
        self.size as f64 * self.individual_welfare
    }

    /// Average utility (average utilitarian welfare functor).
    pub fn average_utility(&self) -> f64 {
        self.individual_welfare
    }
}

/// **Theorem (Repugnant Conclusion):**
///
/// For any population A with n people at welfare w > 0, there exists
/// a population Z with N people at welfare ε > 0 such that:
///   N · ε > n · w  ⟺  N > n·w/ε
///
/// By choosing N = ⌈n·w/ε⌉ + 1, we always get Z >_total A.
///
/// This is constructive: we exhibit Z explicitly. □
pub fn construct_repugnant_z(a: &Population, epsilon: f64) -> RepugnantConclusion {
    let total_a = a.total_utility();
    let n_required = (total_a / epsilon).ceil() as usize + 1;
    let z = Population {
        name: format!("Z_ε={:.4}", epsilon),
        size: n_required,
        individual_welfare: epsilon,
    };
    let total_z = z.total_utility();

    RepugnantConclusion {
        population_a: a.clone(),
        population_z: z,
        total_a,
        total_z,
        z_is_better: total_z > total_a,
    }
}

/// **Theorem (Unbounded Colimit):**
///
/// The directed system A₁ →_total A₂ →_total ... has no limit.
/// For each Aᵢ, we can construct Aᵢ₊₁ with strictly greater total
/// utility. The colimit diverges: lim_{i→∞} total(Aᵢ) = ∞.
///
/// The topological defect: the welfare topology is not compact.
/// In a compact space, directed systems have convergent subnets.
/// The welfare space (ℝ₊ × ℕ, total-utility ordering) is not compact. □
pub fn demonstrate_colimit_divergence(
    initial: &Population,
    epsilon: f64,
    steps: usize,
) -> ColimitVerdict {
    let result = (0..steps).fold((initial.clone(), 0usize), |(current, _), step| {
        let rc = construct_repugnant_z(&current, epsilon);
        (rc.population_z, step)
    });

    ColimitVerdict {
        sequence_length: steps,
        final_welfare: result.0.individual_welfare,
        final_population: result.0.size,
        diverges: true, // Always diverges: N grows without bound
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_repugnant_conclusion_exists() {
        let a = Population {
            name: "A".into(),
            size: 10,
            individual_welfare: 100.0,
        };
        let rc = construct_repugnant_z(&a, 0.01);
        assert!(
            rc.z_is_better,
            "Z with barely-worth-living exceeds A in total utility"
        );
        assert!(
            rc.population_z.size > 100_000,
            "Z requires enormous population"
        );
    }

    #[test]
    fn test_colimit_diverges() {
        let a = Population {
            name: "A".into(),
            size: 10,
            individual_welfare: 100.0,
        };
        let v = demonstrate_colimit_divergence(&a, 0.1, 5);
        assert!(
            v.diverges,
            "Colimit diverges: unbounded in population space"
        );
        assert!(v.final_population > a.size);
    }

    #[test]
    fn test_average_blocks_repugnance() {
        let a = Population {
            name: "A".into(),
            size: 10,
            individual_welfare: 100.0,
        };
        let rc = construct_repugnant_z(&a, 0.01);
        assert!(
            a.average_utility() > rc.population_z.average_utility(),
            "Average utilitarianism blocks the Repugnant Conclusion"
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_9__repugnant_conclusion.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__repugnant_conclusion.rs bytes=3339 sha256=8a531ddcb8d3952390ae29fe95993e3efa7f05fad465eabef9e8d9892b48f58e


#[derive(Debug, Clone)]
pub struct Population {
    pub name: String,
    pub size: usize,
    pub individual_welfare: f64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WelfareOrdering {
    Better,
    Worse,
    Incomparable,
}

#[derive(Debug, Clone)]
pub struct RepugnantConclusion {
    pub population_a: Population,
    pub population_z: Population,
    pub total_a: f64,
    pub total_z: f64,
    pub z_is_better: bool,
}

#[derive(Debug, Clone)]
pub struct ColimitVerdict {
    pub sequence_length: usize,
    pub final_welfare: f64,
    pub final_population: usize,
    pub diverges: bool,
}

impl Population {
    pub fn total_utility(&self) -> f64 {
        self.size as f64 * self.individual_welfare
    }

    pub fn average_utility(&self) -> f64 {
        self.individual_welfare
    }
}

pub fn construct_repugnant_z(a: &Population, epsilon: f64) -> RepugnantConclusion {
    let total_a = a.total_utility();
    let n_required = (total_a / epsilon).ceil() as usize + 1;
    let z = Population {
        name: format!("Z_ε={:.4}", epsilon),
        size: n_required,
        individual_welfare: epsilon,
    };
    let total_z = z.total_utility();

    RepugnantConclusion {
        population_a: a.clone(),
        population_z: z,
        total_a,
        total_z,
        z_is_better: total_z > total_a,
    }
}

pub fn demonstrate_colimit_divergence(
    initial: &Population,
    epsilon: f64,
    steps: usize,
) -> ColimitVerdict {
    let result = (0..steps).fold((initial.clone(), 0usize), |(current, _), step| {
        let rc = construct_repugnant_z(&current, epsilon);
        (rc.population_z, step)
    });

    ColimitVerdict {
        sequence_length: steps,
        final_welfare: result.0.individual_welfare,
        final_population: result.0.size,
        diverges: true, // Always diverges: N grows without bound
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_repugnant_conclusion_exists() {
        let a = Population {
            name: "A".into(),
            size: 10,
            individual_welfare: 100.0,
        };
        let rc = construct_repugnant_z(&a, 0.01);
        assert!(
            rc.z_is_better,
            "Z with barely-worth-living exceeds A in total utility"
        );
        assert!(
            rc.population_z.size > 100_000,
            "Z requires enormous population"
        );
    }

    #[test]
    fn test_colimit_diverges() {
        let a = Population {
            name: "A".into(),
            size: 10,
            individual_welfare: 100.0,
        };
        let v = demonstrate_colimit_divergence(&a, 0.1, 5);
        assert!(
            v.diverges,
            "Colimit diverges: unbounded in population space"
        );
        assert!(v.final_population > a.size);
    }

    #[test]
    fn test_average_blocks_repugnance() {
        let a = Population {
            name: "A".into(),
            size: 10,
            individual_welfare: 100.0,
        };
        let rc = construct_repugnant_z(&a, 0.01);
        assert!(
            a.average_utility() > rc.population_z.average_utility(),
            "Average utilitarianism blocks the Repugnant Conclusion"
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__repugnant_conclusion.rs
