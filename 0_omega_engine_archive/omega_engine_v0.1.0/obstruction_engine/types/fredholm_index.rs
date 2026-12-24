// ═══════════════════════════════════════════════════════════════════
// Fredholm Index — Dimensional Stabilization Invariant
// ═══════════════════════════════════════════════════════════════════
//
// Computes the virtual Fredholm index for pseudoholomorphic curve
// moduli spaces under different constraint regimes.
//
// The central insight: point constraints have codimension 2(n-1) each,
// which grows with ambient dimension n, causing the Fredholm index to
// become negative under stabilization (X × ℂ^N). Tangency constraints
// have codimension 2(k-1) each, which is fixed regardless of n.
//
// A negative Fredholm index means the moduli space of valid logical
// paths is empty — the reasoning is overconstrained, creating a
// topological tear (H^n ≠ 0) that cannot be resolved.
//
// This type is DIAGNOSTIC. It does NOT evaluate, score, accept, or
// make descent decisions. It reports whether a constraint configuration
// is dimensionally stable.

/// Fredholm index configuration for a pseudoholomorphic curve with constraints.
///
/// For genus-0 rational curves (g = 0) in a symplectic manifold of
/// real dimension 2n, the virtual index formula is:
///
/// ```text
/// ind(u) = (n-3)(2-2g) + 2c₁(A) + #Γ⁺ + #Γ⁻ - Σ codim(constraints)
/// ```
///
/// For our setting (g=0, single negative end):
///
/// ```text
/// ind = 2(n-3) + 2c₁ + #Γ⁺ + 1 - Σ codim
/// ```
///
/// INVARIANT: If `ind < 0`, the moduli space is empty and repair
/// at this constraint configuration will create a logical tear.
#[derive(Debug, Clone)]
pub struct FredholmIndex {
    /// Ambient complex dimension n (half the real dimension).
    /// In the reasoning context: proxy for context window / trace length.
    pub ambient_dim: usize,
    /// First Chern class contribution c₁(A).
    /// Typically 1 for simple disc-type curves.
    pub c1_class: i64,
    /// Number of positive punctures (input Reeb orbits / premises).
    pub positive_ends: usize,
    /// Number of negative punctures (output Reeb orbits / conclusions).
    /// The theory requires exactly 1 for definitive conclusion.
    pub negative_ends: usize,
    /// Number of distinct point constraints (pass-through facts).
    pub point_constraints: usize,
    /// Tangency orders for local tangency constraints.
    /// Each entry k means tangency of order (k-1) to a local divisor.
    pub tangency_orders: Vec<usize>,
}

/// Result of Fredholm index computation.
#[derive(Debug, Clone)]
pub struct FredholmDiagnostic {
    /// The computed Fredholm index.
    pub index: i64,
    /// Whether the moduli space is nonempty (index ≥ 0).
    pub is_stable: bool,
    /// The total codimension from constraints.
    pub constraint_codimension: i64,
    /// The base index before constraints.
    pub base_index: i64,
}

impl FredholmIndex {
    /// Compute the base index (before any constraints).
    ///
    /// ```text
    /// base = 2(n-3) + 2c₁ + #Γ⁺ + #Γ⁻
    /// ```
    fn base_index(&self) -> i64 {
        2 * (self.ambient_dim as i64 - 3)
            + 2 * self.c1_class
            + self.positive_ends as i64
            + self.negative_ends as i64
    }

    /// Compute the Fredholm index under point constraints.
    ///
    /// Each point constraint has codimension 2(n-1), which grows
    /// linearly with the ambient dimension n. This is the source
    /// of dimensional instability.
    pub fn diagnose_points(&self) -> FredholmDiagnostic {
        let base = self.base_index();
        let codim = 2 * (self.ambient_dim as i64 - 1) * self.point_constraints as i64;
        let index = base - codim;
        FredholmDiagnostic {
            index,
            is_stable: index >= 0,
            constraint_codimension: codim,
            base_index: base,
        }
    }

    /// Compute the Fredholm index under tangency constraints.
    ///
    /// Each tangency of order (k-1) at a single divisor has
    /// codimension 2(k-1), which is FIXED regardless of ambient
    /// dimension n. This is why tangency constraints are
    /// dimensionally stable.
    pub fn diagnose_tangency(&self) -> FredholmDiagnostic {
        let base = self.base_index();
        let codim: i64 = self
            .tangency_orders
            .iter()
            .map(|&k| 2 * (k.saturating_sub(1) as i64))
            .sum();
        let index = base - codim;
        FredholmDiagnostic {
            index,
            is_stable: index >= 0,
            constraint_codimension: codim,
            base_index: base,
        }
    }

    /// Returns the maximum tangency order k such that the Fredholm
    /// index remains non-negative (the moduli space stays nonempty).
    ///
    /// ```text
    /// ind ≥ 0  ⟺  k ≤ (base + 2) / 2 = n - 3 + c₁ + (#Γ⁺ + #Γ⁻)/2 + 1
    /// ```
    ///
    /// This is the budget for tangency order at a single constraint.
    pub fn max_stable_tangency_order(&self) -> usize {
        let base = self.base_index();
        // ind = base - 2(k-1) ≥ 0  ⟹  k ≤ base/2 + 1
        let max_k = (base / 2 + 1).max(0) as usize;
        max_k
    }

    /// Given a number of point constraints that would be injected,
    /// compute the equivalent tangency order that carries the same
    /// "information density" but remains stable.
    ///
    /// Strategy: total codim from n_points point constraints is
    /// 2(n-1)·n_points. We solve for tangency order k such that
    /// 2(k-1) = 2(n-1)·n_points, giving k = (n-1)·n_points + 1.
    /// Then clamp to max_stable_tangency_order.
    pub fn equivalent_tangency_order(&self, n_points: usize) -> usize {
        let raw_k = (self.ambient_dim.saturating_sub(1)) * n_points + 1;
        raw_k.min(self.max_stable_tangency_order())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn standard_config(dim: usize) -> FredholmIndex {
        FredholmIndex {
            ambient_dim: dim,
            c1_class: 1,
            positive_ends: 1,
            negative_ends: 1,
            point_constraints: 0,
            tangency_orders: vec![],
        }
    }

    #[test]
    fn base_index_formula() {
        let fi = standard_config(4);
        // base = 2(4-3) + 2(1) + 1 + 1 = 2 + 2 + 2 = 6
        assert_eq!(fi.base_index(), 6);
    }

    #[test]
    fn point_constraints_scale_with_dimension() {
        // In dim 4: codim per point = 2(4-1) = 6
        let fi = FredholmIndex {
            point_constraints: 1,
            ..standard_config(4)
        };
        let diag = fi.diagnose_points();
        assert_eq!(diag.constraint_codimension, 6);
        assert_eq!(diag.index, 0); // barely stable

        // In dim 50: codim per point = 2(50-1) = 98
        let fi50 = FredholmIndex {
            point_constraints: 1,
            ..standard_config(50)
        };
        let diag50 = fi50.diagnose_points();
        assert_eq!(diag50.constraint_codimension, 98);
        // base = 2(47) + 2 + 2 = 98, index = 98 - 98 = 0
        assert_eq!(diag50.index, 0);

        // Two points in dim 50: index = 98 - 196 = -98
        let fi50_2 = FredholmIndex {
            point_constraints: 2,
            ..standard_config(50)
        };
        assert!(
            fi50_2.diagnose_points().index < 0,
            "Two points in dim 50 must be unstable"
        );
    }

    #[test]
    fn tangency_constraints_dimension_independent() {
        // Order-3 tangency: codim = 2(3-1) = 4, regardless of ambient dim
        for n in [4, 10, 50, 100, 500] {
            let fi = FredholmIndex {
                tangency_orders: vec![3],
                ..standard_config(n)
            };
            let diag = fi.diagnose_tangency();
            assert_eq!(
                diag.constraint_codimension, 4,
                "Tangency codim should be 4 at dim {n}, got {}",
                diag.constraint_codimension
            );
            assert!(
                diag.is_stable,
                "Order-3 tangency should be stable at dim {n}"
            );
        }
    }

    #[test]
    fn max_stable_tangency_order_grows_with_dim() {
        let fi4 = standard_config(4);
        let fi100 = standard_config(100);
        assert!(fi100.max_stable_tangency_order() > fi4.max_stable_tangency_order());
    }

    #[test]
    fn equivalent_tangency_is_clamped() {
        let fi = standard_config(10);
        let max_k = fi.max_stable_tangency_order();
        // Requesting 100 point constraints worth → should clamp
        let equiv = fi.equivalent_tangency_order(100);
        assert!(equiv <= max_k);
    }
}
