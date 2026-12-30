import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Model.Chernoff

open ValuedModule RankModule MetricLattice Filter Topology MeasureTheory Discrete Gaussian
open scoped NNReal CatZeroCone

noncomputable section

namespace ExactProducts

namespace PreModel

open PartitionProfile

variable {K : Type} [Field K] (G : PreModel K)

theorem val_top : val (⊤ : G.M.Sub Unit) = 1 := by
  simp [val_eq_dim, dim_top]

theorem filtration_zero : G.filtration 0 = 0 := by
  simpa only [_root_.zero_smul, EuclideanCone.zero_smul] using G.filtration_nnreal_smul 0 0

theorem val_step_smul (g : Symmetry) (x a) :
    val ((G.filtration (g • x)).step a) = val ((G.filtration x).step a) := by
  rw [G.filtration_smul]
  exact (G.action g).dim_app _

theorem norm_smul_eq (g : Symmetry) (x) : ‖G.filtration (g • x)‖ = ‖G.filtration x‖ := by
  rw [G.filtration_smul]
  exact (G.action g).norm_mapFiltration _

theorem exists_filtration_smul_eq {c₀ c₁ : ℝ≥0} (unit : c₀ ^ 2 + c₁ ^ 2 = 1) (ξ) :
    ∃ g : Symmetry, G.filtration (g • ofCoeffs ξ) =
      G.filtration (Symmetry.copy 0 • c₀ • ofCoeffs ξ) ∔
        G.filtration (Symmetry.copy 1 • c₁ • ofCoeffs ξ) := by
  have unit' : (![c₀, c₁] : Fin 2 → ℝ≥0) 0 ^ 2 + (![c₀, c₁] : Fin 2 → ℝ≥0) 1 ^ 2 = 1 := unit
  refine ⟨.rotation unit', ?_⟩
  have rotated {c : Fin 2 → ℝ≥0} (u : c 0 ^ 2 + c 1 ^ 2 = 1) (η) :
      Symmetry.rotation u • ofCoeffs η = ofCoeffs (rotateCoeffs c η) := rotate_ofCoeffs c η
  rw [← ofCoeffs_smul, ← ofCoeffs_smul, rotated, rotated, rotated, ← G.filtration_ofCoeffs_add]
  congr 2
  simp only [rotateCoeffs_eq]
  simp

theorem mean_eq_zero (ξ) : (G.filtration (ofCoeffs ξ)).mean = 0 := by
  have moved (g : Symmetry) (x) : (G.filtration (g • x)).mean = (G.filtration x).mean := by
    rw [G.filtration_smul]
    exact RealFiltration.mean_map ..
  obtain ⟨g, eq⟩ := G.exists_filtration_smul_eq (c₀ := 3 / 5) (c₁ := 4 / 5) (by norm_num) ξ
  have means := congrArg RealFiltration.mean eq
  rw [RealFiltration.mean_coneAdd, moved, moved, moved, G.filtration_nnreal_smul,
    G.filtration_nnreal_smul, RealFiltration.mean_smul, RealFiltration.mean_smul] at means
  push_cast at means
  linarith

theorem norm_neg_eq (ξ) : ‖G.filtration (ofCoeffs (-ξ))‖ = ‖G.filtration (ofCoeffs ξ)‖ := by
  have opposite : EuclideanCone.IsOpposite (G.filtration (ofCoeffs ξ))
      (G.filtration (ofCoeffs (-ξ))) := by
    rw [EuclideanCone.IsOpposite, ← G.filtration_ofCoeffs_add, add_neg_cancel, ofCoeffs_zero,
      G.filtration_zero]
  exact opposite.norm_eq

theorem one_sub_val_step_le (ξ r) : 1 - val ((G.filtration (ofCoeffs ξ)).step r) ≤
    val ((G.filtration (ofCoeffs (-ξ))).step (-r)) := by
  have spans := RealFiltration.step_coneAdd_le_sup (G.filtration (ofCoeffs ξ))
    (G.filtration (ofCoeffs (-ξ))) r (-r)
  rw [← G.filtration_ofCoeffs_add, add_neg_cancel, add_neg_cancel, ofCoeffs_zero,
    G.filtration_zero, RealFiltration.step_zero, ite_eq_left le_rfl] at spans
  linarith [(val_mono spans).trans (CompleteMetricLattice.val_sup_le ..), G.val_top]

end PreModel

end ExactProducts
