import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Model.Mean
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Model.Layers

open ValuedModule RankModule MetricLattice Filter Topology MeasureTheory Discrete Gaussian
open scoped NNReal CatZeroCone

noncomputable section

namespace ExactProducts

namespace PreModel

open PartitionProfile

variable {K : Type} [Field K] {G : PreModel K}

theorem Independent.val_step_sqrt_le (indep : G.Independent) (ξ : Site →₀ ℝ)
    (int : Integrable fun a => Real.exp a * val ((G.filtration (ofCoeffs ξ)).step a))
    {h : ℝ} (hh : 0 < h) (k : ℕ) (r : ℝ) :
    val ((G.filtration (NNReal.sqrt k • ofCoeffs ξ)).step r) ≤
      (Real.exp h * ∫ a, Real.exp a * val ((G.filtration (ofCoeffs ξ)).step a)) ^ k *
        Real.exp (-r) := by
  induction k generalizing r with
  | zero =>
    have zero : NNReal.sqrt ((0 : ℕ) : ℝ≥0) • ofCoeffs ξ = 0 := by simp
    rw [zero, G.filtration_zero, pow_zero, one_mul, RealFiltration.step_zero]
    split_ifs with nonpos
    · rw [G.val_top]
      exact Real.one_le_exp (by linarith)
    · rw [CompleteMetricLattice.val_bot]
      positivity
  | succ k ih =>
    obtain ⟨s, hs⟩ : ∃ s, s = NNReal.sqrt ((k + 1 : ℕ) : ℝ≥0) := ⟨_, rfl⟩
    have square : s ^ 2 = 1 + k := by rw [hs, NNReal.sq_sqrt, Nat.cast_succ, add_comm]
    have ne : s ≠ 0 := fun zero => by simpa [zero] using square.symm
    have unit : s⁻¹ ^ 2 + (NNReal.sqrt k * s⁻¹) ^ 2 = 1 := by
      rw [mul_pow, NNReal.sq_sqrt, ← one_add_mul, ← square, ← mul_pow, mul_inv_cancel₀ ne, one_pow]
    obtain ⟨g, eq⟩ := G.exists_filtration_smul_eq unit (s • ξ)
    have first : s⁻¹ • s • ofCoeffs ξ = ofCoeffs ξ := by
      rw [smul_smul, inv_mul_cancel₀ ne, one_smul]
    have second : (NNReal.sqrt k * s⁻¹) • s • ofCoeffs ξ = NNReal.sqrt k • ofCoeffs ξ := by
      rw [smul_smul, inv_mul_cancel_right₀ ne]
    rw [ofCoeffs_smul, first, second] at eq
    obtain ⟨D, tails⟩ := G.exists_tail_le (Symmetry.copy 0 • ofCoeffs ξ)
    have bound := val_le_of_layers G.val_top (G.filtration (Symmetry.copy 0 • ofCoeffs ξ))
      (G.filtration (Symmetry.copy 1 • NNReal.sqrt k • ofCoeffs ξ)).step
      (C := (G.filtration (g • s • ofCoeffs ξ)).step r) (c := r) tails
      (by simpa only [G.val_step_smul] using int)
      (fun a b => by rw [G.val_step_smul, G.val_step_smul]; exact indep _ _ a b)
      (fun b => (G.val_step_smul ..).trans_le (ih b))
      (fun a => by
        have le := RealFiltration.step_coneAdd_le_sup (G.filtration (Symmetry.copy 0 • ofCoeffs ξ))
          (G.filtration (Symmetry.copy 1 • NNReal.sqrt k • ofCoeffs ξ)) a (r - a)
        rwa [add_sub_cancel, ← eq] at le) hh
    simp only [G.val_step_smul] at bound
    rw [← hs, pow_succ]
    exact bound

end PreModel

end ExactProducts
