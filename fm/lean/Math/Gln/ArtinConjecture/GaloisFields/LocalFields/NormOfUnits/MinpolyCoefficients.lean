import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.normUnit

def rpowAbv (L : Type*) [NormedField L] [IsUltrametricDist L] (β : ℝ) (hβ : 0 < β) :
    AbsoluteValue L ℝ where
  toFun x := ‖x‖ ^ β
  map_mul' x y := by
    simp only [norm_mul]
    exact Real.mul_rpow (norm_nonneg _) (norm_nonneg _)
  nonneg' x := Real.rpow_nonneg (norm_nonneg _) _
  eq_zero' x := by
    rw [Real.rpow_eq_zero (norm_nonneg _) hβ.ne', norm_eq_zero]
  add_le' x y := by
    have h := IsUltrametricDist.norm_add_le_max x y
    calc ‖x + y‖ ^ β ≤ (max ‖x‖ ‖y‖) ^ β := Real.rpow_le_rpow (norm_nonneg _) h hβ.le
      _ ≤ ‖x‖ ^ β + ‖y‖ ^ β := by
        rcases le_total ‖x‖ ‖y‖ with hxy | hxy
        · rw [max_eq_right hxy]; linarith [Real.rpow_nonneg (norm_nonneg x) β]
        · rw [max_eq_left hxy]; linarith [Real.rpow_nonneg (norm_nonneg y) β]

theorem coeff_le_one {K L : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedField L] [IsUltrametricDist L] [Algebra K L] [FiniteDimensional K L]
    {ϖ : K} (hϖ0 : ϖ ≠ 0) (hϖ : ‖ϖ‖ < 1) {β : ℝ} (hβ : 0 < β)
    (hext : ∀ a : K, ‖algebraMap K L a‖ ^ β = ‖a‖) {u : L} (hu : ‖u‖ ≤ 1) (n : ℕ) :
    ‖(minpoly K u).coeff n‖ ≤ 1 := by
  let _ : NontriviallyNormedField K :=
    { ‹NormedField K› with
      non_trivial := ⟨ϖ⁻¹, by rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.2 hϖ0)).2 hϖ⟩ }
  have h := spectralNorm_unique_field_norm_ext (K := K) (f := rpowAbv L β hβ) (fun a => hext a) u
  have h2 : spectralNorm K L u ≤ 1 := by
    rw [← h]
    exact Real.rpow_le_one (norm_nonneg _) hu hβ.le
  exact (spectralValue_le_one_iff (minpoly.monic (Algebra.IsIntegral.isIntegral u))).1 h2 n

end ArtinGaloisProofs.normUnit
