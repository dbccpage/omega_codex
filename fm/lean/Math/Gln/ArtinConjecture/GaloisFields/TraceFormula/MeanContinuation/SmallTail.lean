import Gln.ArtinConjecture.GaloisFields.TraceFormula.MeanContinuation.EulerProductBound
set_option autoImplicit false
open Complex Filter Topology
noncomputable section
namespace ArtinGaloisProofs.a12_l6h
open ArtinGalois.AW ArtinGalois.AW.Places

theorem two_rpow_neg_le (σ : ℝ) (hσ : 0 < σ) : (2 : ℝ) ^ (-σ) ≤ 2 / σ := by
  have h2 : σ / 2 ≤ (2 : ℝ) ^ σ := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have := Real.add_one_le_exp (Real.log 2 * σ)
    have hl : (1 / 2 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    nlinarith
  rw [Real.rpow_neg (by norm_num)]
  have hp : 0 < (2 : ℝ) ^ σ := by positivity
  rw [inv_eq_one_div, div_le_div_iff₀ hp hσ]
  linarith

theorem small_tail (B : Places) (hAx : B.HasBoundedNormMultiplicity) (K : ℝ) : ∃ σ₁ : ℝ, 0 < σ₁ ∧ ∀ σ ≥ σ₁,
    Summable (fun v : B.V => |K| * ((B.q v : ℕ) : ℝ) ^ (-2 - σ)) ∧
      Real.exp (∑' v : B.V, |K| * ((B.q v : ℕ) : ℝ) ^ (-2 - σ)) - 1 ≤ 1 / 2 := by
  have hS := summable_q B hAx 2 (by norm_num)
  set S := ∑' v : B.V, ((B.q v : ℕ) : ℝ) ^ (-(2 : ℝ))
  have hS0 : 0 ≤ S := tsum_nonneg fun v => by positivity
  have hq2 : ∀ v, (2 : ℝ) ≤ ((B.q v : ℕ) : ℝ) := fun v => by exact_mod_cast hAx.1 v
  refine ⟨8 * |K| * S + 1, by positivity, fun σ hσ => ?_⟩
  have hσ0 : 0 < σ := by have : 0 ≤ 8 * |K| * S := by positivity
                         linarith
  have hterm : ∀ v, |K| * ((B.q v : ℕ) : ℝ) ^ (-2 - σ) ≤ (|K| * (2 : ℝ) ^ (-σ)) * ((B.q v : ℕ) : ℝ) ^ (-(2 : ℝ)) := by
    intro v
    have hq : 0 < ((B.q v : ℕ) : ℝ) := by linarith [hq2 v]
    rw [show (-2 - σ) = -(2 : ℝ) + -σ by ring, Real.rpow_add hq]
    have : ((B.q v : ℕ) : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (hq2 v) (by linarith)
    have h0 : 0 ≤ ((B.q v : ℕ) : ℝ) ^ (-(2 : ℝ)) := by positivity
    calc |K| * (((B.q v : ℕ) : ℝ) ^ (-(2 : ℝ)) * ((B.q v : ℕ) : ℝ) ^ (-σ))
        = |K| * ((B.q v : ℕ) : ℝ) ^ (-σ) * ((B.q v : ℕ) : ℝ) ^ (-(2 : ℝ)) := by ring
      _ ≤ |K| * (2 : ℝ) ^ (-σ) * ((B.q v : ℕ) : ℝ) ^ (-(2 : ℝ)) := by gcongr
  have hsum : Summable (fun v : B.V => |K| * ((B.q v : ℕ) : ℝ) ^ (-2 - σ)) :=
    Summable.of_nonneg_of_le (fun v => by positivity) hterm (hS.mul_left _)
  refine ⟨hsum, ?_⟩
  set X := |K| * (2 : ℝ) ^ (-σ) * S
  have hle : ∑' v : B.V, |K| * ((B.q v : ℕ) : ℝ) ^ (-2 - σ) ≤ X := by
    calc _ ≤ ∑' v : B.V, (|K| * (2 : ℝ) ^ (-σ)) * ((B.q v : ℕ) : ℝ) ^ (-(2 : ℝ)) :=
          hsum.tsum_le_tsum hterm (hS.mul_left _)
      _ = X := by rw [tsum_mul_left]
  have hX0 : 0 ≤ X := by positivity
  have hX : X ≤ 1 / 4 := by
    have h2 := two_rpow_neg_le σ hσ0
    have : X ≤ |K| * (2 / σ) * S := by
      have : 0 ≤ |K| := abs_nonneg K
      unfold X; gcongr
    have h3 : |K| * (2 / σ) * S ≤ 1 / 4 := by
      rw [show |K| * (2 / σ) * S = (2 * |K| * S) / σ by ring, div_le_iff₀ hσ0]
      linarith
    linarith
  have hx1 : |X| ≤ 1 := by rw [abs_of_nonneg hX0]; linarith
  have habs := Real.abs_exp_sub_one_le hx1
  rw [abs_of_nonneg hX0] at habs
  have hm : Real.exp (∑' v : B.V, |K| * ((B.q v : ℕ) : ℝ) ^ (-2 - σ)) ≤ Real.exp X := Real.exp_le_exp.mpr hle
  have := (le_abs_self (Real.exp X - 1)).trans habs
  linarith
end ArtinGaloisProofs.a12_l6h
