import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem VDetMat_det_le {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
    {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) (b : ι → Γ)
    (h : ∀ i j, v (M i j) ≤ b j) : v M.det ≤ ∏ j, b j := by
  rw [Matrix.det_apply]
  refine Valuation.map_sum_le _ (fun σ _ => ?_)
  have h1 : v (Equiv.Perm.sign σ • ∏ i, M (σ i) i) = v (∏ i, M (σ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs]
    · rw [one_smul]
    · rw [Units.neg_smul, one_smul, Valuation.map_neg]
  rw [h1, map_prod]
  exact Finset.prod_le_prod' (fun i _ => h (σ i) i)

variable {k F K₁ : Type} [Field k] [Field F] [Field K₁] [Algebra k F] [Algebra k K₁]

theorem VDetMat_pull_le (z : F →ₐ[k] K₁) {P : HPlace k K₁} {w : HPlace k F} (hw : VBelow z P w)
    {π : F} {T₁ : K₁} (hπ : IsUnif w π) (e : ℤ)
    (he : P.1.valuation (z π) = P.1.valuation T₁ ^ e) (g : F) (n : ℤ)
    (hg : w.1.valuation g ≤ w.1.valuation π ^ n) :
    P.1.valuation (z g) ≤ P.1.valuation T₁ ^ (e * n) := by
  have hπ0 : π ≠ 0 := by
    intro h0
    exact Voc_unif_ne_zero w hπ (by rw [h0, map_zero])
  have hvπ : w.1.valuation π ≠ 0 := Voc_unif_ne_zero w hπ
  set u := g * π ^ (-n)
  have hu : w.1.valuation u ≤ 1 := by
    rw [map_mul, map_zpow₀]
    calc w.1.valuation g * w.1.valuation π ^ (-n) ≤ w.1.valuation π ^ n * w.1.valuation π ^ (-n) := by
          gcongr
      _ = 1 := by rw [← zpow_add₀ hvπ, add_neg_cancel, zpow_zero]
  have huw : u ∈ w.1 := (w.1.valuation_le_one_iff u).1 hu
  rw [hw] at huw
  have hzu : P.1.valuation (z u) ≤ 1 := (P.1.valuation_le_one_iff _).2 huw
  have hg' : g = u * π ^ n := by
    simp only [u]
    rw [mul_assoc, ← zpow_add₀ hπ0, neg_add_cancel, zpow_zero, mul_one]
  rw [hg', map_mul, map_zpow₀, map_mul, map_zpow₀, he, ← zpow_mul]
  exact mul_le_of_le_one_left' hzu

theorem VDetMat_pull_lt (z : F →ₐ[k] K₁) {P : HPlace k K₁} {w : HPlace k F} (hw : VBelow z P w)
    (x : F) (hx : w.1.valuation x ≤ 1) (hzx : P.1.valuation (z x) < 1) : w.1.valuation x < 1 := by
  refine lt_of_le_of_ne hx (fun h1 => ?_)
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  have hinv : w.1.valuation x⁻¹ ≤ 1 := by rw [map_inv₀, h1, inv_one]
  have hm : x⁻¹ ∈ w.1 := (w.1.valuation_le_one_iff _).1 hinv
  rw [hw] at hm
  have h2 : P.1.valuation (z x⁻¹) ≤ 1 := (P.1.valuation_le_one_iff _).2 hm
  rw [map_inv₀, map_inv₀] at h2
  have h3 : P.1.valuation (z x) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]
    exact (map_ne_zero z).2 hx0
  have := (inv_le_one₀ (zero_lt_iff.2 h3)).1 h2
  exact absurd hzx (not_lt.2 this)

end G
end PadicSections
