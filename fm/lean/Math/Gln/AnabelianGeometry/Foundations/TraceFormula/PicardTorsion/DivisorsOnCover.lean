import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCovers.Basic

noncomputable section

namespace PadicSections
namespace G
namespace UnramifiedCoverDivisors

open B V K UnramifiedGaloisCover

variable {k K F' : Type} [Field k] [Field K] [Field F'] [Algebra k K] [Algebra k F']
  [Algebra K F'] [IsScalarTower k K F']

theorem res_push (cv : UnramifiedGaloisCover₂ k K F') (σ : F' ≃ₐ[K] F') (W : HPlace k F') :
    cv.res (HPlace.push (ConstantPreservingAut₄ σ) W) = cv.res W := by
  apply Subtype.ext
  have h1 := (cv.hres (HPlace.push (ConstantPreservingAut₄ σ) W)).1
  have h2 := (cv.hres W).1
  unfold PlaceLiesOver₅ at h1 h2
  rw [← h1, ← h2]
  ext x
  simp only [ValuationSubring.mem_comap, HPlace.push, ConstantPreservingAut₄]
  change σ.symm (algebraMap K F' x) ∈ W.1 ↔ algebraMap K F' x ∈ W.1
  rw [AlgEquiv.commutes]

theorem pull_fix (cv : UnramifiedGaloisCover₂ k K F') (σ : F' ≃ₐ[K] F') (D : HDiv k K) :
    HDiv.push (ConstantPreservingAut₄ σ) (cv.pull D) = cv.pull D := by
  ext W
  obtain ⟨W0, rfl⟩ : ∃ W0, HPlace.push (ConstantPreservingAut₄ (k := k) σ) W0 = W :=
    ⟨_, HPlace.push_inv _ W⟩
  rw [HDiv.push_apply, UnramifiedGaloisCover₂.pull_apply, UnramifiedGaloisCover₂.pull_apply, res_push]

theorem div_n {L : Type} (n : ℕ) (X : L →₀ ℤ) (h : ∀ W, (n : ℤ) ∣ X W) :
    ∃ M : L →₀ ℤ, n • M = X := by
  refine ⟨Finsupp.mapRange (fun z => z / (n : ℤ)) (by simp) X, ?_⟩
  ext W
  simp only [Finsupp.smul_apply, Finsupp.mapRange_apply, nsmul_eq_mul]
  exact Int.mul_ediv_cancel' (h W)

theorem val_one_iff {A : Type} [Field A] (W : ValuationSubring A) {y : A} (hy : y ≠ 0) :
    W.valuation y = 1 ↔ y ∈ W ∧ y⁻¹ ∈ W := by
  rw [← W.valuation_le_one_iff, ← W.valuation_le_one_iff, map_inv₀]
  constructor
  · intro h; rw [h]; simp
  · rintro ⟨h1, h2⟩
    have h0 : W.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
    exact le_antisymm h1 (by
      by_contra hlt
      rw [not_le] at hlt
      have := one_lt_inv_iff₀.2 ⟨zero_lt_iff.2 h0, hlt⟩
      exact absurd h2 (not_le.2 this))

theorem val_eq_zpow_iff {A B : Type} [Field A] [Field B] (f : A →+* B) (W : ValuationSubring A)
    (O : ValuationSubring B) (hO : O.comap f = W) {x t : A} (hx : x ≠ 0) (ht : t ≠ 0) (z : ℤ) :
    W.valuation x = W.valuation t ^ z ↔ O.valuation (f x) = O.valuation (f t) ^ z := by
  have hy : x * (t ^ z)⁻¹ ≠ 0 := mul_ne_zero hx (inv_ne_zero (zpow_ne_zero _ ht))
  have hfy : f (x * (t ^ z)⁻¹) ≠ 0 := (map_ne_zero f).2 hy
  have e1 : W.valuation x = W.valuation t ^ z ↔ W.valuation (x * (t ^ z)⁻¹) = 1 := by
    rw [map_mul, map_inv₀, map_zpow₀, mul_inv_eq_one₀ (zpow_ne_zero _ ((Valuation.ne_zero_iff _).2 ht))]
  have e2 : O.valuation (f x) = O.valuation (f t) ^ z ↔ O.valuation (f (x * (t ^ z)⁻¹)) = 1 := by
    rw [map_mul, map_inv₀, map_zpow₀, map_mul, map_inv₀, map_zpow₀,
      mul_inv_eq_one₀ (zpow_ne_zero _ ((Valuation.ne_zero_iff _).2 ((map_ne_zero f).2 ht)))]
  rw [e1, e2, val_one_iff W hy, val_one_iff O hfy, ← map_inv₀, ← hO]
  simp only [ValuationSubring.mem_comap]

end UnramifiedCoverDivisors
end G
end PadicSections
