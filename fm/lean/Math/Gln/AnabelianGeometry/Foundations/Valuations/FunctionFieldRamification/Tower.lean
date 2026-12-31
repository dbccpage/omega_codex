import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCovers.IntermediateCover
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannHurwitz.Orders

noncomputable section

namespace PadicSections
namespace G

open B V K

theorem comap_valuation_eq_iff {A L : Type} [Field A] [Field L] (f : A →+* L) (W : ValuationSubring L)
    (a b : A) :
    (W.comap f).valuation a = (W.comap f).valuation b ↔ W.valuation (f a) = W.valuation (f b) := by
  rw [le_antisymm_iff, le_antisymm_iff, UnramifiedSubcover.comap_val_le, UnramifiedSubcover.comap_val_le]

section Over

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]

theorem valuation_algebraMap_eq_one_of_place_over {W : HPlace k E} {P : HPlace k F} (h : PlaceLiesOver₅ W P) {u : F}
    (hu : P.1.valuation u = 1) : W.1.valuation (algebraMap F E u) = 1 := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have h1 : u ∈ P.1 := (P.1.valuation_le_one_iff u).1 hu.le
  have h2 : u⁻¹ ∈ P.1 := (P.1.valuation_le_one_iff _).1 (by rw [map_inv₀, hu, inv_one])
  rw [← h] at h1 h2
  rw [ValuationSubring.mem_comap] at h1 h2
  have a1 := (W.1.valuation_le_one_iff _).2 h1
  have a2 := (W.1.valuation_le_one_iff _).2 h2
  rw [map_inv₀, map_inv₀] at a2
  have hne : W.1.valuation (algebraMap F E u) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).2 hu0
  exact le_antisymm a1 ((inv_le_one₀ (zero_lt_iff.2 hne)).1 a2)

theorem valuation_algebraMap_eq_of_place_over {W : HPlace k E} {P : HPlace k F} (h : PlaceLiesOver₅ W P) {a b : F}
    (hb : b ≠ 0) (hab : P.1.valuation a = P.1.valuation b) :
    W.1.valuation (algebraMap F E a) = W.1.valuation (algebraMap F E b) := by
  have hvb : P.1.valuation b ≠ 0 := by rw [Valuation.ne_zero_iff]; exact hb
  have hu : P.1.valuation (a / b) = 1 := by rw [map_div₀, hab, div_self hvb]
  have h1 := valuation_algebraMap_eq_one_of_place_over h hu
  rw [map_div₀, map_div₀] at h1
  have hne : W.1.valuation (algebraMap F E b) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).2 hb
  exact (div_eq_one_iff_eq hne).1 h1

theorem place_ramificationIndex_unique {W : HPlace k E} {P : HPlace k F} {e₁ e₂ : ℕ}
    (h1 : LiesOverWithRamificationIndex W P e₁) (h2 : LiesOverWithRamificationIndex W P e₂) (hP : ∃ t, IsUnif P t)
    (hW : ∃ t, IsUnif W t) : e₁ = e₂ := by
  obtain ⟨t, ht⟩ := hP
  obtain ⟨t', ht'⟩ := hW
  have a1 := h1.2 t t' ht ht'
  have a2 := h2.2 t t' ht ht'
  rw [a1] at a2
  have h0 : 0 < W.1.valuation t' := by
    rw [pos_iff_ne_zero, Valuation.ne_zero_iff]; exact ne_zero_of_isUnif₁₄ ht'
  exact pow_right_injective₀ h0 (ne_of_lt ht'.1) a2

end Over

section Tower

variable {k K F' L : Type} [Field k] [Field K] [Field F'] [Field L] [Algebra k K] [Algebra k F']
  [Algebra k L] [Algebra K F'] [Algebra F' L] [Algebra K L] [IsScalarTower K F' L]

theorem place_over_trans₂ {V : HPlace k K} {V' : HPlace k F'} {W : HPlace k L}
    (h1 : PlaceLiesOver₅ W V') (h2 : PlaceLiesOver₅ V' V) : PlaceLiesOver₅ W V := by
  unfold PlaceLiesOver₅ at *
  rw [IsScalarTower.algebraMap_eq K F' L, ← ValuationSubring.comap_comap, h1, h2]

theorem place_ramificationIndex_mul_tower {V : HPlace k K} {V' : HPlace k F'} {W : HPlace k L} {e₁ e₂ : ℕ}
    (h1 : LiesOverWithRamificationIndex W V' e₁) (h2 : LiesOverWithRamificationIndex V' V e₂) (hU' : ∃ t', IsUnif V' t') :
    LiesOverWithRamificationIndex W V (e₁ * e₂) := by
  refine ⟨place_over_trans₂ h1.1 h2.1, fun t t'' ht ht'' => ?_⟩
  obtain ⟨t', ht'⟩ := hU'
  have hv := h2.2 t t' ht ht'
  rw [← map_pow] at hv
  have ht'0 : t' ≠ 0 := ne_zero_of_isUnif₁₄ ht'
  have hw := valuation_algebraMap_eq_of_place_over h1.1 (pow_ne_zero e₂ ht'0) hv
  rw [map_pow, map_pow, h1.2 t' t'' ht' ht'', ← IsScalarTower.algebraMap_apply] at hw
  rw [hw, ← pow_mul, mul_comm]

end Tower

section Push

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E]

theorem push_valuation_eq_iff (τ : E ≃ₐ[F] E) (W : HPlace k E) (a b : E) :
    (HPlace.push (ConstantPreservingAut₄ τ) W).1.valuation a = (HPlace.push (ConstantPreservingAut₄ τ) W).1.valuation b ↔
      W.1.valuation (τ.symm a) = W.1.valuation (τ.symm b) :=
  comap_valuation_eq_iff _ W.1 a b

theorem push_valuation_le_iff (τ : E ≃ₐ[F] E) (W : HPlace k E) (a b : E) :
    (HPlace.push (ConstantPreservingAut₄ τ) W).1.valuation a ≤ (HPlace.push (ConstantPreservingAut₄ τ) W).1.valuation b ↔
      W.1.valuation (τ.symm a) ≤ W.1.valuation (τ.symm b) :=
  UnramifiedSubcover.comap_val_le _ W.1 a b

theorem push_valuation_lt_one_iff (τ : E ≃ₐ[F] E) (W : HPlace k E) (a : E) :
    (HPlace.push (ConstantPreservingAut₄ τ) W).1.valuation a < 1 ↔ W.1.valuation (τ.symm a) < 1 :=
  UnramifiedSubcover.comap_val_lt_one _ W.1 a

theorem isUnif_push_apply₂ (τ : E ≃ₐ[F] E) (W : HPlace k E) {t : E} (ht : IsUnif W t) :
    IsUnif (HPlace.push (ConstantPreservingAut₄ τ) W) (τ t) := by
  refine ⟨?_, fun a ha => ?_⟩
  · rw [push_valuation_lt_one_iff, AlgEquiv.symm_apply_apply]; exact ht.1
  · rw [push_valuation_le_iff, AlgEquiv.symm_apply_apply]
    rw [push_valuation_lt_one_iff] at ha
    exact ht.2 _ ha

theorem push_unif' (τ : E ≃ₐ[F] E) (W : HPlace k E) {t : E}
    (ht : IsUnif (HPlace.push (ConstantPreservingAut₄ τ) W) t) : IsUnif W (τ.symm t) := by
  refine ⟨?_, fun a ha => ?_⟩
  · rw [← push_valuation_lt_one_iff]; exact ht.1
  · have h2 := ht.2 (τ a) (by rw [push_valuation_lt_one_iff, AlgEquiv.symm_apply_apply]; exact ha)
    rw [push_valuation_le_iff, AlgEquiv.symm_apply_apply] at h2
    exact h2

theorem push_place_over (τ : E ≃ₐ[F] E) {W : HPlace k E} {P : HPlace k F}
    (h : PlaceLiesOver₅ W P) : PlaceLiesOver₅ (HPlace.push (ConstantPreservingAut₄ τ) W) P := by
  unfold PlaceLiesOver₅ at *
  rw [← h]
  ext a
  simp only [ValuationSubring.mem_comap]
  change τ.symm (algebraMap F E a) ∈ W.1 ↔ algebraMap F E a ∈ W.1
  rw [AlgEquiv.commutes]

theorem push_ram (τ : E ≃ₐ[F] E) {W : HPlace k E} {P : HPlace k F} {e : ℕ}
    (h : LiesOverWithRamificationIndex W P e) : LiesOverWithRamificationIndex (HPlace.push (ConstantPreservingAut₄ τ) W) P e := by
  refine ⟨push_place_over τ h.1, fun t t' ht ht' => ?_⟩
  have h1 := h.2 t (τ.symm t') ht (push_unif' τ W ht')
  rw [← map_pow] at h1 ⊢
  rw [push_valuation_eq_iff, map_pow, AlgEquiv.commutes]
  rw [h1, map_pow]

end Push

end G
end PadicSections
