import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Regular

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Metabelian.Existence

open Iwasawa Polynomial

variable {p r : ℕ} [Fact p.Prime] {T : Type} [CommGroup T] [TopologicalSpace T] [IsFree p T]
  {u : Iwasawa p T}

theorem map_eq_one_of_pow_eq_one {R : Type*} [CommRing R] (φ : Iwasawa p T →+* R)
    (hr : IsUnit (r : ℤ_[p])) (hu : augmentation p T u = 1) (h : φ u ^ r = 1) : φ u = 1 := by
  have : IsUnit (∑ i ∈ .range r, u ^ i) := .of_map (augmentation p T) _ (by simpa [hu] using hr)
  rw [← sub_eq_zero, ← (this.map φ).mul_right_eq_zero]
  simp [geom_sum_mul, h]

theorem exists_pow_eq (hr : IsUnit (r : ℤ_[p])) (hu : augmentation p T u = 1) :
    ∃ a : Iwasawa p T, augmentation p T a = 1 ∧ a ^ r = u := by
  have := isAdicComplete (J := augmentationIdeal p T) Ideal.IsPrime.ne_top'
  obtain ⟨a, ha, h⟩ := HenselianRing.is_henselian (I := augmentationIdeal p T) (X ^ r - C u)
    (monic_X_pow_sub_C _ (by simpa using hr.ne_zero)) 1 (by simp [mem_augmentationIdeal, hu])
    (.map _ (by simpa [derivative_X_pow] using hr.map (algebraMap ℤ_[p] (Iwasawa p T))))
  exact ⟨a, by simpa [mem_augmentationIdeal, sub_eq_zero] using h, by simpa [sub_eq_zero] using ha⟩

end MainClauses.AnabelianReciprocity.Tower.Metabelian.Existence
