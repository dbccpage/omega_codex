import Gln.ArtinConjecture.GaloisFields.LocalFields.UnramifiedExtension.TeichmullerLifts
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial LocalCorrespondence LocalCorrespondence.LF
noncomputable section
namespace ArtinGaloisProofs.unrOne

variable {x y1 y2 : LocalCorrespondence.LF}

theorem le_iff_mul {y : LocalCorrespondence.LF} (a : y.K) : ‖a‖ ≤ 1 ↔ ∀ t : y.K, ‖t‖ < 1 → ‖a * t‖ < 1 := by
  constructor
  · intro h t ht
    rw [norm_mul]
    calc ‖a‖ * ‖t‖ ≤ 1 * ‖t‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact ht
  · intro h
    by_contra h1
    have h0 : a ≠ 0 := fun h2 => by rw [h2, norm_zero] at h1; exact h1 zero_le_one
    have := h a⁻¹ (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ (not_le.1 h1))
    rw [mul_inv_cancel₀ h0, norm_one] at this
    exact lt_irrefl _ this

theorem q_of_equiv (e : y1.K ≃+* y2.K) (hlt : ∀ a, ‖e a‖ < 1 ↔ ‖a‖ < 1) : y1.q = y2.q := by
  have hle : ∀ a, ‖e a‖ ≤ 1 ↔ ‖a‖ ≤ 1 := fun a => by
    rw [le_iff_mul, le_iff_mul]
    constructor
    · intro h t ht
      have := h (e t) ((hlt t).2 ht)
      rw [← map_mul, hlt] at this
      exact this
    · intro h t ht
      have h1 : ‖e (e.symm t)‖ < 1 := by rw [RingEquiv.apply_symm_apply]; exact ht
      have := (hlt _).2 (h (e.symm t) ((hlt _).1 h1))
      rw [map_mul, RingEquiv.apply_symm_apply] at this
      exact this
  have m1 : ∀ a : y1.K, a ∈ OO y1 ↔ e a ∈ OO y2 := fun a => by
    rw [mem_valuationRing_iff_norm_le_one₃, mem_valuationRing_iff_norm_le_one₃, hle]
  let φ : OO y1 ≃+* OO y2 :=
    { toFun := fun a => ⟨e a.1, (m1 _).1 a.2⟩
      invFun := fun b => ⟨e.symm b.1, (m1 _).2 (by simp)⟩
      left_inv := fun a => Subtype.ext (by simp)
      right_inv := fun b => Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  have := Nat.card_congr (IsLocalRing.ResidueField.mapEquiv φ).toEquiv
  rwa [card_residueField_eq₂, card_residueField_eq₂] at this

theorem q_eq (j1 : LocalCorrespondence.Ext x y1) (j2 : LocalCorrespondence.Ext x y2)
    (h12 : ∀ a : y1.K, ∃ b : y2.K, j2.b (j1.b.symm (algebraMap _ _ a)) = algebraMap _ _ b)
    (h21 : ∀ b : y2.K, ∃ a : y1.K, j1.b (j2.b.symm (algebraMap _ _ b)) = algebraMap _ _ a) : y1.q = y2.q := by
  choose φ hφ using h12
  choose ψ hψ using h21
  have i2 := (algebraMap y2.K y2.Kb).injective
  have i1 := (algebraMap y1.K y1.Kb).injective
  let e : y1.K ≃+* y2.K :=
    { toFun := φ
      invFun := ψ
      left_inv := fun a => i1 (by rw [← hψ, ← hφ, RingEquiv.symm_apply_apply, RingEquiv.apply_symm_apply])
      right_inv := fun b => i2 (by rw [← hφ, ← hψ, RingEquiv.symm_apply_apply, RingEquiv.apply_symm_apply])
      map_mul' := fun a b => i2 (by rw [← hφ, map_mul, map_mul, map_mul, hφ, hφ, map_mul])
      map_add' := fun a b => i2 (by rw [← hφ, map_add, map_add, map_add, hφ, hφ, map_add]) }
  refine q_of_equiv e fun a => ?_
  have s1 := LocalCorrespondence.model_extension_aux_holds x y1 j1 (j1.b.symm (algebraMap _ _ a))
  have s2 := LocalCorrespondence.model_extension_aux_holds x y2 j2 (j1.b.symm (algebraMap _ _ a))
  rw [RingEquiv.apply_symm_apply, spectralNorm_extends] at s1
  rw [hφ, spectralNorm_extends] at s2
  exact s2.trans s1.symm

end ArtinGaloisProofs.unrOne
