import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.DerivationConstants.BoundedDerivationVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Main

noncomputable section
namespace AbsoluteGrothendieck.W80.Ker
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

theorem norm_eq_of_norm_sub_le_mul_lt_one {R : Type} [NormedField R] [IsUltrametricDist R] {u v : R} {ε : ℝ} (hε : ε < 1)
    (h : ‖u - v‖ ≤ ε * ‖v‖) : ‖u‖ = ‖v‖ := by
  by_cases h0 : v = 0
  · subst h0
    simpa using h
  have hp := norm_pos_iff.2 h0
  have h1 : ‖u - v‖ < ‖v‖ := by nlinarith
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne
  rwa [sub_add_cancel, max_eq_right h1.le] at this

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem derivation_eq_zero_of_automorphism_relation (S : gaussFieldSetting p CC) {D : Fin S.g → CC → CC} (hD : isLogDerivations S D) (ph : S.FF ≃+* S.FF)
    (hn : ∀ f : S.FF, ‖(ph f : CC)‖ = ‖(f : CC)‖) (hC : ∀ f : S.FF, (f : CC) ∈ S.C' → ph f = f)
    (j0 : Fin S.g) (t : CC)
    (hθ : ∀ (j : Fin S.g) (f : S.FF), (f : CC) = S.y j → (ph f : CC) = if j = j0 then t else S.y j)
    (l : Fin S.g) (hl : l ≠ j0) (y0 : CC) (ht : D l t / S.y l = y0 * (D j0 t / S.y j0)) (f : S.FF)
    (hf : D l (ph f) / S.y l = y0 * (D j0 (ph f) / S.y j0)) : D l f = 0 := by
  have hyl : S.y l ∈ S.FF := coe_FF0_subset_FF S (gaussVariable_mem_FF0 S l)
  let d : S.FF → S.FF := fun a => ⟨D l a / S.y l, div_mem ((hD l).1 a a.2) hyl⟩
  have dadd : ∀ a b, d (a + b) = d a + d b := fun a b => Subtype.ext (by
    show D l (a + b) / S.y l = D l a / S.y l + D l b / S.y l
    rw [(hD l).2.1 _ a.2 _ b.2]; ring)
  have dmul : ∀ a b, d (a * b) = a * d b + b * d a := fun a b => Subtype.ext (by
    show D l (a * b) / S.y l = a * (D l b / S.y l) + b * (D l a / S.y l)
    rw [(hD l).2.2.1 _ a.2 _ b.2]; ring)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ j, ∀ a ∈ S.FF, ‖D j a / S.y j‖ ≤ M * ‖a‖ := ⟨_, fun j a ha => by
    rw [norm_div, norm_gaussVariable, div_one]; exact GaussFieldAbelConverse.HiggsFieldBound.et_D_bound GaussFieldAbelConverse.integralGeneratorDifferentBound_holds S hD j ha⟩
  have key := bounded_derivation_eq_zero_of_const_and_vars S (S.FF.subtype.comp ph.toRingHom)
    (fun a => (ph (d a) : CC) - (D l (ph a) / S.y l - y0 * (D j0 (ph a) / S.y j0)))
    (fun a b => by
      simp only [dadd, map_add, Subfield.coe_add]
      rw [(hD l).2.1 _ (ph a).2 _ (ph b).2, (hD j0).2.1 _ (ph a).2 _ (ph b).2]; ring)
    (fun a b => by
      simp only [dmul, map_add, map_mul, Subfield.coe_add, Subfield.coe_mul]
      rw [(hD l).2.2.1 _ (ph a).2 _ (ph b).2, (hD j0).2.2.1 _ (ph a).2 _ (ph b).2]
      change _ = (ph a : CC) * _ + (ph b : CC) * _
      ring)
    (M + (M + ‖y0‖ * M))
    (fun a => by
      have h1 := hM l a a.2
      have h2 := hM l _ (ph a).2
      have h3 := hM j0 _ (ph a).2
      rw [hn] at h2 h3
      refine (norm_sub_le _ _).trans ?_
      rw [hn, add_mul, add_mul]
      refine add_le_add h1 ((norm_sub_le _ _).trans (add_le_add h2 ?_))
      rw [norm_mul, mul_assoc]
      gcongr)
    (fun a ha => by
      have h1 : d a = 0 := Subtype.ext (by
        show D l a / S.y l = 0
        rw [(hD l).2.2.2.1 _ ha, zero_div])
      simp only [h1, hC a ha, (hD l).2.2.2.1 _ ha, (hD j0).2.2.2.1 _ ha]
      simp)
    (fun a j ha => by
      have h1 : d a = if l = j then 1 else 0 := Subtype.ext (by
        show D l a / S.y l = _
        rw [ha, (hD l).2.2.2.2.1]
        split_ifs with h
        · subst h; simp [gaussField_variable_ne_zero S l]
        · simp)
      simp only [h1, hθ j a ha]
      by_cases hj : j = j0
      · subst hj
        simp [hl, ht]
      · simp only [if_neg hj, (hD l).2.2.2.2.1, (hD j0).2.2.2.2.1, if_neg (Ne.symm hj)]
        split_ifs with h
        · subst h; simp [gaussField_variable_ne_zero S l]
        · simp) f
  simp only [hf, sub_self, sub_zero] at key
  have h1 := hn (d f)
  rw [key, norm_zero] at h1
  exact (div_eq_zero_iff.1 (norm_eq_zero.1 h1.symm)).resolve_right (gaussField_variable_ne_zero S l)

end AbsoluteGrothendieck.W80.Ker
end
