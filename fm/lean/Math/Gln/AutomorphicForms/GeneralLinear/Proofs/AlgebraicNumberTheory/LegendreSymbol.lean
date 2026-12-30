import Gln.AutomorphicForms.GeneralLinear.Proofs.AlgebraicNumberTheory.ResidueFieldSymbol

open NumberField IsDedekindDomain Finset RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.NumberFieldLegendreSymbol
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.NumberFieldPlaces GeneralLinearForms.Proofs₂.ResidueFieldLegendreSymbol

theorem main : St_leg := by
  intro k _ _ v
  have : v.asIdeal.IsMaximal := v.isMaximal
  letI : Field (𝓞 k ⧸ v.asIdeal) := Ideal.Quotient.field _
  have hne : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have : Finite (𝓞 k ⧸ v.asIdeal) := (Ideal.absNorm_ne_zero_iff _).1 hne
  let _ : Fintype (𝓞 k ⧸ v.asIdeal) := Fintype.ofFinite _
  have hcard : Fintype.card (𝓞 k ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have key : ∀ α : 𝓞 k, leg α v
      = ((quadraticChar (𝓞 k ⧸ v.asIdeal) (Ideal.Quotient.mk v.asIdeal α) : ℤ) : ℂ) := by
    intro α
    rw [leg_eq]
    unfold residueLegendreSymbol
    rw [quadraticChar_apply, quadraticCharFun]
    have e : (∃ x, x ^ 2 = Ideal.Quotient.mk v.asIdeal α) ↔ IsSquare (Ideal.Quotient.mk v.asIdeal α) :=
      ⟨fun ⟨x, h⟩ => ⟨x, by rw [← h, sq]⟩, fun ⟨x, h⟩ => ⟨x, by rw [h, sq]⟩⟩
    simp only [e]
    split_ifs <;> simp
  refine ⟨fun α β => ?_, fun α β h => ?_, fun h2 => ?_⟩
  · rw [key, key, key, map_mul, map_mul, Int.cast_mul]
  · rw [key, key, Ideal.Quotient.eq.2 h]
  · have hF : ringChar (𝓞 k ⧸ v.asIdeal) ≠ 2 := by
      intro h
      apply h2
      have h' : ((2 : ℕ) : 𝓞 k ⧸ v.asIdeal) = 0 := by rw [← h]; exact ringChar.Nat.cast_ringChar
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← Nat.cast_ofNat, map_natCast]
      exact h'
    refine ⟨?_, ?_, fun α hα => ?_⟩
    · obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one hF
      obtain ⟨α, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact ⟨α, by rw [key, ha]; simp⟩
    · rw [finsum_eq_sum_of_fintype]
      simp_rw [key, Ideal.Quotient.mk_out]
      rw [← Int.cast_sum, quadraticChar_sum_zero hF, Int.cast_zero]
    · have ha : Ideal.Quotient.mk v.asIdeal α ≠ 0 := fun h => hα (Ideal.Quotient.eq_zero_iff_mem.1 h)
      refine ⟨quadraticChar _ (Ideal.Quotient.mk _ α), quadraticChar_dichotomy ha, key α, ?_⟩
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_intCast,
        quadraticChar_eq_pow_of_char_ne_two' hF, hcard, sub_self]

end GeneralLinearForms.Proofs₂.NumberFieldLegendreSymbol
