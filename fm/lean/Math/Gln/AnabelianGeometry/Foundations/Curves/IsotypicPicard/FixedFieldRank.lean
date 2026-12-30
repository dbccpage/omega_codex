import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoverOrdinarity.CharacterPartsStatement
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFields.FixedField

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties Module

theorem exists_char_pow_eq_one_and_ne_one {Ω Q : Type} [Field Ω] [Group Q] [Fintype Q] (χQ : Q →* Ωˣ) {l s : ℕ} (hl : l.Prime)
    (hs : 1 ≤ s) (ho : orderOf χQ = l ^ s) : ∃ x : Q, χQ x ^ l = 1 ∧ χQ x ≠ 1 := by
  obtain ⟨g₀, hg₀⟩ := exists_orderOf_apply_eq_orderOf χQ
  rw [ho] at hg₀
  refine ⟨g₀ ^ (l ^ (s - 1)), ?_, ?_⟩
  · rw [map_pow, ← pow_mul, ← pow_succ, Nat.sub_add_cancel hs, ← hg₀, pow_orderOf_eq_one]
  · intro h
    rw [map_pow] at h
    have h2 := orderOf_dvd_of_pow_eq_one h
    rw [hg₀] at h2
    have h3 := (Nat.pow_dvd_pow_iff_le_right hl.one_lt).mp h2
    omega

section F

variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem finrank_fixedField_eq_card_subgroup (H : Subgroup (E ≃ₐ[k] E)) [Fintype H] :
    finrank (IntermediateField.fixedField H) E = Fintype.card H := by
  change finrank (FixedPoints.subfield H E) E = _
  exact FixedPoints.finrank_eq_card H E

theorem fixedField_le_fixedField_of_le {H H' : Subgroup (E ≃ₐ[k] E)} (h : H ≤ H') :
    IntermediateField.fixedField H' ≤ IntermediateField.fixedField H := by
  intro x hx
  rintro ⟨g, hg⟩
  exact hx ⟨g, h hg⟩

end F

end PadicSections.G.Mv
