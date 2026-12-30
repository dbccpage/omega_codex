import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.KummerRamification.OrderViaUniformizer
import Gln.AnabelianGeometry.Foundations.Assembly.FunctionFieldReconstruction.ConstantField
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionOfPlaces.MinimalDivisorIsPoleDivisor

noncomputable section
namespace PadicSections
namespace G
open B

section Gen
variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem aRes5H2_unif (hF : IsFunField k F) (hk : ∀ (V : ValuationSubring F) (c : k), algebraMap k F c ∈ V)
    (V : APl F) : ∃ t : F, V.1.valuation t < 1 ∧
      ∀ a : F, V.1.valuation a < 1 → V.1.valuation a ≤ V.1.valuation t := by
  obtain ⟨t, ht⟩ := (PadicSections.K.exists_isUnif_and_exists_isDivOf₂ hF).1 ⟨V.1, hk V.1, V.2⟩
  exact ⟨t, ht.1, ht.2⟩

theorem aRes5H2_ord (hF : IsFunField k F) (hk : ∀ (V : ValuationSubring F) (c : k), algebraMap k F c ∈ V)
    (V : APl F) {f : F} (hf : f ≠ 0) : ∃ m : ℤ, HasOrderAtValuationSubring V.1 f m := by
  obtain ⟨t, ht⟩ := (PadicSections.K.exists_isUnif_and_exists_isDivOf₂ hF).1 ⟨V.1, hk V.1, V.2⟩
  obtain ⟨D, hD⟩ := (PadicSections.K.exists_isUnif_and_exists_isDivOf₂ hF).2 f hf
  exact ⟨D ⟨V.1, hk V.1, V.2⟩, t, ht.1, ht.2, hD _ t ht⟩

end Gen

section Lev
variable (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (l : ℕ)

theorem aRes5H2_lev (hK : IsFunField ka K) (H : Subgroup (Gal ka K l)) (hH : IsOpenSub H) :
    letI := FixedFieldConstantsAlgebra H
    IsAlgClosed (AkM ka K l) ∧ IsFunField (AkM ka K l) (FixedFieldInfDelta H) ∧
      ∀ (V : ValuationSubring (FixedFieldInfDelta H)) (c : AkM ka K l), algebraMap (AkM ka K l) (FixedFieldInfDelta H) c ∈ V := by
  letI := FixedFieldConstantsAlgebra H
  have hc := isConst_constants_of_constantSubfieldEqConstants tAkLeaf H
  obtain ⟨h1, -, -, h4⟩ := tKLeaf ka K l H (AkM ka K l) hc
  exact ⟨h1, tFunLeaf ka K l hK H hH (AkM ka K l) hc, h4⟩

variable {ka K l}

theorem aRes5H2_const_mem (U : ValuationSubring (M ka K l)) (c : AkM ka K l) :
    ((c : M ka K l)) ∈ U := by
  letI := FixedFieldConstantsAlgebra (⊤ : Subgroup (Gal ka K l))
  have hc := isConst_constants_of_constantSubfieldEqConstants tAkLeaf (⊤ : Subgroup (Gal ka K l))
  obtain ⟨-, -, -, h4⟩ := tKLeaf ka K l ⊤ (AkM ka K l) hc
  exact h4 (restrictValuationSubring (FixedFieldInfDelta (⊤ : Subgroup (Gal ka K l))) U) c

theorem aRes5H2_const_val (U : ValuationSubring (M ka K l)) (c : AkM ka K l) (hc : c ≠ 0) :
    U.valuation (c : M ka K l) = 1 := by
  have h1 := (U.valuation_le_one_iff _).2 (aRes5H2_const_mem U c)
  have h2 := (U.valuation_le_one_iff _).2 (aRes5H2_const_mem U c⁻¹)
  have hc' : (c : M ka K l) ≠ 0 := by simpa using hc
  rw [show ((c⁻¹ : AkM ka K l) : M ka K l) = (c : M ka K l)⁻¹ by simp, map_inv₀] at h2
  have h0 : 0 < U.valuation (c : M ka K l) := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hc'
  exact le_antisymm h1 ((inv_le_one₀ h0).1 h2)

theorem aRes5H2_card_ne (hl : l.Prime) (hlk : (l : ka) ≠ 0) :
    haveI := Fact.mk hl
    ((Nat.card ka : ℕ) : ZMod l) ≠ 0 := by
  haveI := Fact.mk hl
  haveI := Fintype.ofFinite ka
  obtain ⟨n, hp, hn⟩ := FiniteField.card ka (ringChar ka)
  intro h
  rw [ZMod.natCast_eq_zero_iff, Nat.card_eq_fintype_card, hn] at h
  have hlp : l = ringChar ka := (Nat.prime_dvd_prime_iff_eq hl hp).1 (hl.dvd_of_dvd_pow h)
  apply hlk
  rw [hlp]
  exact ringChar.Nat.cast_ringChar

theorem aRes5H2_root_const (hl : l.Prime) (hlk : (l : ka) ≠ 0) (z : M ka K l) (hz : z ^ l = 1) :
    z ∈ AkM ka K l := by
  haveI := Fact.mk hl
  rw [tAkLeaf ka K l z]
  refine ⟨l - 1, by have := hl.two_le; omega, ?_⟩
  have hF : ((Nat.card ka ^ (l - 1) : ℕ) : ZMod l) = 1 := by
    rw [Nat.cast_pow]; exact ZMod.pow_card_sub_one_eq_one (aRes5H2_card_ne hl hlk)
  have hmod : Nat.card ka ^ (l - 1) % l = 1 := by
    rw [← ZMod.val_natCast, hF, ZMod.val_one]
  have hzz : z ^ (Nat.card ka ^ (l - 1)) = z := by
    rw [← Nat.div_add_mod (Nat.card ka ^ (l - 1)) l, pow_add, pow_mul, hz, one_pow, one_mul, hmod,
      pow_one]
  have := congrArg (fun w : M ka K l => (w : AlgebraicClosure K)) hzz
  simpa using this

end Lev

end G
end PadicSections
end
