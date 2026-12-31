import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TameAffineLine.GaloisStatements

noncomputable section
namespace PadicSections
namespace G

open Polynomial

variable (F : Type) [Field F]

abbrev ConstantsAlgClosure : IntermediateField F (HE.Cl (RatFunc F)) := algebraicClosure F (HE.Cl (RatFunc F))

instance isAlgClosed_constantsAlgClosure : IsAlgClosed (ConstantsAlgClosure F) := IsAlgClosure.isAlgClosed F

variable {F}

theorem constantsAlgClosure_exists_pow_char_pow_eq_self [Finite F] (p : ℕ) [CharP F p] (x : ConstantsAlgClosure F) :
    ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x := by
  have hx : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional F (IntermediateField.adjoin F {x}) :=
    IntermediateField.adjoin.finiteDimensional hx
  have : Finite (IntermediateField.adjoin F {x}) := Module.finite_of_finite F
  have := Fintype.ofFinite (IntermediateField.adjoin F {x})
  have : CharP (IntermediateField.adjoin F {x}) p :=
    charP_of_injective_algebraMap (algebraMap F _).injective p
  obtain ⟨n, -, hn⟩ := FiniteField.card (IntermediateField.adjoin F {x}) p
  refine ⟨n, n.pos, ?_⟩
  have h := FiniteField.pow_card (⟨x, IntermediateField.mem_adjoin_simple_self F x⟩ :
    IntermediateField.adjoin F {x})
  rw [hn] at h
  exact congrArg Subtype.val h

theorem coe_constantsAlgClosure_mem_kSet [Finite F] (p : ℕ) [CharP F p] (x : ConstantsAlgClosure F) :
    (x : HE.Cl (RatFunc F)) ∈ HE.kSet (K := RatFunc F) p := by
  obtain ⟨n, hn, h⟩ := constantsAlgClosure_exists_pow_char_pow_eq_self p x
  exact ⟨n, hn, by rw [← IntermediateField.coe_pow, h]⟩

theorem constantsAlgClosure_isAlgebraicOverFiniteField [Finite F] (p : ℕ) [hp : Fact p.Prime] [CharP F p] :
    PadicSections.V.IsAlgebraicOverFiniteField (ConstantsAlgClosure F) := by
  intro x
  obtain ⟨n, hn, h⟩ := constantsAlgClosure_exists_pow_char_pow_eq_self p x
  have hlt : (X : ℤ[X]).degree < ((p ^ n : ℕ) : WithBot ℕ) := by
    rw [degree_X]
    exact_mod_cast Nat.one_lt_pow (by omega) hp.out.one_lt
  refine ⟨X ^ (p ^ n) - X, monic_X_pow_sub hlt, ?_⟩
  simp [h]

theorem transcendental_zz_over_constantsAlgClosure : Transcendental (ConstantsAlgClosure F) (HE.ratFuncVariableInClosure (F := F)) := by
  intro h
  have h1 : IsAlgebraic F (HE.ratFuncVariableInClosure (F := F)) := h.restrictScalars F
  have h2 : IsAlgebraic F (RatFunc.X : RatFunc F) := by
    unfold HE.ratFuncVariableInClosure at h1
    exact (isAlgebraic_algebraMap_iff (algebraMap (RatFunc F) (HE.Cl (RatFunc F))).injective).1 h1
  exact RatFunc.transcendental_X h2

end G
end PadicSections
