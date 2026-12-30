import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTower.Basic
import Gln.AnabelianGeometry.Foundations.Curves.ConstantField.ConstantsComparison
import Gln.AnabelianGeometry.Foundations.Curves.ConstantField.FrobeniusFixedSubfield

noncomputable section
namespace PadicSections
namespace G
namespace ConstantsAlgebraicClosure

open ConstantElementsSubfield

section Gen
variable (ka Om : Type) [Field ka] [Finite ka] [Field Om] [CharP Om (ringChar ka)]

theorem mem_closure_iff {E : Type} [Field E] (φ : E →+* Om) (x : E) :
    x ∈ Subfield.closure {y | φ y ∈ constSet ka Om} ↔ φ x ∈ constSet ka Om :=
  ⟨fun h => (Subfield.closure_le (t := (cSub ka Om).comap φ)).mpr (fun _ hy => hy) h,
    fun h => Subfield.subset_closure h⟩

theorem one_lt_card : 1 < Nat.card ka := Finite.one_lt_card

theorem mem_valSub {F : Type} [Field F] (W : ValuationSubring F) {c : F} {N : ℕ} (hN : 2 ≤ N)
    (hc : c ^ N = c) : c ∈ W := by
  by_cases h0 : c = 0
  · rw [h0]; exact W.zero_mem
  rcases W.mem_or_inv_mem c with h | h
  · exact h
  · have h1 : c ^ (N - 1) = 1 := by
      have : c ^ (N - 1) * c = 1 * c := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega), one_mul, hc]
      exact mul_right_cancel₀ h0 this
    have : c = (c⁻¹) ^ (N - 2) := by
      rw [inv_pow]
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← pow_succ', show N - 2 + 1 = N - 1 by omega, h1]
    rw [this]; exact W.pow_mem h _

end Gen

section Alg
variable {ka Om : Type} [Field ka] [Finite ka] [Field Om] [Algebra ka Om]

theorem mem_const_of_int {x : Om} (hx : IsIntegral ka x) : x ∈ constSet ka Om := by
  have : FiniteDimensional ka (IntermediateField.adjoin ka {x}) :=
    IntermediateField.adjoin.finiteDimensional hx
  have : Finite (IntermediateField.adjoin ka {x}) := Module.finite_of_finite ka
  letI := Fintype.ofFinite ka
  letI := Fintype.ofFinite (IntermediateField.adjoin ka {x})
  refine ⟨Module.finrank ka (IntermediateField.adjoin ka {x}), Module.finrank_pos, ?_⟩
  have h := FiniteField.pow_card
    (⟨x, IntermediateField.mem_adjoin_simple_self ka x⟩ : IntermediateField.adjoin ka {x})
  rw [Module.card_eq_pow_finrank (K := ka), ← Nat.card_eq_fintype_card] at h
  exact congrArg Subtype.val h

theorem int_of_mem_const {x : Om} (hx : x ∈ constSet ka Om) : IsIntegral ka x := by
  obtain ⟨n, hn, h⟩ := hx
  refine IsAlgebraic.isIntegral ⟨Polynomial.X ^ (Nat.card ka ^ n) - Polynomial.X,
    FiniteField.X_pow_card_pow_sub_X_ne_zero ka (by omega) Finite.one_lt_card, ?_⟩
  simp [h]

theorem const_eq_algCl : (constSet ka Om) = (algebraicClosure ka Om : Set Om) := by
  ext x
  exact ⟨fun h => int_of_mem_const h, fun h => mem_const_of_int h⟩

end Alg

end ConstantsAlgebraicClosure
end G
end PadicSections
