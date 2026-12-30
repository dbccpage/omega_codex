import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.MaximalProLExtension

noncomputable section

namespace PadicSections
namespace G

open B ConstantElementsSubfield ConstantsAlgebraicClosure

section
variable (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K]

theorem coe_closureConstantSubfield_eq_algebraicClosure :
    (closureConstantSubfield ka K : Set (AlgebraicClosure K)) = (algebraicClosure ka (AlgebraicClosure K) : Set _) := by
  have := charP_algebraicClosure_ringChar (ka := ka) (K := K)
  apply le_antisymm
  · intro x hx
    rw [← const_eq_algCl]
    exact (Subfield.closure_le.2 (fun y hy => hy) : closureConstantSubfield ka K ≤ cSub ka _) hx
  · intro x hx
    rw [← const_eq_algCl] at hx
    exact Subfield.subset_closure hx

def AlgebraicClosureEquivConstants : (algebraicClosure ka (AlgebraicClosure K)) ≃+* closureConstantSubfield ka K :=
  RingEquiv.subfieldCongr (s := (algebraicClosure ka (AlgebraicClosure K)).toSubfield)
    (SetLike.coe_injective (coe_closureConstantSubfield_eq_algebraicClosure ka K).symm)

theorem isAlgClosed_closureConstantSubfield : IsAlgClosed (closureConstantSubfield ka K) :=
  haveI : IsAlgClosed (algebraicClosure ka (AlgebraicClosure K)) := IsAlgClosure.isAlgClosed ka
  IsAlgClosed.of_ringEquiv _ _ (AlgebraicClosureEquivConstants ka K)

theorem closureConstantSubfield_isAlgebraicOverFiniteField : PadicSections.V.IsAlgebraicOverFiniteField (closureConstantSubfield ka K) := by
  intro x
  obtain ⟨n, hn, hx⟩ := exists_constant_pow_card_pow_eq_self ka K x
  have hN : 2 ≤ Nat.card ka ^ n := by
    have h1 := one_lt_card ka
    calc 2 ≤ Nat.card ka := h1
      _ ≤ Nat.card ka ^ n := Nat.le_self_pow (by omega) _
  have hx' : x ^ (Nat.card ka ^ n) = x := Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact hx)
  refine ⟨Polynomial.X ^ (Nat.card ka ^ n) - Polynomial.X, Polynomial.monic_X_pow_sub ?_, ?_⟩
  · rw [Polynomial.degree_X]; exact_mod_cast (by omega : 1 < Nat.card ka ^ n)
  · rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, hx', sub_self]


theorem isAlgebraic_base_of_isAlgebraic_constants {y : AlgebraicClosure K} (hy : IsAlgebraic (closureConstantSubfield ka K) y) :
    IsAlgebraic ka y := by
  have h2 : IsAlgebraic (algebraicClosure ka (AlgebraicClosure K)) y := by
    have := hy.ringHom_of_comp_eq (S := algebraicClosure ka (AlgebraicClosure K))
      (B := AlgebraicClosure K) (AlgebraicClosureEquivConstants ka K).symm (RingHom.id _)
      (AlgebraicClosureEquivConstants ka K).symm.injective (by ext c; rfl)
    exact this
  exact h2.restrictScalars ka

end

end G
end PadicSections

end
