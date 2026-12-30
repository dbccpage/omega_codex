import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic

noncomputable section

namespace PadicSections
namespace G
namespace AlgebraicExtensionOfRingHom

open B

theorem ext_hom {L A M : Type} [Field L] [Field A] [Algebra L A] [Algebra.IsAlgebraic L A]
    [Field M] [IsAlgClosed M] (f : L →+* M) :
    ∃ g : A →+* M, ∀ x : L, g (algebraMap L A x) = f x := by
  let _ : Algebra L M := f.toAlgebra
  exact ⟨(IsAlgClosed.lift (M := M) (R := L) (S := A)).toRingHom,
    fun x => (IsAlgClosed.lift (M := M) (R := L) (S := A)).commutes x⟩

theorem val_lt_one_iff {E : Type} [Field E] (W : ValuationSubring E) (x : E) :
    W.valuation x < 1 ↔ x ∈ W ∧ (x = 0 ∨ x⁻¹ ∉ W) := by
  constructor
  · intro h
    refine ⟨(W.valuation_le_one_iff x).1 h.le, ?_⟩
    by_cases hx : x = 0
    · exact Or.inl hx
    · refine Or.inr fun hi => ?_
      have h1 : W.valuation x⁻¹ ≤ 1 := (W.valuation_le_one_iff _).2 hi
      have h2 : W.valuation x * W.valuation x⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hx, map_one]
      have h3 : W.valuation x * W.valuation x⁻¹ ≤ W.valuation x :=
        mul_le_of_le_one_right' h1
      rw [h2] at h3
      exact absurd h3 (not_le.2 h)
  · rintro ⟨hm, h0 | hi⟩
    · subst h0; simp
    · refine lt_of_le_of_ne ((W.valuation_le_one_iff x).2 hm) fun he => hi ?_
      apply (W.valuation_le_one_iff _).1
      rw [map_inv₀, he, inv_one]

end AlgebraicExtensionOfRingHom
end G
end PadicSections
