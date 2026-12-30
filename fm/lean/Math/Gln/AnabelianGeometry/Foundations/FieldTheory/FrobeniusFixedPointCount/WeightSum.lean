import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusFixedPointCount.Characters
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.Defs

noncomputable section

namespace PadicSections
namespace G
namespace QuadraticFixedPointSum

open Polynomial

variable {F : Type} [Field F] [Fintype F]

lemma mem_fix (m : ℕ) (hm : 1 ≤ m) (x : AlgebraicClosure F) :
    x ∈ FrobeniusPowFixedRoots F m ↔ x ^ (Fintype.card F ^ m) = x := by
  classical
  have hne : (X ^ Fintype.card F ^ m - X : (AlgebraicClosure F)[X]) ≠ 0 :=
    FiniteField.X_pow_card_pow_sub_X_ne_zero _ (by omega) Fintype.one_lt_card
  unfold FrobeniusPowFixedRoots
  rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def]
  simp [sub_eq_zero]

open Classical in
lemma wt_mul_fst (p : ℕ) [NeZero p] {ψ χ : F → AlgebraicClosure ℚ} (hχ : IsFaithfulMulChar χ)
    (hF : 2 < Fintype.card F) (g : Multiplicative (ZMod p) → AlgebraicClosure ℚ) :
    ∑ h : ShiftScaleGroup p F, QuadraticFamilyWeight p ψ χ h * g h.1 = 0 := by
  classical
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero (fun a _ => ?_)
  have e : ∑ ζ : Fˣ, QuadraticFamilyWeight p ψ χ (a, ζ) * g (a, ζ).1 =
      (ψ (-((Multiplicative.toAdd a).val : F) / 2) * g a) * ∑ ζ : Fˣ, χ ((ζ⁻¹ : Fˣ) : F) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun _ _ => ?_)
    simp only [QuadraticFamilyWeight]; ring
  rw [e, QuadraticWeightCharSum.chi_sum_inv hχ hF, mul_zero]

end QuadraticFixedPointSum
end G
end PadicSections
