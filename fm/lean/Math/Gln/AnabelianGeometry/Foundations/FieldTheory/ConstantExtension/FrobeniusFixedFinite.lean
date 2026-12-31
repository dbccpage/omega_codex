import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtension.Defs

noncomputable section

namespace PadicSections
namespace G
namespace ConstantExtensionMembership

open Polynomial

theorem pow_pow_mul_eq_self_monoid {R : Type*} [Monoid R] (p a : ℕ) (z : R) (h : z ^ (p ^ a) = z)
    (j : ℕ) : z ^ (p ^ (a * j)) = z := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem mem_of_mem_adjoin_subfield_of_subset {L : Type*} [Field L] {A B : Subfield L} (hAB : A ≤ B)
    (s : Set L) (Z : IntermediateField B L) (hs : s ⊆ Z) {w : L}
    (hw : w ∈ IntermediateField.adjoin A s) : w ∈ Z := by
  have hle : IntermediateField.adjoin A s ≤
      Z.toSubfield.toIntermediateField (K := A) (fun a => Z.algebraMap_mem ⟨(a : L), hAB a.2⟩) :=
    IntermediateField.adjoin_le_iff.mpr hs
  exact hle hw

theorem mem_of_K3 {K' : Type} [Field K'] (K2 : IntermediateField K' (HE.Cl K'))
    (p n : ℕ) (Z : IntermediateField K2.toSubfield (HE.Cl K'))
    (hS : {x : HE.Cl K' | x ^ (p ^ n) = x} ⊆ Z) {x : HE.Cl K'}
    (hx : x ∈ KummerReductionSourceData.constantExtensionInClosure K2 p n) : x ∈ Z := by
  have hle : KummerReductionSourceData.constantExtensionInClosure K2 p n ≤ Z.toSubfield.toIntermediateField (K := K')
      (fun a => Z.algebraMap_mem ⟨algebraMap K' (HE.Cl K') a, K2.algebraMap_mem a⟩) :=
    sup_le (fun y hy => Z.algebraMap_mem ⟨y, hy⟩) (IntermediateField.adjoin_le_iff.mpr hS)
  exact hle hx

theorem finite_setOf_pow_pow_eq_self {L : Type*} [Field L] (p N : ℕ) (hN : 1 < p ^ N) :
    {z : L | z ^ (p ^ N) = z}.Finite := by
  classical
  have hne : (X ^ (p ^ N) - X : L[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero L hN
  refine Set.Finite.subset (Finset.finite_toSet (X ^ (p ^ N) - X : L[X]).roots.toFinset) ?_
  intro z hz
  have hz' : z ^ (p ^ N) = z := hz
  simp [Polynomial.mem_roots hne, hz']

end ConstantExtensionMembership
end G
end PadicSections
