import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.CyclotomicStatements

namespace PadicSections
namespace G

theorem ksCycConstMem : ConstantsMemTower := by
  intro l ka K _ _ _ _ x hx
  have h1 : x ∈ ConstantFieldCompositum₃ ka K := IntermediateField.subset_adjoin _ _ hx
  exact (proL ka K l).algebraMap_mem ⟨x, h1⟩

theorem ConstantFieldLevels.card_gt (ka : Type) [Field ka] [Finite ka] : 1 < Nat.card ka := by
  have := Fintype.ofFinite ka
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

theorem ConstantFieldLevels.finite_S (ka : Type) [Field ka] [Finite ka] (F : Type*) [Field F] (m : ℕ) (hm : 1 ≤ m) :
    Set.Finite {x : F | x ^ (Nat.card ka ^ m) = x} := by
  classical
  have h1 : 1 < Nat.card ka ^ m := Nat.one_lt_pow (by omega) (ConstantFieldLevels.card_gt ka)
  have hne : (Polynomial.X ^ (Nat.card ka ^ m) - Polynomial.X : Polynomial F) ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero F h1
  refine (Polynomial.X ^ (Nat.card ka ^ m) - Polynomial.X : Polynomial F).roots.toFinset.finite_toSet.subset ?_
  intro x hx
  have hx' : x ^ (Nat.card ka ^ m) = x := hx
  simp [Polynomial.mem_roots hne, hx']

theorem constantLevelSubgroupOpen_holds : ConstantLevelSubgroupOpen := by
  intro l ka K _ _ _ _ m hm
  let S : Set (M ka K l) := {x | x ^ (Nat.card ka ^ m) = x}
  have hS : S.Finite := ConstantFieldLevels.finite_S ka (M ka K l) m hm
  have := hS.to_subtype
  have hint : ∀ x ∈ S, IsIntegral K x := by
    intro x hx
    exact Algebra.IsIntegral.isIntegral x
  have := IntermediateField.finiteDimensional_adjoin hint
  have ho := (IntermediateField.adjoin K S).fixingSubgroup_isOpen
  refine Subgroup.isOpen_mono ?_ ho
  intro g hg x hx
  exact hg ⟨x, IntermediateField.subset_adjoin K S hx⟩

end G
end PadicSections
