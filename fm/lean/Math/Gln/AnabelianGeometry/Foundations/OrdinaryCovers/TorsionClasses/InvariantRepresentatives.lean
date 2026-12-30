import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Statement

namespace PadicSections
namespace Z

open AbsoluteGrothendieck.ClassGroupPTorsion

private theorem perm_pow_apply_eq_of_dvd {X : Type} (τ : Equiv.Perm X) (x : X) (p k : ℕ)
    (h : (τ ^ p) x = x) (hd : p ∣ k) : (τ ^ k) x = x := by
  obtain ⟨c, rfl⟩ := hd
  rw [pow_mul]
  exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self h c

private theorem invariant_of_fixes_support {X : Type} (σ : Equiv.Perm X) (E : X →₀ ℤ)
    (h : ∀ t ∈ E.support, σ t = t) : Inv σ E := by
  intro y
  by_cases hy : y ∈ E.support
  · rw [h y hy]
  · by_cases hs : σ y ∈ E.support
    · have hyy : σ y = y := σ.injective (h _ hs)
      rw [hyy]
    · rw [Finsupp.notMem_support_iff.mp hs, Finsupp.notMem_support_iff.mp hy]

theorem classesInvariantUnderSomePower_holds : PadicSections.K.TorsionClassesInvariantUnderSomePower := by
  intro X τ P0 Pr Q g ax S hS M hM
  classical
  choose R hR using QuotientAddGroup.mk'_surjective (Pr.addSubgroupOf (PadicSections.K.AbstractDivisorDegree X).ker)
  choose per hper1 hper2 using ax.per
  let T : Finset X :=
    hS.toFinset.biUnion fun x => ((R x : (PadicSections.K.AbstractDivisorDegree X).ker) : X →₀ ℤ).support
  refine ⟨M * ∏ t ∈ T, per t, ?_, dvd_mul_right _ _, ?_⟩
  · have hp : 0 < ∏ t ∈ T, per t := Finset.prod_pos fun t _ => hper1 t
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  · intro x hx
    refine ⟨R x, ?_, hR x⟩
    apply invariant_of_fixes_support
    intro t ht
    have htT : t ∈ T := Finset.mem_biUnion.mpr ⟨x, hS.mem_toFinset.mpr hx, ht⟩
    exact perm_pow_apply_eq_of_dvd τ t (per t) _ (hper2 t)
      (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ htT) _)

end Z
end PadicSections
