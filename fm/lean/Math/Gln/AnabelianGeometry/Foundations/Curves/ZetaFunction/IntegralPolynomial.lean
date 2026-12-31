import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupPTorsion
import Gln.AnabelianGeometry.Foundations.Curves.WeilBound.Defs

namespace PadicSections
namespace G
open Polynomial AbsoluteGrothendieck.ClassGroupPTorsion

theorem reflect_linearFactorProduct {K : Type} [Field K] (s : Multiset K) :
    (linearFactorProduct s).reflect s.card = (s.map fun b => X - C b).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [linearFactorProduct]
  | cons b s ih =>
    have hd : (1 - C b * X : K[X]).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact (natDegree_C_mul_le _ _).trans (by simp)
    rw [linearFactorProduct_cons, Multiset.card_cons, add_comm, reflect_mul _ _ hd (natDegree_linearFactorProduct_le s), ih,
      Multiset.map_cons, Multiset.prod_cons]
    congr 1
    rw [reflect_sub, ← C_1, reflect_C, ← pow_one (X : K[X]), reflect_C_mul_X_pow]
    simp

theorem exists_monic_int_poly_with_roots (s : Multiset ℂ) (f : Polynomial ℤ) (hf : f.map (Int.castRingHom ℂ) = linearFactorProduct s) :
    ∃ P : Polynomial ℤ, P.Monic ∧ P.natDegree = s.card ∧ WeilBoundSetting.complexRoots P = s := by
  have hinj : Function.Injective (Int.castRingHom ℂ) := (Int.castRingHom ℂ).injective_int
  set P := f.reflect s.card with hP
  have hPm : P.map (Int.castRingHom ℂ) = (s.map fun b => X - C b).prod := by
    rw [hP, ← reflect_map, hf, reflect_linearFactorProduct]
  have hRm : (s.map fun b => X - C b).prod.Monic :=
    monic_multiset_prod_of_monic _ _ fun b _ => monic_X_sub_C b
  have hRd : (s.map fun b => X - C b).prod.natDegree = s.card := by
    rw [natDegree_multiset_prod_of_monic _ (fun p hp => by
      obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 hp; exact monic_X_sub_C b)]
    simp
  refine ⟨P, ?_, ?_, ?_⟩
  · have h1 := leadingCoeff_map_of_injective hinj P
    rw [hPm, hRm.leadingCoeff] at h1
    exact hinj (by rw [← h1, map_one])
  · rw [← natDegree_map_eq_of_injective hinj P, hPm, hRd]
  · rw [WeilBoundSetting.complexRoots, hPm, roots_multiset_prod_X_sub_C]

theorem finsum_mem_one_eq_ncard₂ {α : Type} (s : Set α) (hs : s.Finite) : ∑ᶠ x ∈ s, (1 : ℂ) = (s.ncard : ℂ) := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, Finset.sum_const, Set.ncard_eq_toFinset_card _ hs]
  simp

end G
end PadicSections
