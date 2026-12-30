import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.Statement02
import Gln.AnabelianGeometry.Foundations.Parts.Part07
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroUniqueness.KummerRoots

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

theorem towerStabilizerOpen_holds : KummerTowerStabilizerOpen := by
  intro K _ l n a y
  let E : IntermediateField (RatFunc (HE.Cl K)) (HR.MarkedLineTower l a) := IntermediateField.adjoin _ {y}
  have : FiniteDimensional (RatFunc (HE.Cl K)) E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  let H : Subgroup (HR.MarkedLineGaloisGroup l a) :=
    { carrier := {σ | σ y = y}
      one_mem' := rfl
      mul_mem' := fun {σ τ} hσ hτ => by
        simp only [Set.mem_ofPred_eq] at hσ hτ ⊢
        rw [AlgEquiv.mul_apply, hτ, hσ]
      inv_mem' := fun {σ} hσ => by
        simp only [Set.mem_ofPred_eq] at hσ ⊢
        rw [AlgEquiv.aut_inv]
        nth_rewrite 1 [← hσ]
        exact σ.symm_apply_apply y }
  have hle : E.fixingSubgroup ≤ H := fun σ hσ =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ y (IntermediateField.mem_adjoin_simple_self _ y)
  exact Subgroup.isOpen_mono hle E.fixingSubgroup_isOpen

theorem towerConstant_eq_algebraMap_closure {K : Type} [Field K] (l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K))
    (c : HE.Cl K) : HR.cM l a c = algebraMap (HE.Cl K) (HR.MarkedLineTower l a) c := by
  rw [HR.cM, ← IsScalarTower.algebraMap_apply]

theorem towerRootsOfUnityConstant_holds : KummerTowerRootsOfUnityConstant := by
  intro K _ l n a hl _ c z hz
  have hM : 0 < l ^ c := pow_pos hl.pos c
  have hi : IsIntegral (HE.Cl K) z := by
    refine ⟨Polynomial.X ^ (l ^ c) - 1, Polynomial.monic_X_pow_sub_C 1 hM.ne', ?_⟩
    simp [hz]
  have hirr := minpoly.irreducible hi
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible (HE.Cl K) hirr
  have hnd : (minpoly (HE.Cl K) z).natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some hdeg
  obtain ⟨ζ, hζ⟩ := (minpoly.natDegree_eq_one_iff).1 hnd
  refine ⟨ζ, ?_, by rw [towerConstant_eq_algebraMap_closure]; exact hζ.symm⟩
  apply (algebraMap (HE.Cl K) (HR.MarkedLineTower l a)).injective
  rw [map_pow, hζ, hz, map_one]

theorem exists_kummer_root_in_tower : KummerPartsDef22 := by
  intro K _ l n a hl hl0 hn ha i ai hai c
  exact PadicSections.G.TowerKummerRoots.kummerRootsInTower_holds (HE.Cl K) l n hl hl0 a ha hn i ai hai c

end GenusZeroPrimeToP
end G
end PadicSections
