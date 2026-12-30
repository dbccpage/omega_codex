import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityCover.GaloisCoverDefs
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityCover.NormDivisor
import Gln.AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.FromFunctionField
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.FunctionField

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

theorem separableCoverNormOrder_algA {K : Type} [Field K] {k L : Subfield (Cl K)} (h : k ≤ L) (x : k) :
    ((@algebraMap k L _ _ (SubfieldInclusionAlgebra h) x : L) : Cl K) = x := rfl

theorem separableCoverNormOrder_algB {K : Type} [Field K] {p : ℕ} {L : Subfield (Cl K)} (h : constantExtensionSubfield p K ≤ L)
    (x : constantExtensionSubfield p K) : ((@algebraMap (constantExtensionSubfield p K) L _ _ (characterCoverAlgebra h) x : L) : Cl K) = x := rfl

theorem separableCoverNormOrder_tower {K : Type} [Field K] {p : ℕ} {N : Subfield (Cl K)} (h : constantExtensionSubfield p K ≤ N) :
    letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
    letI := SubfieldInclusionAlgebra ((constantExtensionSubfield_k p K).trans h)
    letI := characterCoverAlgebra h
    IsScalarTower (ClosureConstantField (K := K) p) (constantExtensionSubfield p K) N := by
  letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  letI := SubfieldInclusionAlgebra ((constantExtensionSubfield_k p K).trans h)
  letI := characterCoverAlgebra h
  refine IsScalarTower.of_algebraMap_eq (fun x => Subtype.ext ?_)
  rw [separableCoverNormOrder_algA, separableCoverNormOrder_algB, separableCoverNormOrder_algA]

theorem separableCoverNormOrder_over {K : Type} [Field K] {p : ℕ} {N : Subfield (Cl K)} (h : constantExtensionSubfield p K ≤ N)
    (P' : ValuationSubring N) (P : ValuationSubring (constantExtensionSubfield p K)) :
    coverValuationLiesOver P' P ↔ P'.comap (@algebraMap (constantExtensionSubfield p K) N _ _ (characterCoverAlgebra h)) = P := by
  have hm : ∀ a : constantExtensionSubfield p K, @algebraMap (constantExtensionSubfield p K) N _ _ (characterCoverAlgebra h) a = ⟨a.1, h a.2⟩ :=
    fun a => Subtype.ext (separableCoverNormOrder_algB h a)
  constructor
  · intro H
    ext a
    rw [ValuationSubring.mem_comap, hm]
    exact H a.1 a.2 (h a.2)
  · intro H z hzL hzN
    rw [← H, ValuationSubring.mem_comap, hm]

theorem separableCoverNormOrder_holds : SeparableCoverNormOrder := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK et hO hI hE N hN b hb Db Da hDb hDa P
  letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  letI := SubfieldInclusionAlgebra (isCharacterCover_k hN.1)
  letI := characterCoverAlgebra hN.1.1
  have hSet := constantsClosedAndFunctionField_of_functionField functionFieldOverClosureConstants_holds
  obtain ⟨hkb, hFa⟩ := hSet p hp ka K hK (constantExtensionSubfield p K) (constantExtensionSubfield_k p K) (fun a => constantExtensionSubfield_K a)
    ⟨∅, Set.finite_empty, by rw [Set.union_empty]; rfl⟩
  obtain ⟨-, hFN⟩ := hSet p hp ka K hK N (isCharacterCover_k hN.1) (fun a => hN.1.1 (constantExtensionSubfield_K a))
    hN.1.2.2.2
  haveI : IsAlgClosed (ClosureConstantField (K := K) p) := hkb
  haveI := separableCoverNormOrder_tower hN.1.1
  obtain ⟨hFD, hGal, -⟩ := hN.2 hN.1.1
  haveI := hFD
  haveI := hGal
  rw [divisor_norm_apply_eq_sum_above hFa hFN b hb Db Da hDb hDa P]
  exact Finset.sum_congr (Finset.filter_congr (fun Q _ => (separableCoverNormOrder_over hN.1.1 Q.1 P.1).symm))
    (fun _ _ => rfl)

end FunctionFieldLFunctionRoots
end G
end PadicSections
