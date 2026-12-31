import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityCover.FiniteGaloisStatement
import Gln.AnabelianGeometry.Foundations.Curves.InertiaFixedRoots.PlaceBelow

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

theorem stableSeparableCoverFiniteGalois_holds : StableSeparableCoverFiniteGalois := by
  intro p hp ka K _ _ _ _ _ hK N hN T hT hsep hNeq hst
  letI := characterCoverAlgebra hN
  haveI hAlg : Algebra.IsAlgebraic (constantExtensionSubfield p K) (Cl K) := isAlgebraic_closure_over_subfield (constantExtensionSubfield p K) (fun a => constantExtensionSubfield_K a)
  haveI : IsAlgClosure (constantExtensionSubfield p K) (Cl K) := ⟨inferInstance, hAlg⟩
  haveI : Normal (constantExtensionSubfield p K) (Cl K) := IsAlgClosure.normal _ _
  have halg : ∀ c : constantExtensionSubfield p K, ((algebraMap (constantExtensionSubfield p K) N c : N) : Cl K) = (c : Cl K) := fun c => by
    show ((Subfield.inclusion hN c : N) : Cl K) = (c : Cl K)
    unfold Subfield.inclusion
    rw [RingHom.codRestrict_apply]
    rfl
  let E' : IntermediateField (constantExtensionSubfield p K) (Cl K) := Subfield.toIntermediateField N (fun x => hN x.2)
  have hadj : E' = IntermediateField.adjoin (constantExtensionSubfield p K) T := by
    apply le_antisymm
    · intro x hx
      have hx' : x ∈ N := hx
      rw [hNeq] at hx'
      have hle : Subfield.closure (Set.range (algebraMap K (Cl K)) ∪ (ClosureConstantField (K := K) p : Set (Cl K)) ∪ T) ≤
          (IntermediateField.adjoin (constantExtensionSubfield p K) T).toSubfield := by
        refine Subfield.closure_le.2 ?_
        rintro y ((⟨a, rfl⟩ | hy) | hy)
        · exact (IntermediateField.adjoin (constantExtensionSubfield p K) T).algebraMap_mem ⟨_, constantExtensionSubfield_K a⟩
        · exact (IntermediateField.adjoin (constantExtensionSubfield p K) T).algebraMap_mem ⟨y, constantExtensionSubfield_k p K hy⟩
        · exact IntermediateField.subset_adjoin _ _ hy
      exact hle hx'
    · rw [IntermediateField.adjoin_le_iff]
      intro t ht
      show t ∈ N
      rw [hNeq]; exact Subfield.subset_closure (Or.inr ht)
  haveI : Finite T := hT.to_subtype
  have hfdA : FiniteDimensional (constantExtensionSubfield p K) (IntermediateField.adjoin (constantExtensionSubfield p K) T) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (hAlg.isAlgebraic x).isIntegral
  letI : Algebra K (constantExtensionSubfield p K) := ((algebraMap K (Cl K)).codRestrict (constantExtensionSubfield p K) (fun a => constantExtensionSubfield_K a)).toAlgebra
  haveI : IsScalarTower K (constantExtensionSubfield p K) (Cl K) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hsepA : Algebra.IsSeparable (constantExtensionSubfield p K) (IntermediateField.adjoin (constantExtensionSubfield p K) T) :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable (F := constantExtensionSubfield p K) (S := T)).2
      fun t ht => (hsep t ht).tower_top (constantExtensionSubfield p K)
  have hfdE : FiniteDimensional (constantExtensionSubfield p K) E' := hadj ▸ hfdA
  have hsepE : Algebra.IsSeparable (constantExtensionSubfield p K) E' := hadj ▸ hsepA
  have hnormE : Normal (constantExtensionSubfield p K) E' := by
    refine IntermediateField.normal_iff_forall_map_le'.2 fun σ => ?_
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (IntermediateField.mem_map _).1 hy
    let s : GK K := { σ.toRingEquiv with
      commutes' := fun a => σ.commutes ⟨algebraMap K (Cl K) a, constantExtensionSubfield_K a⟩ }
    exact hst s x hx
  haveI := hfdE
  haveI := hsepE
  haveI := hnormE
  haveI hgalE : IsGalois (constantExtensionSubfield p K) E' := isGalois_iff.2 ⟨hsepE, hnormE⟩
  let f : N ≃+* E' :=
    { toFun := fun z => ⟨z.1, z.2⟩
      invFun := fun z => ⟨z.1, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let e : N ≃ₐ[constantExtensionSubfield p K] E' := AlgEquiv.ofRingEquiv (f := f) (fun c => by
    apply Subtype.ext
    show ((algebraMap (constantExtensionSubfield p K) N c : N) : Cl K) = (c : Cl K)
    exact halg c)
  refine ⟨LinearEquiv.finiteDimensional e.symm.toLinearEquiv, IsGalois.of_algEquiv e.symm, fun τ => ?_⟩
  let τ' : E' ≃ₐ[constantExtensionSubfield p K] E' := e.symm.trans (τ.trans e)
  let τ'' : Cl K ≃ₐ[constantExtensionSubfield p K] Cl K := τ'.liftNormal (Cl K)
  let s : GK K := { τ''.toRingEquiv with
    commutes' := fun a => τ''.commutes ⟨algebraMap K (Cl K) a, constantExtensionSubfield_K a⟩ }
  refine ⟨s, fun x hx => τ''.commutes ⟨x, hx⟩, fun z => ?_⟩
  have h1 := AlgEquiv.liftNormal_commutes τ' (Cl K) (e z)
  show ((τ z : N) : Cl K) = τ'' (z : Cl K)
  have h2 : (z : Cl K) = algebraMap E' (Cl K) (e z) := rfl
  rw [h2, h1]
  show ((τ z : N) : Cl K) = (((e.symm.trans (τ.trans e)) (e z) : E') : Cl K)
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
  rfl

end FunctionFieldLFunctionRoots
end G
end PadicSections
