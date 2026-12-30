import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OddCharacteristic.CoverInvariantsReduction

noncomputable section

set_option linter.style.haveILetI false

namespace PadicSections
namespace G

theorem extensionSameCharacteristic_holds : ExtensionSameCharacteristic := by
  intro K F _ _ _ p
  exact Algebra.charP_iff K F p

section
variable {K₁ K₂ F : Type} [Field K₁] [Field K₂] [Field F] [Algebra K₁ F] [Algebra K₂ F]

theorem fieldRange_eq_of_sameAlgebraMapRange (h : SameAlgebraMapRange K₁ K₂ F) :
    (algebraMap K₁ F).fieldRange = (algebraMap K₂ F).fieldRange := by
  ext x
  rw [RingHom.mem_fieldRange, RingHom.mem_fieldRange]
  exact h x

def sbLPTrEquiv (h : SameAlgebraMapRange K₁ K₂ F) : K₁ ≃+* K₂ :=
  ((algebraMap K₁ F).rangeRestrictFieldEquiv.trans
    (RingEquiv.subfieldCongr (fieldRange_eq_of_sameAlgebraMapRange h))).trans
    (algebraMap K₂ F).rangeRestrictFieldEquiv.symm

theorem sbLPTrEquiv_spec (h : SameAlgebraMapRange K₁ K₂ F) (c : K₁) :
    algebraMap K₂ F (sbLPTrEquiv h c) = algebraMap K₁ F c := by
  have e := congrArg Subtype.val
    ((algebraMap K₂ F).rangeRestrictFieldEquiv.apply_symm_apply
      ((RingEquiv.subfieldCongr (fieldRange_eq_of_sameAlgebraMapRange h))
        ((algebraMap K₁ F).rangeRestrictFieldEquiv c)))
  exact e

end

theorem functionFieldConstantsChange_holds : FunctionFieldConstantsChange := by
  intro K₁ K₂ F _ _ _ _ _ h hF
  letI : Algebra K₁ K₂ := (sbLPTrEquiv h).toRingHom.toAlgebra
  haveI : IsScalarTower K₁ K₂ F :=
    IsScalarTower.of_algebraMap_eq (fun c => (sbLPTrEquiv_spec h c).symm)
  haveI hCalg : Algebra.IsAlgebraic K₁ K₂ := by
    refine ⟨fun c => ?_⟩
    have hc : c = algebraMap K₁ K₂ ((sbLPTrEquiv h).symm c) :=
      ((sbLPTrEquiv h).apply_symm_apply c).symm
    rw [hc]
    exact isAlgebraic_algebraMap _
  refine ⟨?_, ?_, ?_⟩
  · haveI : Algebra.EssFiniteType K₁ F := (IntermediateField.fg_top_iff (F := K₁) (E := F)).1 hF.1
    haveI : Algebra.EssFiniteType K₂ F := Algebra.EssFiniteType.of_comp K₁ K₂ F
    exact (IntermediateField.fg_top_iff (F := K₂) (E := F)).2 inferInstance
  · obtain ⟨y, hy, hyalg⟩ := hF.2.1
    refine ⟨y, Transcendental.extendScalars K₂ hy, ?_⟩
    set E1 := IntermediateField.adjoin K₁ ({y} : Set F)
    set E2 := IntermediateField.adjoin K₂ ({y} : Set F)
    have hle : ∀ z ∈ E1, z ∈ E2 := by
      have : E1 ≤ E2.restrictScalars K₁ := by
        rw [IntermediateField.adjoin_le_iff]
        intro z hz
        exact IntermediateField.subset_adjoin K₂ _ hz
      exact fun z hz => this hz
    let i : E1 →+* E2 :=
      { toFun := fun z => ⟨z.1, hle z.1 z.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    letI : Algebra E1 E2 := i.toAlgebra
    haveI : IsScalarTower E1 E2 F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have hinj : Function.Injective (algebraMap E1 E2) := fun a b hab =>
      Subtype.ext (congrArg (fun z : E2 => (z : F)) hab)
    exact Algebra.IsAlgebraic.extendScalars hinj
  · intro a ha
    have ha1 : IsAlgebraic K₁ a := ha.restrictScalars K₁
    exact (h a).1 (hF.2.2 a ha1)

theorem algClosedConstantsChange_holds : AlgClosedConstantsChange := by
  intro K₁ K₂ F _ _ _ _ _ h hc
  exact IsAlgClosed.of_ringEquiv K₁ K₂ (sbLPTrEquiv h)

end G
end PadicSections

end
