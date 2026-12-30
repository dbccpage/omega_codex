import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CharacteristicTwo.LayerFunctionFieldReduction
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.FiniteExtensionFunctionField

noncomputable section

namespace PadicSections
namespace G

open B

theorem isAlgClosed_fieldRange {k E : Type} [Field k] [Field E] [IsAlgClosed k] (f : k →+* E) :
    IsAlgClosed f.fieldRange :=
  IsAlgClosed.of_ringEquiv k _ f.rangeRestrictFieldEquiv

theorem isFunField_fieldRange {k E : Type} [Field k] [Field E] [Algebra k E] [IsAlgClosed k]
    (hF : IsFunField k E) : IsFunField (algebraMap k E).fieldRange E := by
  set C := (algebraMap k E).fieldRange
  letI : Algebra k C := ((algebraMap k E).rangeRestrictField).toAlgebra
  haveI : IsScalarTower k C E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI hCalg : Algebra.IsAlgebraic k C := by
    refine ⟨fun c => ?_⟩
    obtain ⟨a, ha⟩ := RingHom.mem_fieldRange.1 c.2
    have hc : c = algebraMap k C a := Subtype.ext ha.symm
    rw [hc]
    exact isAlgebraic_algebraMap a
  haveI : IsAlgClosed C := isAlgClosed_fieldRange (algebraMap k E)
  refine ⟨?_, ?_, ?_⟩
  · haveI : Algebra.EssFiniteType k E := (IntermediateField.fg_top_iff (F := k) (E := E)).1 hF.1
    haveI : Algebra.EssFiniteType C E := Algebra.EssFiniteType.of_comp k C E
    exact (IntermediateField.fg_top_iff (F := C) (E := E)).2 inferInstance
  · obtain ⟨y, hy, hyalg⟩ := hF.2.1
    refine ⟨y, Transcendental.extendScalars C hy, ?_⟩
    set K1 := IntermediateField.adjoin k ({y} : Set E)
    set K2 := IntermediateField.adjoin C ({y} : Set E)
    have hle : ∀ z ∈ K1, z ∈ K2 := by
      have : K1 ≤ K2.restrictScalars k := by
        rw [IntermediateField.adjoin_le_iff]
        intro z hz
        exact IntermediateField.subset_adjoin C _ hz
      exact fun z hz => this hz
    let i : K1 →+* K2 :=
      { toFun := fun z => ⟨z.1, hle z.1 z.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    letI : Algebra K1 K2 := i.toAlgebra
    haveI : IsScalarTower K1 K2 E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have hinj : Function.Injective (algebraMap K1 K2) := fun a b h =>
      Subtype.ext (congrArg (fun z : K2 => (z : E)) h)
    exact Algebra.IsAlgebraic.extendScalars hinj
  · intro a ha
    have hirr := minpoly.irreducible ha.isIntegral
    exact minpoly.mem_range_of_degree_eq_one C a (IsAlgClosed.degree_eq_one_of_irreducible C hirr)

theorem layerConstantsAlgClosed_holds : LayerConstantsAlgClosed := by
  intro k L A _ _ _ _ _ l hk E
  exact isAlgClosed_fieldRange _

theorem layerFunFieldOverImage_holds : LayerFunFieldOverImage := by
  intro k L A _ _ _ _ _ l hk hF E hE
  letI : Algebra k E := ((algebraMap L E).comp (algebraMap k L)).toAlgebra
  haveI : IsScalarTower k L E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact isFunField_fieldRange (isFunField_of_finiteDimensional₃ (k := k) (L := L) (M := E) hF)

theorem layersAreFunFields_holds : LayersAreFunFields :=
  layersAreFunFields_of layerConstantsAlgClosed_holds layerFunFieldOverImage_holds

end G
end PadicSections

end
