import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaceCount.FrobeniusOnPlaces
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaceCount.Restriction
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaceCount.Transitivity
import Gln.AnabelianGeometry.Foundations.Curves.ReductionDescent.ContractionProper

noncomputable section

namespace PadicSections
namespace G
namespace PlaceBelowConstantExt

open B GeometricTowerFields GeometricPlaceAction PlaceRestrictionFrobenius

set_option linter.unusedSectionVars false

variable {p : ℕ} {K : Type} [Field K] (L' : IntermediateField K (HE.Cl K)) [Algebra (kk p K) L']
  (h1 : ∀ c : kk p K, ((algebraMap (kk p K) L' c : L') : HE.Cl K) = c)

theorem inclusion_algebraMap_constants_eq (c : kk p K) :
    IntermediateField.inclusion (GeometricFixesConstants.constantExtension_le_of_algebraMap_coe L' h1) (algebraMap (kk p K) (LL p K) c) =
      algebraMap (kk p K) L' c := by
  apply Subtype.ext; rw [h1]; rfl

def yP (x : HPlace (kk p K) L') : HPlace (kk p K) (LL p K) :=
  ⟨prj L' (GeometricFixesConstants.constantExtension_le_of_algebraMap_coe L' h1) x, fun c => by
    show IntermediateField.inclusion (GeometricFixesConstants.constantExtension_le_of_algebraMap_coe L' h1) (algebraMap (kk p K) (LL p K) c) ∈ x.1
    rw [inclusion_algebraMap_constants_eq L' h1]; exact x.2.1 c, (FunctionFieldLFunctionRoots.placeRestrictsToPlace_holds p K L' h1 x).1⟩

theorem yP_val_eq_prj (x : HPlace (kk p K) L') : (yP L' h1 x).1 = prj L' (GeometricFixesConstants.constantExtension_le_of_algebraMap_coe L' h1) x := rfl

theorem piK_yP_eq_comap (x : HPlace (kk p K) L') :
    piK p K (yP L' h1 x) = x.1.comap (algebraMap K L') := by
  ext a; rfl

theorem exists_of_prj (y : HPlace (kk p K) (LL p K)) :
    ∃ x : HPlace (kk p K) L', prj L' (GeometricFixesConstants.constantExtension_le_of_algebraMap_coe L' h1) x = y.1 := by
  obtain ⟨B, hB⟩ := exists_valuationSubring_comap_eq₇
    (IntermediateField.inclusion (GeometricFixesConstants.constantExtension_le_of_algebraMap_coe L' h1)).toRingHom y.1
  refine ⟨⟨B, fun c => ?_, fun ht => y.2.2 ?_⟩, hB⟩
  · have : algebraMap (kk p K) (LL p K) c ∈ B.comap
        (IntermediateField.inclusion (GeometricFixesConstants.constantExtension_le_of_algebraMap_coe L' h1)).toRingHom := by
      rw [hB]; exact y.2.1 c
    rw [ValuationSubring.mem_comap] at this
    have e := inclusion_algebraMap_constants_eq L' h1 c
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
    rwa [e] at this
  · rw [← hB, ht]; ext a; simp

end PlaceBelowConstantExt
end G
end PadicSections
