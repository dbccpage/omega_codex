import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaces.PlaceTransitivity
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaces.CyclicSubgroup
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.ChevalleyExtension
import Gln.AnabelianGeometry.Foundations.Curves.ReductionLifting.PlaceBelow
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.FrobeniusPullback

noncomputable section

namespace PadicSections
namespace G

open IntermediateField B

theorem intermediatePlace_ext {K F E : Type} [Field K] [Field F] [Algebra K F] [Field E]
    [Algebra F E] [Algebra K E] [IsScalarTower K F E] (L : IntermediateField F E) :
    letI : Algebra K L := ((algebraMap F L).comp (algebraMap K F)).toAlgebra
    ∀ x : HPlace K L, ∃ W : ValuationSubring E, W ≠ ⊤ ∧ (∀ c : K, algebraMap K E c ∈ W) ∧
      W.comap (algebraMap L E) = x.1 := by
  let _ : Algebra K L := ((algebraMap F L).comp (algebraMap K F)).toAlgebra
  intro x
  obtain ⟨W, hW⟩ := exists_valuationSubring_comap_algebraMap_eq (F := L) (M := E) x.1
  refine ⟨W, ?_, fun c => ?_, hW⟩
  · rintro rfl
    apply x.2.2
    rw [← hW]
    ext y; simp
  · have h1 := x.2.1 c
    rw [← hW, ValuationSubring.mem_comap] at h1
    have h2 : algebraMap L E (algebraMap K L c) = algebraMap K E c := by
      change algebraMap F E (algebraMap K F c) = algebraMap K E c
      rw [← IsScalarTower.algebraMap_apply]
    rwa [h2] at h1

end G
end PadicSections
