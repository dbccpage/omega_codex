import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.DecompositionGroup.Kummer
import Gln.AnabelianGeometry.Foundations.Valuations.Conjugacy.Transitivity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G

open GenusZeroSpecialisation HR

theorem valuationRingsConjugateOverKummer_holds : ValuationRingsConjugateOverKummer := by
  intro K _ l n a _ y W1 W2 hag
  set F0 := IntermediateField.adjoin (RatFunc (HE.Cl K)) ({y} : Set (MarkedLineTower l a))
  haveI : IsGalois (RatFunc (HE.Cl K)) (MarkedLineTower l a) :=
    isGalois_proLTower (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a)
  haveI : IsGalois F0 (MarkedLineTower l a) := IsGalois.tower_top_of_isGalois (RatFunc (HE.Cl K)) F0 (MarkedLineTower l a)
  have hc : W1.comap (algebraMap F0 (MarkedLineTower l a)) = W2.comap (algebraMap F0 (MarkedLineTower l a)) := by
    ext z
    exact hag z.1 z.2
  obtain ⟨ρ, hρ⟩ := ValConjTrans.trans (M := F0) W1 W2 hc
  refine ⟨ρ.restrictScalars (RatFunc (HE.Cl K)), fun z hz => ?_, fun x => (hρ x).symm⟩
  exact ρ.commutes ⟨z, hz⟩

end G
end PadicSections
