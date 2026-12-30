import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.PlaceInvariance
import Gln.AnabelianGeometry.Foundations.Valuations.Conjugacy.Transitivity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G

open SpecialisationDatum GenusZeroSpecialisation HR

theorem valuationRingOverGaussUnique_holds : ValuationRingOverGaussUnique := by
  intro K _ p l n a u hl hn ha hu D w' hw'
  haveI : IsGalois (RatFunc (HE.Cl K)) (MarkedLineTower l a) := isGalois_proLTower _ _ _ _ _
  obtain ⟨ρ, hρ⟩ := ValConjTrans.trans (M := RatFunc (HE.Cl K)) D.w w' (by rw [D.wOver, hw'])
  ext b
  exact (hρ b).symm.trans (D.keep ρ b)

theorem specialisationRespectsReduction_of_residueRange (hR : ResidueRangeLeReducedTower) : SpecialisationRespectsReduction :=
  specialisationRespectsReduction_of (stabiliserPreservesTowerPlace_of valuationRingOverGaussUnique_holds) hR

end G
end PadicSections
