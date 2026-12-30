import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.InverseLimits.Part07
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.InverseLimits.Part04
noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory

theorem lambdaIsUnit_of_base (hB : Base) : LambdaIsUnit := by
  intro m B hs
  obtain ⟨k, hk⟩ := exists_oddPow_eq_generator hB m B hs
  exact ⟨k, fun H g => by rw [profinitePow_oddPow, hk, profinitePow_ofAdd_one]⟩

end PadicSections.GrothendieckTeichmullerTheory
