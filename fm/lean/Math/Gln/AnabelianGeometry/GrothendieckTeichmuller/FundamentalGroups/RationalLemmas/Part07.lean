import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalLemmas.Part08
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalDeckGroup.Deck
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups
namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem K0_of_Lib (_L : BaseFacts) : K0 := fun e K _ =>
  ⟨fun g s t hg => (exists_deckMap_of_gammaTwo K g s t hg).imp fun _ hh => ⟨hh, ContinuousMap.ext fun x =>
      ((e.cov.fib K x _).2 ⟨g, s, t, hh x⟩).symm⟩,
    isDeckRelated_trans, isDeckRelated_symm,
    fun _ _ j => ContinuousMap.ext fun x => forget_valueMap_subtuple e j x (sx j x) ⟨rfl, rfl⟩, profiniteFundamentalGroup_eq_closure_lifts e K⟩

end PadicSections.GrothendieckTeichmullerTheory.R
