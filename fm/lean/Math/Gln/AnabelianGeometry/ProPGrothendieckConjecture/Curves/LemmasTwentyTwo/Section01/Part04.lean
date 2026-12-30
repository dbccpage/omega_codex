import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section01.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section01.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.V
open ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T
theorem d0_of (_ : B.InertialCentralizerLemma) (_ : W.C1) (_ : W.PassageToBoundary) (_ : W.RootsOnDisc) : D0 := by
  intro p hp Y T v D x fl na cv xm dx ζ a b t _ _ auxiliaryFullCondition gd og rt tk W₀ s pt sL un
  obtain ⟨R, K⟩ := exists_disc_ring_special_fibre fl na cv xm dx auxiliaryFullCondition gd og rt.1 tk pt sL un
  exact ⟨⟨W₀, R⟩, rfl, K.dk, fun V z d _ k => Subgroup.mem_bot.2 (inertia_trivial_at_generic_place auxiliaryFullCondition z.1 k), W.holdsNearBoundary_inertia_subset K,
    fun N md nu xN σ m => (congrArg _ K.hA).trans ((image_localRing_eq_of_inertial fl na cv xm dx gd pt md nu xN m).trans K.hA.symm)⟩
end ProPGrothendieck.CurveTowers.V
