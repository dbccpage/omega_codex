import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.LatticeCellBound.PushforwardBounded
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.LevelSeparationConsequences

namespace AbsoluteGrothendieck.SecondMomentDistributions.LatticeCellBound
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem a_L4a_of (hD1 : D1_Cut p) (hD1F : AddCharIntegerKernelFacts p) (hD2L : LocallyConstantHasLevel p) (hOB : LatticeOrbitBound p)
    (hUNI : AuxiliaryLinearStatement p) (hU1 : U1_Cut p) : PushforwardRationalBounded p := by
  intro ι _ μ Φ S u u' K κ s s' γ Y g hSU hΦ hu hu' huu hκ hκK hs hs' hss hO hF hR hI hSc hY hγ hg
  exact ⟨fourier_bound_res_indicator hD1 hD1F μ K κ s s' γ g hκK hss hF hγ hg, rational_push_res μ g _ Y hR hg,
    pushforward_eigenprojector_bounded hD2L hOB hUNI hU1 μ Φ S u u' K κ s s' γ Y g hSU hΦ hu hu' huu hκ hκK hs hs' hO hI
      hSc hY hγ hg⟩

theorem L4a_thm : PushforwardRationalBounded p :=
  a_L4a_of AbsoluteGrothendieck.SecondMomentDistributions.D.d_D1_thm AbsoluteGrothendieck.SecondMomentDistributions.D.addCharIntegerKernelFacts_holds AbsoluteGrothendieck.SecondMomentDistributions.D.locallyConstantHasLevel_holds (latticeOrbitBound_holds p)
    (AbsoluteGrothendieck.SecondMomentDistributions.U.formUniqueness_holds₂ p) (AbsoluteGrothendieck.SecondMomentDistributions.U.u_U1_thm (p := p))

end
end AbsoluteGrothendieck.SecondMomentDistributions.LatticeCellBound
