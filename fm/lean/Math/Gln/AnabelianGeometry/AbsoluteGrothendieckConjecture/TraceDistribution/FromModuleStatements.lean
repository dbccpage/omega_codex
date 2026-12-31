import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Assembly
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.Main

namespace AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem freeOpenSubgroupsTraceVanishing_of_traceBound (hAP : AbsoluteGrothendieck.SecondMomentModules.Mod.traceBoundOfPresentation p) : FreeOpenSubgroupsTraceVanishing p :=
  freeOpenSubgroupsTraceVanishing_of_killing_of_traceBound p (AbsoluteGrothendieck.SecondMomentModules.Mod.freeSubgroupKillingPolynomial_holds p) (AbsoluteGrothendieck.SecondMomentModules.Mod.traceBound_free_of_traceBound p hAP)

theorem proPTraceVanishing_of_level_bound_of_surface (hAP : AbsoluteGrothendieck.SecondMomentModules.Mod.traceBoundOfPresentation p) (hPSS : AbsoluteGrothendieck.SecondMomentModules.Mod.modulePresentationSurfaceCase p) : ProPTraceVanishing p :=
  proPTraceVanishing_of_killing_of_traceBound p (AbsoluteGrothendieck.SecondMomentModules.Mod.freeSubgroupKillingPolynomial_holds p) (AbsoluteGrothendieck.SecondMomentModules.Mod.O2S_of p hPSS) (AbsoluteGrothendieck.SecondMomentModules.Mod.traceBound_free_of_traceBound p hAP)
    (AbsoluteGrothendieck.SecondMomentModules.Mod.surfaceSubgroupTraceBound_of_presentation p hAP hPSS)

end
end AbsoluteGrothendieck.SecondMomentModules
