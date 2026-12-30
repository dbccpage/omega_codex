import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.Assembly
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.IndexPInduction.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.ProPCompletion.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.SurfaceForm.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.FreeIndexP.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.PowerAutomorphism.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.CrossedMapSemisimplicity.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.SurfaceIndexP.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.SurfaceNormalForm.Main

namespace AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem schreierFreeProP_of_freeIndexP (hFS : FreeStep_Cut p) : SchreierFreeProP p := Top.schreierFreeProP_of_freeIndexP_assembly p IndexPInduction.openSubgroupIndexPInduction_holds hFS
theorem schreierSurfaceProP_of_surfaceStep (hSS : SurfStep_Cut p) : SchreierSurfaceProP p := Top.schreierSurfaceProP_of_surface_step p IndexPInduction.openSubgroupIndexPInduction_holds hSS
theorem freeProPTraceVanishing_of_freeStep (hFS : FreeStep_Cut p) : FreeProPTraceVanishing p := Top.freeProPTraceVanishing_of_schreier p (freeOpenSubgroupsTraceVanishing_holds p) (schreierFreeProP_of_freeIndexP p hFS)
theorem surfaceProPTraceVanishing_of_chiOnH2 (hH2 : H2ConditionOpenSubgroup p) : SurfaceProPTraceVanishing p := Top.surfaceProPTraceVanishing_of_proP p (proPTraceVanishing_holds p) hH2
theorem existsCompleteCurveInstance_of_freeStep (hFS : FreeStep_Cut p) (hPH : GeneratorPowerAutExists p) (hKI : GeneratorPowerAutSemisimple p) : ExistsCompleteCurveInstance p :=
  Top.existsCompleteCurveInstance_of_schreierFreeProP p (ProPCompletion₂.freeProPGroupExists_holds p) (schreierFreeProP_of_freeIndexP p hFS) hPH hKI
theorem dualityInstanceExists_of_commutatorClosure (hPD : AbsoluteGrothendieck.DualityKoszulLatticeNorm.CommutatorPoincareDualityInstance p) : PoincareDualityInstanceExists p := Top.dualityInstanceExists_of_commutatorClosure₂ p (ProPCompletion₂.freeProPGroupExists_holds p) hPD
theorem chiOnH2IffWeightCondition_of_surfaceStep (hSS : SurfStep_Cut p) : H2ConditionOpenSubgroup p := H2.h2_main p IndexPInduction.openSubgroupIndexPInduction_holds hSS (H2.surfaceForm_proportional p)
theorem surfaceProPTraceVanishing_of_surfaceStep (hSS : SurfStep_Cut p) : SurfaceProPTraceVanishing p := surfaceProPTraceVanishing_of_chiOnH2 p (chiOnH2IffWeightCondition_of_surfaceStep p hSS)
theorem dualityInstanceExists_holds : PoincareDualityInstanceExists p := dualityInstanceExists_of_commutatorClosure p (AbsoluteGrothendieck.DualityKoszulLatticeNorm.commutatorClosureDualityInstance_holds₂ p)
theorem schreierFreeProP_holds : SchreierFreeProP p := schreierFreeProP_of_freeIndexP p (FreeIndexP.freeIndexPStep_holds (p := p))
theorem freeProPTraceVanishing_holds : FreeProPTraceVanishing p := freeProPTraceVanishing_of_freeStep p (FreeIndexP.freeIndexPStep_holds (p := p))
theorem existsCompleteCurveInstance_of_powerAut (hPH : GeneratorPowerAutExists p) (hKI : GeneratorPowerAutSemisimple p) : ExistsCompleteCurveInstance p := existsCompleteCurveInstance_of_freeStep p (FreeIndexP.freeIndexPStep_holds (p := p)) hPH hKI
theorem existsCompleteCurveInstance_of_semisimple (hKI : GeneratorPowerAutSemisimple p) : ExistsCompleteCurveInstance p := existsCompleteCurveInstance_of_powerAut p (PowerAutomorphism.generatorPowerAutExists_holds (p := p)) hKI
theorem existsCompleteCurveInstance_holds₈ : ExistsCompleteCurveInstance p := existsCompleteCurveInstance_of_semisimple p (CrossedMapSemisimplicity.generatorPowerAutSemisimple_holds (p := p))
theorem surfaceIndexPStep_holds : SurfStep_Cut p := SurfaceIndexP.surfaceStep_of_normalForm_of_normalized (p := p) (SurfaceNormalForm.surfaceSystemNormalForm_holds (p := p)) (SurfaceIndexP.normalizedSurfaceStep_holds (p := p))
theorem schreierSurfaceProP_holds : SchreierSurfaceProP p := schreierSurfaceProP_of_surfaceStep p (surfaceIndexPStep_holds p)
theorem chiOnH2IffWeightCondition_holds₂ : H2ConditionOpenSubgroup p := chiOnH2IffWeightCondition_of_surfaceStep p (surfaceIndexPStep_holds p)
theorem surfaceProPTraceVanishing_holds : SurfaceProPTraceVanishing p := surfaceProPTraceVanishing_of_surfaceStep p (surfaceIndexPStep_holds p)

end
end AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final
