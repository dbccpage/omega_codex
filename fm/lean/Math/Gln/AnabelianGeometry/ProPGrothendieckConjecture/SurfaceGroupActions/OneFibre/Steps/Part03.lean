import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoveringInertiaStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.Main

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionThirdCase
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
theorem DN_of_decompositionGroupConj_WD_KD : DecompositionGroupConj → WeightsSpreadOverPoints → HigherBaseCore → DecompositionGroupCriterion := by
  intro lod wd kd p _ Y Z V y h
  have H := weightCriterion_cw_holds p Y Z _ (lod p Y Z V y).1 h
  refine kd p Y Z V (fun x => wd p Y Z V y x ⟨H.1, nr_of_forall_mem H.2.2⟩) fun x n U => by_contra fun c => H.2.1 x n ⟨U, fun e _ m => by_contra fun b => c ⟨e, m, fun q ⟨w, a, d⟩ => b ⟨q, ?_⟩⟩⟩
  rwa [← Z.con.2.1 (d.trans (Z.inn e x).1.symm)]
end ProPGrothendieck.OpenSubgroupCriterionThirdCase
