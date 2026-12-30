import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.NormalisedGroupStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.CentraliserConclusion
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.Normaliser
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.ContinuousAutomorphisms

namespace ProPGrothendieck.IR
open ProPGrothendieck.SurfaceActionLimitTower.M
theorem irreducibleKernelCurveConditions_of (hd : ProPGrothendieck.IR.NoFixedClassAndWeightAtPoint) (tz : ProPGrothendieck.IR.NormalizingAutOpenNormalStatement) : ProPGrothendieck.IR.IrreducibleKernelCurveConditions := by
  intro p _ Y Z W h2 g
  obtain ⟨nf, x, hx⟩ := hd p Y Z W h2 g
  have hw := fun y => weightsSpreadOverPoints_holds p Y Z W x y ⟨hx, ⊤, fun e _ _ => h2 e⟩
  obtain ⟨y, X, t, S, fi, k0⟩ := OpenSubgroupCriterionFirstCase.sx_holds₂ p Y Z W hw nf
  obtain ⟨N, hN⟩ := OpenSubgroupCriterionFirstCase.ri_of_ua OpenSubgroupCriterionFirstCase.ua_holds₂ p Y Z _ (decompositionGroupConj_holds p Y Z W y).1 X t S (hw y).1 (hw y).2 fi k0
  refine ⟨higherDimensionalBase_kd_holds p Y Z W hw nf, N, fun U c cc co => hN c cc fun O hO => ?_⟩
  obtain ⟨V, hV⟩ := tz p Y Z U c h2 g cc co O hO
  exact ⟨V, fun e _ => hV e trivial⟩
end ProPGrothendieck.IR
