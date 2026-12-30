import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.QuotientTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.OpenSubgroupLevels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Main

namespace ProPGrothendieck
theorem inF : InF := ⟨fun k _ _ _ => gn_holds₂ k, fun k _ _ _ Q _ _ _ _ _ _ => ga_holds₂ k Q,
  fun k _ _ _ Q _ _ _ _ _ _ => ful_holds k Q,
  fun k _ _ _ Q _ _ _ _ _ _ => twi_holds k Q,
  fun k _ _ _ k' _ _ _ Q _ _ _ _ _ _ => bcx_holds k k' Q,
  fun k _ _ _ k' _ _ _ Q _ _ _ _ _ _ => glu_holds₂ k k' Q,
  fun k _ _ _ k' _ _ _ Q _ _ _ _ _ _ => solutionAscendsConstantExtension_holds k k' Q,
  fun k _ _ _ k' _ _ _ Q _ _ _ _ _ _ => solutionDescendsConstantExtension_holds k k' Q, fun p _ Q _ _ _ _ _ _ _ a b => tf_holds₂ p Q a b⟩
theorem allQuotientTowerExists_holds : allQuotientTowerExists := quo_of inF
theorem allOpenSubgroupTowerLevels_holds : allOpenSubgroupTowerLevels := allOpenSubgroupTowerLevels_of inF
end ProPGrothendieck
