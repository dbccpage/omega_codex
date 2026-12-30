import Gln.AnabelianGeometry.ReciprocityLaw.Main
import Gln.AnabelianGeometry.ReciprocityLaw.Motives.AbelianFromCurves
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.ReciprocityFromHypotheses
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.BigImage.WeilLayersHaveBigImage
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.BigImage.GenericMembersAreBig
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Nodes.Library
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Nodes.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.SmoothCase.LocalLaw
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.SmoothCase.CurvesFromFunctionFields
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.SmoothCase.Uniqueness
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.AbelianSummands.BigMembersNotNodal
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Towers.CurveFromLocalCurve
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Weights.Duality
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Weights.WeilLayersPureHodgeTate
import Gln.AnabelianGeometry.ProPReciprocityLaw.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP
open Eigenforms

theorem Eigenforms.weilLayersToCurveHypotheses_of_ne_two (p : ℕ) [Fact p.Prime] (odd : p ≠ 2) : WeilLayersToCurveHypotheses p :=
  haveI := Forms.Rigidity.riemannExistence
  have weil : AnabelianReciprocityLaw.Galois.AbelianIffWeil := AnabelianReciprocityLaw.galoisSteps.abelianIffWeil
  have quotient := AnabelianReciprocityLaw.Jacobians.quotientOfJacobian_holds
  have framed := Weights.weilIsFramed p weil (AnabelianReciprocityLaw.Motives.abelianFromCurves quotient) (Weights.layersAreDual p)
  { nodeSplitsMembers := Nodes.nodeSplitsMembers (Nodes.nodeGivesPieces framed)
    membersAreBig := Big.membersAreBig (Big.weilHasBigLayers framed)
    bigMembersAreNotNodal := Summands.bigMembersAreNotNodal_of_periodBound AnabelianReciprocityLaw.DeRham.axSenTate HeightLimitLattices.coreGen Bound.periodBound
      weil quotient (Motives.faltings_holds p) odd
    curveOfNoNode := Smooth.curveOfNoNode_of_modelOfNoNode (Smooth.modelOfNoNode framed)
    curveOfLocalCurve := curveOfLocalCurve_of_periodBound AnabelianReciprocityLaw.DeRham.axSenTate HeightLimitLattices.coreGen Bound.periodBound
      (fun _ _ => Density.localDensity) odd
      (Summands.weilMembersAreParts_of_abelianIffWeil odd weil quotient (Motives.faltings_holds p)) }

theorem proPReciprocity : ProPReciprocity :=
  proPReciprocity_of_reciprocityLaw_of_weilLayersToCurve AnabelianReciprocityLaw.typeOfModel AnabelianReciprocityLaw.galoisSteps AnabelianReciprocityLaw.reciprocityLaw weilLayersToCurveHypotheses_of_ne_two

theorem curveIsUnique : CurveIsUnique := Smooth.curveIsUnique_of_modelIsUnique Smooth.modelIsUnique

end MainClauses.AnabelianReciprocity.ProP
