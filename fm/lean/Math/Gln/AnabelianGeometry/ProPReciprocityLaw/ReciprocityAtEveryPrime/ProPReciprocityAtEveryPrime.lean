import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.BigMonodromy.BigLevelsOfWeilLayers
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.BigMonodromy.BigMonodromyOfGenericMembers
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.GluingOfFilledLevels.CurveFromFillings
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.LocalLawWithNode
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.NodeSplitsMembersAtTwo
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.ExtensionsWithoutNodes.OuterModelFromLocalLaw
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.ExtensionsWithoutNodes.CurveFromOuterModel
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Summands.BigMembersAreNotNodal
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.ReductionToPrimeTwoAndGluing
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Weights.WeightsAndLocalLaw
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Weights.WeilLayersArePureAndHodgeTate

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP

theorem Dyadic.inputs : Dyadic.Inputs :=
  haveI := Forms.Rigidity.riemannExistence
  have weil : AnabelianReciprocityLaw.Galois.AbelianIffWeil := AnabelianReciprocityLaw.galoisSteps.abelianIffWeil
  have quotient := AnabelianReciprocityLaw.Jacobians.quotientOfJacobian_holds
  have framed := Weights.weilIsFramed 2 weil (AnabelianReciprocityLaw.Motives.abelianFromCurves quotient)
    (Eigenforms.Weights.layersAreDual 2) (Weights.weightTheorems 2)
  have parts : WeilMembersAreParts 2 := Summands.weilMembersAreParts_of_abelianIffWeil weil quotient (AbelianUniformBounds.lat_of AbelianUniformBounds.leaves)
  reciprocityHypotheses_of_gluing_of_statements_at_two puncturedCurveOfCurveFillings_at_every_prime (Nodes.nodeSplitsMembers Two.inputs.tate (Nodes.nodeGivesGraphOfPuncturedCurves framed))
    (Big.membersAreBig (Big.weilHasBigLevels framed)) (Summands.bigMembersAreNotNodal_of_periodBound Two.inputs parts)
    (Smooth.curveOfNoNode_of_outerModelOfNoNode (Smooth.outerModelOfNoNode (Weights.localLaw 2) framed)) parts

theorem proPReciprocityAtEveryPrime : ProPReciprocityAtEveryPrime := Dyadic.inputs.reciprocity

theorem closedProPReciprocityAtEveryPrime : ClosedProPReciprocityAtEveryPrime := Dyadic.inputs.closed

end MainClauses.AnabelianReciprocity.ProP
