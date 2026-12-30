import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Complements
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.ConditionalReciprocityFromWeilLayers
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.CurveFromOneDyadicPlace.OneLocalCurveSufficesAtTwo
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.ProPReciprocityTheorem
import Gln.AnabelianGeometry.ProPReciprocityLaw.PuncturedCurves.WeilNumbersOfLayers
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic

theorem reciprocityHypotheses_of_gluing_of_statements_at_two (glue : ∀ (p : ℕ) [Fact p.Prime], PuncturedCurveOfCurveFillings p) (nodeSplitsMembers : NodeSplitsMembers 2)
    (membersAreBig : MembersAreBig 2) (bigMembersAreNotNodal : BigMembersAreNotNodal 2) (curveOfNoNode : CurveOfNoNode 2)
    (parts : WeilMembersAreParts 2) : Inputs where
  galois := AnabelianReciprocityLaw.galoisSteps
  converse _ _ _ _ _ _ hX := Punctured.hasWeilLayers_of_isPuncturedCurve AnabelianReciprocityLaw.reciprocityLaw hX
  odd := proPReciprocity
  two :=
    haveI := Forms.Rigidity.riemannExistence
    ⟨nodeSplitsMembers, membersAreBig, bigMembersAreNotNodal, curveOfNoNode, curveOfLocalCurve_of_periodBound Two.inputs parts⟩
  glue := glue
  unique := puncturedCurveIsUnique

end MainClauses.AnabelianReciprocity.ProP.Dyadic
