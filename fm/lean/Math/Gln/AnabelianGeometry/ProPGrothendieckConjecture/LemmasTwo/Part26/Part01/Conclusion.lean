import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Combination

namespace ProPGrothendieck.MotivicMarkedExtensions.T1
theorem tower_conclusion_of_ramified_layers (sq : CenterlessWithSurfaceGroupLayers) (pc : ProPQuotientCocyclesPass) (fb : EnoughRamifiedLayers) (ci : TailsGiveRigidCharacters₂) (ey : RamifiedLayerConclusion) (o : SingleOrbitStatement) : TA := fun p _ g Ω P _ _ _ _ _ _ _ _ _ M h p2 gn mc K κ E _ _ _ _ _ _ _ _ _ ι j π jc ji πc πs πk lo E' _ _ _ _ φ π' φc φs φk φπ =>
  forallProPQuotientExtension_of_ramifiedLayers sq pc fb ci ey (fun _ _ => True) (fun p _ g Ω P _ _ _ _ _ _ _ _ _ M h p2 gn mc _ => o p g Ω P M h p2 gn mc) p g Ω P M h p2 gn mc K κ E ι j π jc ji πc πs πk lo E' φ π' φc φs φk φπ trivial
end ProPGrothendieck.MotivicMarkedExtensions.T1
