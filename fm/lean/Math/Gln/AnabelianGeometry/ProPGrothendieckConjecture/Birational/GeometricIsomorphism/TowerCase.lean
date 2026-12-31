import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.LineAutomorphismStatements

namespace ProPGrothendieck.Birational₂
theorem birationalGrothendieck_one_of_valuationPair (pg : PadicConstantFieldCriterion) (tg : TowerConstantFieldProperties) (dk : DK) (vr : CorrespondingValuationPairExists) (rd : ReductionFromValuationPair) (tw : FieldIsoOfConstantIsoNearOne) : BirationalGrothendieckOverTowers 1 := fun p _ X Y α h c =>
  have x := tg p X ⟨c.1, c.2.2.imp (·.1) (·.1)⟩
  have y := tg p Y ⟨c.2.1, c.2.2.imp (·.2) (·.2.1)⟩
  have a := pg p X.L h x.1 x.2
  have b := pg p Y.L h y.1 y.2
  have k := dk p 1 X Y α c
  tw X Y α a b k.1 (rd X Y α a b k.1 (vr p 1 X Y α c k.1 k.2))
end ProPGrothendieck.Birational₂
