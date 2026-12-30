import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.LineAutomorphismStatements

noncomputable section
namespace ProPGrothendieck.Birational₂
theorem b1_of (pg : PadicConstantFieldCriterion) (t1 : T1d) (tw : FieldIsoOfConstantIsoNearOne) : B1 := fun p q _ _ X Y α p2 q2 g g' m m' d d' k =>
  tw X Y α (pg p X.L p2 g m) (pg q Y.L q2 g' m') k (t1 X Y α (pg p X.L p2 g m) (pg q Y.L q2 g' m') k d d')
end ProPGrothendieck.Birational₂
