import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.FunctionStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.TensorRelations.QuadraticRelations

namespace AbsoluteGrothendieck.DepthThreeToAllJets.TensorRelations

theorem lowDegreeFormRelations_holds₂ : TensorStep := fun _ _ _ _ _ _ π ε n μ ρ hc hn hρ hμ hA hB hC =>
  exists_eq_C_mul_of_three_relations π ε n μ ρ hc hn hρ hμ hA hB hC

end AbsoluteGrothendieck.DepthThreeToAllJets.TensorRelations
