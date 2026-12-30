import Gln.AbelianVarieties.ThetaFunctions.Assembly.Lemmas
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.AlgebraicMapDefs
import Gln.AbelianVarieties.ThetaFunctions.Exponential.DifferentialsBaseChange
import Gln.AbelianVarieties.ThetaFunctions.FieldEmbeddings.CountableSubfield
import Gln.AbelianVarieties.ThetaFunctions.FieldEmbeddings.ComplexEmbedding
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.ConjugateExponentialStatement
import Gln.AbelianVarieties.ThetaFunctions.Exponential.Lattice
import Gln.AbelianVarieties.ThetaFunctions.Exponential.Lemmas
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.ExponentialLatticeStatement

namespace ThetaGeometricPoints

open Five Filter Topology CategoryTheory AlgebraicGeometry Limits ValuativeLift ComplexPointConvergence Matrix TensorProduct ExponentialDifferentials
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem expConjugate : ExpConjugate := fun _ _ _ _ _ τ _ h => (ExponentialDifferentials.main h).2.1 τ

end ThetaGeometricPoints
