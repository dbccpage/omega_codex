import Gln.AbelianVarieties.ThetaFunctions.Exponential.Lemmas
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.ExponentialLatticeStatement

namespace ThetaGeometricPoints

open Five Filter Topology CategoryTheory AlgebraicGeometry Limits ValuativeLift ComplexPointConvergence Matrix TensorProduct ExponentialDifferentials
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem expExists : ExpExists := fun _ X => by
  obtain ⟨C⟩ := et_dim X
  exact ⟨⟨C.U, C.s, fun σ => (C.std σ).imp fun _ h => h.1⟩⟩

theorem expLattice : ExpLattice := fun _ _ _ _ _ _ h => (ExponentialDifferentials.main h).1

end ThetaGeometricPoints
