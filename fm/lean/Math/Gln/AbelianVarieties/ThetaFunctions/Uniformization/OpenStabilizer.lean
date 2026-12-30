import Gln.AbelianVarieties.ThetaFunctions.Computability.Primes
import Gln.AbelianVarieties.ThetaFunctions.Exponential.EtaleChart
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.OpenStabilizer

namespace ThetaUniformization.OpenStabilizer₃

open Five ThetaGeometricPoints Filter Topology Matrix CategoryTheory AlgebraicGeometry
variable {K : Fld} {A : AbVar K} {σ : K →+* ℂ} {V : A.X.left.Opens}
open Limits ValuativeLift ComplexPointConvergence TensorProduct ExponentialDifferentials
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem exists_finset_gal_smul_eq_self (P : ThetaGeometricPoints.Geo A) : ∃ S : Finset Qb, ∀ g : Gal K, (∀ z ∈ S, g.1 z = z) → g • P = P := by
  exact exists_open P

end ThetaUniformization.OpenStabilizer₃
