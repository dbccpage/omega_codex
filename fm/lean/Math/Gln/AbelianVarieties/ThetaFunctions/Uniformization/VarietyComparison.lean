import Gln.AbelianVarieties.ThetaFunctions.Exponential.AbelianVariety
import Gln.AbelianVarieties.ThetaFunctions.Computability.Primes
import Gln.AbelianVarieties.ThetaFunctions.Exponential.EtaleChart

open Five ThetaGeometricPoints Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace ThetaUniformization.UniformizationLemmas

variable {K F M M' : Fld} {A : AbVar K} {B : AbVar F} {e : Qb →+* ℂ} {ε : ℚ → Qb} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}

abbrev cv (A : AbelianVarietyPoints.AbVar K) : AbVar K := ⟨A.X, A.grp, A.proper, A.integral⟩

variable {A : AbelianVarietyPoints.AbVar K} {l r : ℕ} [Fact l.Prime]
end ThetaUniformization.UniformizationLemmas

end
