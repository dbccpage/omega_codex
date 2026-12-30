import Gln.AbelianVarieties.ThetaFunctions.Exponential.AbelianVariety
import Gln.AbelianVarieties.ThetaFunctions.AlgebraicTheta.Part01
import Gln.AbelianVarieties.ThetaFunctions.Uniformization.Defs

open Five ThetaGeometricPoints TorusPolarisation.T AnalyticThetaSeries.K ThetaAlgebraization ConjugateThetaModels Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace ThetaUniformization.UniformizationLemmas

variable {K F M M' : Fld} {A : AbVar K} {B : AbVar F} {e : Qb →+* ℂ} {ε : ℚ → Qb} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ Cx A e}
  {j' : V (Fin g') →+ Cx B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : RationalVectorPair (Fin g) →+ ThetaGeometricPoints.Geo A} {π' : RationalVectorPair (Fin g') →+ ThetaGeometricPoints.Geo B}

theorem quotientThetaModel_exists_nsmul_eq_zero (h : QuotientThetaModel A X π) (a) : ∃ n : ℕ, n ≠ 0 ∧ n • π a = 0 := by
  obtain ⟨m, m0, k⟩ := h.ker.2
  obtain ⟨n, n0, l⟩ := WAll.exists_den a
  exact ⟨m * n, mul_ne_zero m0 n0, by rw [← map_nsmul, mul_smul, k _ l]⟩

end ThetaUniformization.UniformizationLemmas

end
