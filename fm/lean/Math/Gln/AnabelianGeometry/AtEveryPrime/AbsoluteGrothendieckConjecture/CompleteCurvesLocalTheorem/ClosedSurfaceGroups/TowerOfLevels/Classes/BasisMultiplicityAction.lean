import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Classes.BasisMultiplicityAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Notation

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W71.Ch
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology PowerSeries Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X}

theorem two_le_prime_of_context_atEveryPrime (X : CtxAtEveryPrime p) : 2 ≤ p := by
  have h1 := X.hyp.1.1
  have h2 := (Fact.out : p.Prime).two_le
  omega

theorem chi_mul_apply_beta_ab_atEveryPrime (z : PtAtEveryPrime M) {U : Subgroup (padicInertiaSubgroup p)} (hU : z.Grp U) {σ : RingAut z.G.CC} (u : X.H0)
    (hu : (u : padicInertiaSubgroup p) ∈ U) (h : z.G.IsIsometricAutomorphismOver σ (u : padicInertiaSubgroup p)) {v : X.F} (hv : v ∈ M.V) :
    z.G.io (chi p (u : padicInertiaSubgroup p)) * σ (z.β (M.ab v)) = z.β (M.ab (X.ρ u v)) := by
  simp only [PtAtEveryPrime.β, map_sum, map_mul, h.2.1, h.2.2, hU.2.2.2 u hu v hv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W71.Ch

end
