import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.DualityAndTransport.PeriodMapHomomorphism
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.MarkedGroupStatements

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.S0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem sz_beta_add_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (a b : M.B) : z.β (a + b) = z.β a + z.β b := by
  simp only [PtAtEveryPrime.β, form, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, mul_add]

theorem sz_beta_inj_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) : Function.Injective z.β := by
  obtain ⟨c, hc, h⟩ := (hC X M z).2.1
  intro a b hab
  have h1 : z.β (a - b) = 0 := by
    have := sz_beta_add_atEveryPrime z (a - b) b
    rw [sub_add_cancel, hab] at this
    exact (add_eq_right.1 this.symm)
  have h2 := h (a - b)
  rw [h1, norm_zero] at h2
  have h3 : ‖a - b‖ ≤ 0 := by
    by_contra hn
    exact absurd h2 (not_le.2 (mul_pos hc (not_le.1 hn)))
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h3)

theorem sz_P_spec_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (x : z.G.CC) (σ : z.G.De) (h : Eqv z.β x (σ.1 x)) :
    σ.1 x = x + z.β (z.P x σ) := by
  obtain ⟨a, ha⟩ := h
  have : z.β (z.P x σ) = σ.1 x - x :=
    Classical.epsilon_spec (p := fun a => z.β a = σ.1 x - x) ⟨a, by rw [ha]; ring⟩
  rw [this]; ring

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.S0

end
