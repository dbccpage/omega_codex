import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.LatticeMapEquality
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.PartStatements


namespace AbsoluteGrothendieck.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X X1 : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {M1 : ModAtEveryPrime X1} {z : PtAtEveryPrime M} {z1 : PtAtEveryPrime M1} (t : TrAtEveryPrime z z1)

theorem beta_q_eq_chi_mul_gamma_atEveryPrime (a : M.B) : z1.β (t.y.q a) = z1.G.io (chi p t.y.σ) * t.γ (z.β a) := by
  simp only [PtAtEveryPrime.β, t.lat.2.2, map_sum, map_mul, t.γ_θ, t.mapEmbeddingEqSmul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem norm_io_chi_eq_one_atEveryPrime : ‖z1.G.io (chi p t.y.σ)‖ = 1 := by
  rw [z1.G.io_norm, chi, ← rankOneBaseCp_iota_eq₂, AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.iota_norm, PadicInt.norm_units]

end

theorem exists_del_ne_zero_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) {act : OpenInertiaAction p M.h} (hP : Pair p X.ρ M.V act M.ab) :
    ∃ r, delAtEveryPrime p M r ≠ 0 := by
  by_contra hn
  have h0 : ∀ r, delAtEveryPrime p M r = 0 := fun r => by_contra fun e => hn ⟨r, e⟩
  obtain ⟨v, hv, e⟩ := hP.2.2.2.1 1
  have k := ab_expand M.ex.2.1 hP.2.2.1 ⟨v, hv⟩
  have k2 : M.ab v = 0 := k.trans (Finset.sum_eq_zero fun r _ => by
    rw [show basisAbelianImages M.ab M.b r = 0 from h0 r, smul_zero])
  have := congrFun (e.symm.trans k2) ⟨0, by show 0 < M.d + 1 + M.e; omega⟩
  exact one_ne_zero this

theorem beta_eq_point_beta₂_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) {c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])}
    (hc : ∀ j a, c j (toV p a) = form (z.c j) a) : beta p z.G.io z.G.θ c = z.β := by
  funext a
  simp only [beta, PtAtEveryPrime.β, hc]
