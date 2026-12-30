import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TransportOfEta.GaussFieldPairing
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.GaussPointClasses

namespace AbsoluteGrothendieck.TransportRankOne.Te
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne.S0 Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem continuous_transport_gamma_atEveryPrime {X X1 : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {M1 : ModAtEveryPrime X1} {z : PtAtEveryPrime M} {z1 : PtAtEveryPrime M1} (t : TrAtEveryPrime z z1) :
    Continuous t.γ :=
  (AddMonoidHomClass.isometry_of_norm t.γ t.γ_norm).continuous

theorem transport_gamma_mem_gaussField₂_atEveryPrime {X X1 : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {M1 : ModAtEveryPrime X1} {z : PtAtEveryPrime M} {z1 : PtAtEveryPrime M1} (t : TrAtEveryPrime z z1)
    {a : z.G.CC} (ha : a ∈ z.G.FF) : t.γ a ∈ z1.G.FF := by
  have hcl : IsClosed (z1.G.FF : Set z1.G.CC) := by
    rw [z1.G.FF_eq]; exact isClosed_closure
  have hS : IsClosed (t.γ ⁻¹' (z1.G.FF : Set z1.G.CC)) := hcl.preimage (continuous_transport_gamma_atEveryPrime p t)
  have hsub : (Subfield.closure ((z.G.C' : Set z.G.CC) ∪ Set.range z.G.θ) : Set z.G.CC) ⊆
      t.γ ⁻¹' (z1.G.FF : Set z1.G.CC) := by
    have : Subfield.closure ((z.G.C' : Set z.G.CC) ∪ Set.range z.G.θ) ≤
        z1.G.FF.comap t.γ.toRingHom := by
      rw [Subfield.closure_le]
      rintro c (hc | ⟨j, rfl⟩)
      · obtain ⟨b, rfl⟩ := (z.G.memIffMemRangeEmbedding c).1 hc
        show t.γ (z.G.io b) ∈ z1.G.FF
        rw [t.mapEmbeddingEqSmul]; exact gaussField_io_mem _ _
      · show t.γ (z.G.θ j) ∈ z1.G.FF
        rw [t.γ_θ]; exact sum_mem fun l _ => mul_mem (sz_theta_mem _ _) (gaussField_io_mem _ _)
    exact fun b hb => this hb
  have hFF : (z.G.FF : Set z.G.CC) ⊆ t.γ ⁻¹' (z1.G.FF : Set z1.G.CC) := by
    rw [z.G.FF_eq]; exact closure_minimal hsub hS
  exact hFF ha

theorem beta_transport_q_eq_chi_mul_atEveryPrime {X X1 : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {M1 : ModAtEveryPrime X1} {z : PtAtEveryPrime M} {z1 : PtAtEveryPrime M1} (t : TrAtEveryPrime z z1)
    (a : M.B) : z1.β (t.y.q a) = z1.G.io (chi p t.y.σ) * t.γ (z.β a) := by
  simp only [PtAtEveryPrime.β, t.lat.2.2, map_sum, map_mul, t.γ_θ, t.mapEmbeddingEqSmul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end

end AbsoluteGrothendieck.TransportRankOne.Te
