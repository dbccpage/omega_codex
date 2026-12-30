import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.UniversalUnramifiedNorms.PeriodHomomorphism

namespace AbsoluteGrothendieck.TransportRankOne.Te
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne.S0 Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem continuous_transport_gamma {X X1 : Ctx p} {M : Mod X} {M1 : Mod X1} {z : Pt M} {z1 : Pt M1} (t : Tr z z1) :
    Continuous t.γ :=
  (AddMonoidHomClass.isometry_of_norm t.γ t.γ_norm).continuous

theorem transport_gamma_mem_gaussField₂ {X X1 : Ctx p} {M : Mod X} {M1 : Mod X1} {z : Pt M} {z1 : Pt M1} (t : Tr z z1)
    {a : z.G.CC} (ha : a ∈ z.G.FF) : t.γ a ∈ z1.G.FF := by
  have hcl : IsClosed (z1.G.FF : Set z1.G.CC) := by
    rw [z1.G.FF_eq]; exact isClosed_closure
  have hS : IsClosed (t.γ ⁻¹' (z1.G.FF : Set z1.G.CC)) := hcl.preimage (continuous_transport_gamma p t)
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

theorem beta_transport_q_eq_chi_mul {X X1 : Ctx p} {M : Mod X} {M1 : Mod X1} {z : Pt M} {z1 : Pt M1} (t : Tr z z1)
    (a : M.B) : z1.β (t.y.q a) = z1.G.io (chi p t.y.σ) * t.γ (z.β a) := by
  simp only [Pt.β, t.lat.2.2, map_sum, map_mul, t.γ_θ, t.mapEmbeddingEqSmul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem fixes_subfield_of_fixes_generator {g : ℕ} (G : GaussField₂ p g) (σ : G.De) {L : Subfield G.CC} {x0 : G.CC} {F : Polynomial G.CC}
    (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F) (h : σ.1 x0 = x0) : ∀ a ∈ L, σ.1 a = a := by
  intro a ha
  rw [hL.2.2.2.2] at ha
  have hle : Subfield.closure ((G.FF : Set G.CC) ∪ {x0}) ≤
      RingHom.eqLocusField σ.1.toRingHom (RingHom.id G.CC) := by
    rw [Subfield.closure_le]
    rintro b (hb | hb)
    · exact σ.2.2 b hb
    · rw [Set.mem_singleton_iff.1 hb]; exact h
  exact hle ha

end
end AbsoluteGrothendieck.TransportRankOne.Te
