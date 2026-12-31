import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.TranslateDimensions
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.LatticeMapPullback

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.S0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.Tra AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂ AbsoluteGrothendieck.TransportRankOne.FormDescentKernel AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace AbsoluteGrothendieck.TransportRankOne.Pair AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem not_mem_FF_of_eta_ne_zero_atEveryPrime (hCL : ClassesOfPointAtEveryPrime p) (hHy : EtaExistsUnique p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M)
    (x : z.G.CC) (hx : z.eta x ≠ 0) : x ∉ z.G.FF := by
  intro he
  obtain ⟨c, hc, hb⟩ := (hCL X M z).2.1
  have hP : z.P x = fun _ _ => 0 := by
    funext σ
    have h0 : σ.1 x - x = 0 := by rw [σ.2.2 _ he, sub_self]
    have h1 : z.β (z.P x σ) = σ.1 x - x :=
      Classical.epsilon_spec (p := fun a => z.β a = σ.1 x - x) ⟨0, by rw [h0, r1_beta_zero_atEveryPrime]⟩
    have h2 := hb (z.P x σ)
    rw [h1, h0, norm_zero] at h2
    exact norm_le_zero_iff.1 (le_of_mul_le_mul_left (by rwa [mul_zero]) hc)
  have h3 : z.G.IsEtaFormOf (fun _ (_ : Fin M.h) => 0) fun _ _ => 0 :=
    ⟨0, ∅, fun _ hs => absurd hs (Finset.notMem_empty _), fun σ _ => by simp⟩
  have h4 : z.G.IsEtaFormOf (fun _ (_ : Fin M.h) => 0) (z.G.hy fun _ _ => 0) := Classical.epsilon_spec ⟨_, h3⟩
  refine hx ?_
  rw [PtAtEveryPrime.eta, hP]
  exact (hHy _ _ z.G).1 _ _ _ h4 h3

theorem r1_Dim_atEveryPrime (hG : GradedOrGrowthStatementAtEveryPrime p) (hU : TranslatesHaveSameClassesAtEveryPrime p) (hIso : KernelClassesInvariantAtEveryPrime p) {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} (z : PtAtEveryPrime M) (k' : ℕ)
    (π : M'.B →ₗ[ℤ_[p]] M.B) (hV : M.IsModPowerKernel k' M'.V) (hπ : ∀ w ∈ M'.V, M.ab w = π (M'.ab w))
    {ζ : Fin M'.h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) {x : z.G.CC} (hx : ¬ Eqv (fun a => z.β (π a)) 0 x) :
    Module.finrank z.G.CC (Eig (fun a => z.β (π a)) (M'.TranslateGradedSenMatrix z.G (fun a => z.β (π a)) ζ) x) = z.m x := by
  obtain ⟨xs, ⟨w1, hw1⟩, hxs⟩ := hU X M M' z k' π _ hV hπ rfl
  obtain ⟨w, hw⟩ := hxs ζ hζ
  obtain ⟨-, -, -, -, -, x0, u, i0, hu, h0, -, h1⟩ := (hG X M M' z π _ (fun v hv => ((hV v).1 hv).1) hπ rfl).1
  have hK : KK (fun a => z.β (π a)) (M'.LineGradedSenMatrix z.G fun a => z.β (π a)) (fun r => M'.ab (M'.b r)) x =
      Eig (fun a => z.β (π a)) (M'.LineGradedSenMatrix z.G fun a => z.β (π a)) x := by
    rw [← KZ_expSeries_sub_one_eq_KK]
    exact le_antisymm (Submodule.span_mono fun v hv => hv.1) (Submodule.span_le.2 fun v hv =>
      Submodule.subset_span ⟨hv, r1_eig_dot hu h0 h1 hx v (Submodule.subset_span hv)⟩)
  rw [(hw.2.2.2.2 x).2.2.2, ← (hw1.2.2.2.2 x).2.2.2, ← hIso X M M' z k' π hV hπ x]
  exact ((LinearEquiv.ofEq _ _ hK).finrank_eq).symm

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
