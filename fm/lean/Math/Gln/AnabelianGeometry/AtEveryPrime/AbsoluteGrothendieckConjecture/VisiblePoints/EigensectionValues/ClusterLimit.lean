import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.EigensectionValues.ClusterLimit
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.ClassesOnSublattice
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.EigensectionValues.ClusterClasses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.Statement

namespace AbsoluteGrothendieck.W80.Span
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.W72 AbsoluteGrothendieck.W72.Eta AbsoluteGrothendieck.W72.Step

noncomputable section

theorem eigenbasisSplittingReduction_holds_atEveryPrime (p : ℕ) [Fact p.Prime] : EigenbasisSplittingReductionAtEveryPrime p := by
  intro hEx hFun hInd hO hS hBC hC hStep X M M' z z' s κ w hκ hw
  classical
  obtain ⟨⟨μ, hμ, hs⟩, ⟨C, hFine⟩, -⟩ := hStep X M M' z z' s
  obtain ⟨hL, hT, hr, ⟨x0, w0, i0, hS0, hx0, h00, h01⟩, -⟩ :=
    foxCalculusReduction_holds_atEveryPrime p hEx hFun hO hC (AbsoluteGrothendieck.SenSplittingMarkedGroup.senCommutesTwistedEquivariantMap_holds_atEveryPrime p) X M M' z s.k s.π s.hV s.hπ _ rfl
  have hE0 := hS _ z.G.io _ _ _ _ _ _ z.G.io_norm hL hS0
  have hS0' := (hBC _ z'.G.CC z.G.io s.φ _ _ _ _ _ _ z.G.io_norm s.φ_norm hL hE0).1.1
  rw [Matrix.map_map, show (⇑(PowerSeries.map s.φ) ∘ onS z.G.io fun a => z.β (s.π a)) =
    onS z'.G.io fun a => s.φ (z.β (s.π a)) from funext (map_restriction_eq s.φ _ _ s.mapCompEmbedding _)] at hS0'
  have hL' : Lin z'.G.io fun a => s.φ (z.β (s.π a)) := fun a => by
    have := congrArg s.φ (hL a)
    simpa only [map_sum, map_mul, s.mapCompEmbedding] using this
  have ev : ∀ i, (ev0 fun r => PowerSeries.map s.φ (w0 i r)) = fun r => s.φ (ev0 (w0 i) r) := fun i => by
    funext r
    simp only [ev0, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
  have lam : ∀ i, ∑ r, s.φ (ev0 (w0 i) r) * s.φ (z.β (s.π (M'.ab (M'.b r)))) =
      s.φ (PowerSeries.coeff 1 (dd (fun a => z.β (s.π a)) (fun r => M'.ab (M'.b r)) (w0 i))) := fun i => by
    rw [st_lam, map_sum]
    simp only [map_mul]
  let U : ℕ → Submodule z'.G.CC (Fin M'.R → z'.G.CC) := fun N => Submodule.span z'.G.CC
    {v : Fin M'.R → z'.G.CC | ∃ x', (s.scale N).Clu x' κ ∧ ∃ w' ∈ (s.pt N).K x', v = ev0 w'}
  have gen : ∀ i, i ≠ i0 → Eqv (fun a => z.β (s.π a)) (x0 i) κ → isLimitOfSubspaces U fun r => s.φ (ev0 (w0 i) r) := by
    rintro i hi ⟨a, ha⟩ ε hε
    have hn : IsNearModLattice (fun a => s.φ (z.β (s.π a))) μ (s.φ κ) (s.φ (x0 i)) := by
      refine ⟨-a, le_trans (le_of_eq ?_) hμ.le⟩
      simp [ha, et_neg_atEveryPrime]
    obtain ⟨δ, hδ, hδε, hest⟩ := norm_component_removal_sub_le (fun r => s.φ (z.β (s.π (M'.ab (M'.b r)))))
      (fun r => s.φ (ev0 (w0 i0) r)) (fun r => s.φ (ev0 (w0 i) r)) (by rw [lam, h00]; simp)
      (by rw [lam, h01 i hi]; simp) hε
    obtain ⟨η, hη, hη'⟩ := eigensection_value_near_span p hFun (Mult.gen_main p hFun hInd)
      (Mult.mult_main p hFun (Mult.gen_main p hFun hInd)) Core.core_main _ z'.G.io _ _ _ M'.T _ _
      z'.G.io_norm hL' hT hS0' μ hμ δ hδ
    filter_upwards [hFine μ hμ hs, st_small_atEveryPrime s hδ, st_small_atEveryPrime s hη] with N h1 h2 h3
    have h4 := hη' (s.pt N).β (hC X M' (s.pt N)).2.2.1 fun i => et_diff_atEveryPrime (s.scale N) hη.le h3 _
    refine exists_near_span_cluster_class_values_atEveryPrime hC (s.scale N) h1 hr hκ _ _ hδε (et_diff_atEveryPrime (s.scale N) hδ.le h2) hest
      (fun x1 w1 hSp => ?_) fun h0 x1 w1 hSp => ?_
    · have := h4 x1 w1 hSp (s.φ κ) i hn
      rwa [ev] at this
    · have := h4 x1 w1 hSp (s.φ κ) i0 (by rw [hx0, map_zero]; exact h0)
      rwa [ev] at this
  rw [eq_span_exp_smul_of_eqv hE0 h00 h01] at hw
  show isLimitOfSubspaces U fun r => s.φ (ev0 w r)
  induction hw using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, hi, rfl⟩ := hv
    have hi' : i ≠ i0 ∧ Eqv (fun a => z.β (s.π a)) (x0 i) κ := by simpa using hi
    convert gen i hi'.1 hi'.2 using 3 with r
    simp [ev0, constantCoeff_expSeries_scaled]
  | zero =>
    convert isLimitOfSubspaces_zero U using 2 with r
    simp [ev0]
  | add u v _ _ hu hv =>
    convert isLimitOfSubspaces_add hu hv using 2 with r
    simp [ev0]
  | smul c v _ hv =>
    convert isLimitOfSubspaces_smul (s.φ c) hv using 2 with r
    simp [ev0]

end

end AbsoluteGrothendieck.W80.Span
