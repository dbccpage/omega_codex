import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.MarkedGroupStep
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.GradedMatrixComparison
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.ClusterCount
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.MarkedStepStatement

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 Filter Topology Matrix Module AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃ AbsoluteGrothendieck.W71 AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 (Eig EigBasis Eqv GaussField₂ Hol IsHolomorphicOverRadius IsEig KK Split ThetaConnection Tors beta chi dZ dd es expSeries_add₅ expSeries_zero₅ form onS onZ
  shift toV val)
open AbsoluteGrothendieck.W72 (Cong Lin IsNearModLattice Tate ev0)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections (exponentialProperties independentEigensectionFamily y_rad cusp_vectors_linearIndependent powerSeriesSaturation shiftedSectionSpan eigenDefectOperator differentialLinearMap rad_normal₂)
open AbsoluteGrothendieck.TransportRankOne (iA IsPrimePowerTorsionPoint ConvergesOnOpenPolydisc₂)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X}

theorem exists_basis_dd_eq_X_of_step_atEveryPrime (hGr : GradedOrGrowthStatementAtEveryPrime p) {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') :
    ∃ x w i0, EigBasis p (fun a => z.β (s.π a)) (M'.LineGradedSenMatrix z.G fun a => z.β (s.π a)) x w ∧ x i0 = 0 ∧
      dd (fun a => z.β (s.π a)) (fun r => M'.ab (M'.b r)) (w i0) = PowerSeries.X ∧
      ∀ i, i ≠ i0 → dd (fun a => z.β (s.π a)) (fun r => M'.ab (M'.b r)) (w i) = 0 := by
  obtain ⟨x, w, i0, a, b, c, d⟩ := (graded_Tl_beta_pi_atEveryPrime hGr s).2.2.2.2.2
  exact ⟨x, w, i0, a, b, (es_sub_one_dotProduct_eq_dd _ _ _).symm.trans c, fun i hi => (es_sub_one_dotProduct_eq_dd _ _ _).symm.trans (d i hi)⟩

open Classical in
theorem eventually_card_near_eigBasis_pt_eq_atEveryPrime (hEx : MarkedGroupDataExist₂AtEveryPrime p) (hGr : GradedOrGrowthStatementAtEveryPrime p) (hMk : Mark_Cut_atEveryPrime p) (hD : Dat_Cut_atEveryPrime p) (hCmp : Cmp_Cut_atEveryPrime p)
    {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') (L : Matrix (Fin M'.R) (Fin M'.R) z'.G.CC) (Q : Prop)
    (hL : ∀ v ∈ Rad X.x, L *ᵥ (fun r => z'.G.io (GaussFieldAbelConverse.zc p (MvPowerSeries.constantCoeff (M'.D v r)))) = 0)
    (hQ : Q → ∀ v, L *ᵥ v = 0 → v ∈ Submodule.span z'.G.CC ((fun (v : X.F) (r : Fin M'.R) =>
      z'.G.io (GaussFieldAbelConverse.zc p (MvPowerSeries.constantCoeff (M'.D v r)))) '' (Rad X.x : Set X.F)))
    {x0 : Fin M'.R → z.G.CC} {w0 : Fin M'.R → Fin M'.R → PowerSeries z.G.CC}
    (hE0 : EigBasis p (fun a => z.β (s.π a)) (M'.LineGradedSenMatrix z.G (fun a => z.β (s.π a))) x0 w0) {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ N in atTop, ∀ (x1 : Fin M'.R → z'.G.CC) (w1 : Fin M'.R → Fin M'.R → PowerSeries z'.G.CC),
      EigBasis p (s.pt N).β (s.pt N).T x1 w1 → ∀ y : z'.G.CC,
      (Finset.univ.filter fun i => IsNearModLattice (fun a => s.φ (z.β (s.π a))) μ y (x1 i)).card =
        (Finset.univ.filter fun i => IsNearModLattice (fun a => s.φ (z.β (s.π a))) μ y (s.φ (x0 i))).card ∧
      (Q → finrank z'.G.CC (Submodule.span z'.G.CC {v : Fin M'.R → z'.G.CC |
          ∃ i, IsNearModLattice (fun a => s.φ (z.β (s.π a))) μ y (s.φ (x0 i)) ∧
            v = L *ᵥ (ev0 fun r => PowerSeries.map s.φ (w0 i r))}) ≤
        finrank z'.G.CC (Submodule.span z'.G.CC {v : Fin M'.R → z'.G.CC |
          ∃ i, IsNearModLattice (fun a => s.φ (z.β (s.π a))) μ y (x1 i) ∧ v = L *ᵥ (ev0 (w1 i))})) := by
  have e : ∀ v, (ev0 fun r => TransportRankOne.res p z'.G.io (fun a => s.φ (z.β (s.π a))) 1 (iA p (M'.D v r))) =
      fun r => z'.G.io (GaussFieldAbelConverse.zc p (MvPowerSeries.constantCoeff (M'.D v r))) := fun v => funext fun r => by
    rw [ev0, (res_one_eq_onS_and_onZ _ _).2, onZ_const]
  rw [← gradedMatrix_at_one_atEveryPrime M' z.G (lin_beta_pi_atEveryPrime s)] at hE0
  filter_upwards [card_near_eq_card_near_map_atEveryPrime hEx hGr hMk hD hCmp s (ζ := 1) ⟨0, fun _ => one_pow _⟩ L (fun v hv => by rw [e]; exact hL v hv)
    hE0 hμ] with N hN x1 w1 h1 y
  have e1 : M'.TranslateGradedSenMatrix z'.G (s.pt N).β 1 = (s.pt N).T := gradedMatrix_at_one_atEveryPrime M' z'.G (eucl_lin_atEveryPrime (s.pt N))
  obtain ⟨a, b⟩ := hN x1 w1 (by rw [e1]; exact h1) y
  exact ⟨a, fun q => b ⟨rfl, by simp only [e]; exact hQ q⟩⟩
variable (p)

theorem oneStepClusters_of_hypotheses_atEveryPrime (hEx : MarkedGroupDataExist₂AtEveryPrime p) (hGr : GradedOrGrowthStatementAtEveryPrime p) (hC : ClassesOfPointAtEveryPrime p) (hMk : Mark_Cut_atEveryPrime p) (hD : Dat_Cut_atEveryPrime p)
    (hCmp : Cmp_Cut_atEveryPrime p) (hEg : UnconditionalSenOperator.SenEigenvalueOfCoboundaryTwistAtEveryPrime p) : StepZeroStatementAtEveryPrime p := by
  intro X M M' z z' s
  refine ⟨?_, ?_⟩
  · obtain ⟨μ, h1, h2⟩ := ((eventually_sep₂_atEveryPrime hC z s.k).and self_mem_nhdsWithin).exists
    exact ⟨μ, h2, h1⟩
  obtain ⟨c, C, hc, hE⟩ := etaAtNearClassOfHypotheses_holds_atEveryPrime p (etaExistsUnique_holds₂ p) (etaEmbeddingNaturality_holds p) (etaBoundByIndex_holds p) hC X M M' z
  obtain ⟨x0, w0, i0, hE0, hx0, h00, h01⟩ := exists_basis_dd_eq_X_of_step_atEveryPrime hGr s
  have hr := exists_eq_beta_pi_iff_exists_cong_atEveryPrime M M' s.k s.π s.hV s.hπ z.β
  obtain ⟨-, -, -, ⟨XX, hX⟩, -, -, hK, -⟩ := hC X M z
  have main : ∀ μ : ℝ, 0 < μ → z.Sep s.k μ → ∀ᶠ N in atTop, IsFineMarkedStepAtEveryPrime (s.scale N) μ C := by
    intro μ hμ hs
    have hm : 0 < min μ (μ / c) := lt_min hμ (div_pos hμ hc)
    have hcm : c * min μ (μ / c) ≤ μ := by
      rw [mul_comm, ← le_div_iff₀ hc]; exact min_le_right _ _
    filter_upwards [eventually_norm_pt_c_le_atEveryPrime s hm, eventually_card_near_eigBasis_pt_eq_atEveryPrime hEx hGr hMk hD hCmp s ((0 : Matrix _ _ z.G.CC).map s.φ) False
      (fun v _ => by rw [Matrix.map_zero _ (map_zero _), zero_mulVec]) False.elim hE0 hm] with N h1 h2
    obtain ⟨a1, a2⟩ := cluster_count_of_step_atEveryPrime hC (s.scale N) hm.le (sep_mono₂_atEveryPrime hs (min_le_left _ _)) h1 hr hE0 hx0 h00
      h01 0 (fun _ => 0) False False.elim
      (fun κ => ⟨(finrank_K_inf_Cb_pi_eq_atEveryPrime hEx hGr hC hMk hEg z s.hV s.hπ κ).1, False.elim⟩) h2
    refine ⟨hμ, hs, fun l hl i => (h1 l hl i).trans (min_le_left _ _), fun x' hx' => ?_,
      fun XX' a κ b => ⟨(a2 XX' a κ b).1, trivial⟩, ?_⟩
    · obtain ⟨κ, b1, b2⟩ := a1 x' hx'
      exact ⟨κ, b1, b2.trans (min_le_left _ _)⟩
    · rintro x' x hx' ⟨κ0, h3, h4⟩
      obtain ⟨κ, b1, b2⟩ := a1 x' hx'
      obtain ⟨e1, e2, e3⟩ := hE (s.pt N) (s.scale N) _ hm h1 x' κ0 hx' h3.1 ((h3.2 κ b1.1).trans b2)
      rw [((hK κ0).2.2.2.1 x h4).2]
      exact ⟨fun i j => (e1 i j).trans hcm, fun i l hl => (e2 i l hl).trans hcm, e3⟩
  refine ⟨⟨C, main⟩, fun hlev => ?_⟩
  have h1 : ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ x ∈ XX, ∃ i j, μ < ‖z.eta x i j‖ := by
    refine (eventually_all_finset XX).mpr fun x hx => ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hlev x (hX.1 x hx))
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (norm_pos_iff.mpr hj))] with μ hμ
    exact ⟨i, j, hμ⟩
  obtain ⟨μ, ⟨g1, g2⟩, g3⟩ := ((h1.and (eventually_sep₂_atEveryPrime hC z s.k)).and self_mem_nhdsWithin).exists
  filter_upwards [main μ g3 g2] with N hN x' hx' h0
  obtain ⟨κ, b1, -⟩ := hN.2.2.2.1 x' hx'
  obtain ⟨x, hx, he⟩ := hX.2.2 κ b1.1
  obtain ⟨i, j, hij⟩ := g1 x hx
  have := (hN.2.2.2.2.2 x' x hx' ⟨κ, b1, eqv_beta_symm_atEveryPrime z he⟩).1 i j
  rw [h0] at this
  simp only [StepAtEveryPrime.πC, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_sub, norm_neg,
    (s.scale N).φ_norm] at this
  exact absurd hij (not_lt.mpr this)

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
