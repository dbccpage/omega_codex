import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.ClassPoints

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceClasses.L0 Filter Topology Module AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃ AbsoluteGrothendieck.W71 AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 (EigBasis Eqv Hol KK Split Tors dd es form onS onZ val FunAuxiliaryStatement)
open AbsoluteGrothendieck.W72 (Cong Lin IsNearModLattice Tate ev0)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (ClosedEigensectionsKilledAtZero)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections (y_rad powerSeriesSaturation)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
theorem stepProperties_of_cuspClassesNear (hEx : Up.L0.MarkedGroupDataExist₂ p) (hGr : Up.L0.GradedOrGrowthStatement p) (hU : Up.L0.ClassesOfPoint p) (hMk : Mark_Cut p)
    (hD : Dat_Cut p) (hCmp : Cmp_Cut p) (hEg : UnconditionalSenOperator.SenEigenvalueOfCoboundaryTwist p) (hC : ClassesOfPoint p) (hCu : CuspStatement p)
    (hI : kernelAtBasePointBound p) (hN : cuspClassesNear p) : StepProperties p := by
  intro X M M' z z' s
  obtain ⟨⟨μ0, hμ0, hs0⟩, ⟨C, hC0⟩, -⟩ :=
    oneStepClusters_of_hypotheses p hEx hGr hU hMk hD hCmp hEg X.P M.up M'.up z.up z'.up (freeModuleStep s)
  have hsep : ∀ μ, z.up.Sep s.k μ → z.Sep s.k μ := fun μ h κ κ' a b c => h κ κ' (cuspClasses_up a) (cuspClasses_up b) c
  obtain ⟨L, hL1, hL2⟩ := existsCuspKernelMatrix_of_classesOfPoint p (discFunctionProperties_holds₃ p) hU X M'
  obtain ⟨n, y0, c0, hc0, hy⟩ := hN X M M' z z' s
  obtain ⟨x0, w0, i0, hE0, hx0, h00, h01⟩ := exists_basis_dd_eq_X_of_step hGr (freeModuleStep s)
  have hL := lin_beta_pi (freeModuleStep s)
  have hr := exists_eq_beta_pi_iff_exists_cong M.up M'.up s.k s.π (freeModuleStep s).hV (freeModuleStep s).hπ z.β
  have hLL : (L.map z.G.io).map s.φ = L.map z'.G.io := by
    rw [Matrix.map_map]
    exact congrArg L.map (funext s.mapCompEmbedding)
  have main : ∀ μ : ℝ, 0 < μ → z.Sep s.k μ → ∀ᶠ N in atTop, (s.scale N).Fine μ C := by
    intro μ hμ hs
    have hm : 0 < min μ μ0 := lt_min hμ hμ0
    have hsm := sep_mono₂ hs0 (min_le_right μ μ0)
    have k := hL1 _ z'.G.io
    rw [← hLL] at k
    have h3 := eventually_card_near_eigBasis_pt_eq hEx hGr hMk hD hCmp (freeModuleStep s) ((L.map z.G.io).map s.φ) True
      (fun v hv => (k _).2 (Submodule.subset_span ⟨v, hv, rfl⟩))
      (fun _ v hv => (k v).1 hv) hE0 hm
    filter_upwards [hC0 _ hm hsm, h3, hy _ hm] with N h1 h2 ⟨y1, d1, c1, hc1⟩
    exact fine_step_of_cusp_basis hU (kernelClassesInvariant_of_gradedSenMatrixExists p hEx hGr hU hMk hEg) hCu hI (s.scale N) hm (min_le_left _ _) hs
      (fine_freeModuleStep_scale s N h1) hL1 (hL2 (s.pt N)) hL hr hE0 hx0 h00 h01 h2 c0 c1 d1 hc0 hc1
  refine ⟨⟨μ0, hμ0, hsep _ hs0⟩, ⟨C, main⟩, fun hlev => ?_⟩
  obtain ⟨XX, hX⟩ := (hC X M z).2.2.2.1
  have h1 : ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ x ∈ XX, ∃ i j, μ < ‖z.eta x i j‖ := by
    refine (eventually_all_finset XX).mpr fun x hx => ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hlev x (hX.1 x hx))
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (norm_pos_iff.mpr hj))] with μ hμ
    exact ⟨i, j, hμ⟩
  obtain ⟨μ, ⟨g1, g2⟩, g3⟩ := ((h1.and (eventually_sep₂ hU z.up s.k)).and self_mem_nhdsWithin).exists
  filter_upwards [main μ g3 (hsep μ g2)] with N hN x' hx' h0
  obtain ⟨κ, b1, -⟩ := hN.2.2.2.1 x' hx'
  obtain ⟨x, hx, he⟩ := hX.2.2 κ b1.1
  obtain ⟨i, j, hij⟩ := g1 x hx
  have := (hN.2.2.2.2.2 x' x hx' ⟨κ, b1, eqv_beta_symm z.up he⟩).1 i j
  rw [h0] at this
  simp only [Step.πC, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_sub, norm_neg,
    (s.scale N).φ_norm] at this
  exact absurd hij (not_lt.mpr this)

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
