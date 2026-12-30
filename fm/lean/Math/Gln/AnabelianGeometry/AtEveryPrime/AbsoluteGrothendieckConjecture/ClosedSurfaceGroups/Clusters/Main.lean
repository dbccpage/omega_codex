import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Clusters.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Clusters.FixedPointStep

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Clusters₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ClosedGroupSteps Filter Topology Module AbsoluteGrothendieck.W72 AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72.Step AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72.Eta
open AbsoluteGrothendieck.L0 (onS Eqv EigBasis dd Split)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem fox_step_exists_basis_dd_eq_X_or_zero_atEveryPrime {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') :
    Lin z.G.io (fun a => z.β (s.π a)) ∧ (∀ i j, Tate (M'.T i j)) ∧
    (∀ y, (∃ a', y = z.β (s.π a')) ↔ ∃ a, Cong s.k a 0 ∧ y = z.β a) ∧
    ∃ (x : Fin M'.FreeModuleRank → z.G.CC) (w : Fin M'.FreeModuleRank → Fin M'.FreeModuleRank → PowerSeries z.G.CC) (i0 : Fin M'.FreeModuleRank),
      Split p (fun a => z.β (s.π a)) (M'.T.map (onS z.G.io fun a => z.β (s.π a))) x w ∧ x i0 = 0 ∧
      dd (fun a => z.β (s.π a)) M'.δ (w i0) = PowerSeries.X ∧
      ∀ i, i ≠ i0 → dd (fun a => z.β (s.π a)) M'.δ (w i) = 0 := by
  obtain ⟨a, b, c, d, -⟩ :=
    Up.W72.foxMatrixProperty_holds_atEveryPrime p (Up.up_Ex_atEveryPrime p) (W71.discFunctionProperties_holds₃ p) (W71.restrictionToSigmaRingHom_holds p) (Up.markedGroups_classesOfPoint_atEveryPrime p) (SenSplittingMarkedGroup.senCommutesTwistedEquivariantMap_holds_atEveryPrime p) X.P M.up M'.up
      z.up s.k s.π (sc_up_atEveryPrime s).hV (sc_up_atEveryPrime s).hπ _ rfl
  exact ⟨a, b, c, d⟩

theorem cl_main_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) (hCu : CuspStatementAtEveryPrime p) (hK : ExistsCuspKernelMatrix₂AtEveryPrime p) (hI : KernelBoundedByPowerSpaceAtEveryPrime p) (hN : CuspClassesNearAlongStepAtEveryPrime p) :
    StepPropertiesAtEveryPrime p := by
  have hU := Up.markedGroups_classesOfPoint_atEveryPrime p
  intro X M M' z z' s
  obtain ⟨⟨μ0, hμ0, hs0⟩, ⟨C, hC0⟩, -⟩ := Up.up_Step_atEveryPrime p X.P M.up M'.up z.up z'.up (sc_up_atEveryPrime s)
  have hsep : ∀ μ, z.up.Sep s.k μ → z.Sep s.k μ := fun μ h κ κ' a b c => h κ κ' (sc_cl_atEveryPrime a) (sc_cl_atEveryPrime b) c
  obtain ⟨L, hL1, hL2⟩ := hK X M'
  obtain ⟨n, y0, c0, hc0, hy⟩ := hN X M M' z z' s
  obtain ⟨hL, hT, hr, x0, w0, i0, hS0, hx0, h00, h01⟩ := fox_step_exists_basis_dd_eq_X_or_zero_atEveryPrime s
  have hE0 := W71.splittingProperty_holds p _ z.G.io _ _ _ _ _ _ z.G.io_norm hL hS0
  have hS0' := (W71.eigenbasisBaseChange_holds p _ z'.G.CC z.G.io s.φ _ _ _ _ _ _ z.G.io_norm s.φ_norm hL hE0).1.1
  rw [Matrix.map_map, show (⇑(PowerSeries.map s.φ) ∘ onS z.G.io fun a => z.β (s.π a)) =
    onS z'.G.io fun a => s.φ (z.β (s.π a)) from funext (W72.Step.map_restriction_eq s.φ _ _ s.mapCompEmbedding _)] at hS0'
  have hL' : Lin z'.G.io fun a => s.φ (z.β (s.π a)) := fun a => by
    have := congrArg s.φ (show z.β (s.π a) = ∑ i, z.G.io (GaussFieldAbelConverse.zc p (a i)) * z.β (s.π (Pi.single i 1)) from hL a)
    simpa only [map_sum, map_mul, s.mapCompEmbedding] using this
  have main : ∀ μ : ℝ, 0 < μ → z.Sep s.k μ → ∀ᶠ N in atTop, (s.scale N).Fine μ C := by
    intro μ hμ hs
    have hm : 0 < min μ μ0 := lt_min hμ hμ0
    have hsm := st_sep_mono_atEveryPrime hs0 (min_le_right μ μ0)
    obtain ⟨η, hη, hη'⟩ := nearPointRankComparison_holds p _ z'.G.io _ _ _ M'.T _ _ ((L.map z.G.io).map s.φ) z'.G.io_norm hL' hT
      hS0' _ hm
    filter_upwards [hC0 _ hm hsm, st_small_atEveryPrime (sc_up_atEveryPrime s) hη, hy _ hm] with N h1 h2 ⟨y1, d1, c1, hc1⟩
    exact cl_pt_atEveryPrime hCu hI (s.scale N) hm (min_le_left _ _) hs (cl_sc_atEveryPrime s N h1) hL1 (hL2 (s.pt N)) hL hr hE0 hx0 h00 h01
      (hη' (s.pt N).β (hC X M' (s.pt N)).2.2.1 fun i => et_diff_atEveryPrime (sc_up_atEveryPrime (s.scale N)) hη.le h2 _) c0 c1 d1 hc0 hc1
  refine ⟨⟨μ0, hμ0, hsep _ hs0⟩, ⟨C, main⟩, fun hlev => ?_⟩
  obtain ⟨XX, hX⟩ := (hC X M z).2.2.2.1
  have h1 : ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ x ∈ XX, ∃ i j, μ < ‖z.eta x i j‖ := by
    refine (eventually_all_finset XX).mpr fun x hx => ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hlev x (hX.1 x hx))
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (norm_pos_iff.mpr hj))] with μ hμ
    exact ⟨i, j, hμ⟩
  obtain ⟨μ, ⟨g1, g2⟩, g3⟩ := ((h1.and (st_sep_atEveryPrime hU z.up s.k)).and self_mem_nhdsWithin).exists
  filter_upwards [main μ g3 (hsep μ g2)] with N hN x' hx' h0
  obtain ⟨κ, b1, -⟩ := hN.2.2.2.1 x' hx'
  obtain ⟨x, hx, he⟩ := hX.2.2 κ b1.1
  obtain ⟨i, j, hij⟩ := g1 x hx
  have := (hN.2.2.2.2.2 x' x hx' ⟨κ, b1, et_symm_atEveryPrime z.up he⟩).1 i j
  rw [h0] at this
  simp only [StepAtEveryPrime.πC, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_sub, norm_neg,
    (s.scale N).φ_norm] at this
  exact absurd hij (not_lt.mpr this)

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Clusters₂
