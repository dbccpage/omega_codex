import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.DegeneratePlaneSplitting.ConstantFamilies
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.DegeneratePlaneSplitting.FamiliesToSplitting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.RestrictionLogarithm

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.DegeneratePlaneSplitting
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.ClosedSurfaceClasses.PlaneSplitting AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules Matrix
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.ConstantClassPlane (wg Src)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Up.L0.Ctx p} {M : Up.L0.Mod X} {z : Up.L0.Pt M} (s : Src z)

theorem form_coords_eq_point_coords (j : Fin (M.d + 1)) : (fun i => s.c j (Pi.single i 1)) = z.c j := by
  funext i
  rw [← W71.Sn.toV_single_one₂, s.c_eq, form, Finset.sum_eq_single i (fun l _ hl => by simp [hl]) (by simp)]
  simp

theorem restrict_logForm_eq_zero_of_degenerate (hγ : s.γ = 0) : restrictToPlane s (OpenSubgroupModule.lg p M.lam) = 0 := by
  have h0 : ∑ j, s.G.io (M.lam j) * s.β (Pi.single j 1) = 0 := by
    simp only [Src.β, beta, W71.Sn.toV_single_one₂, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    have := congrArg (fun t => s.G.θ (Fin.castAdd M.e k) * s.G.io t) (s.gal.2.2.2.2.1.1 k)
    simp only [map_sum, map_mul, map_zero, mul_zero, Finset.mul_sum] at this
    exact (Finset.sum_congr rfl fun _ _ => by ring).trans this
  rw [restrictToPlane, OpenSubgroupModule.lg, leafRestriction_sum_log, Fin.sum_univ_two]
  show MvPowerSeries.C (∑ j, s.G.io (M.lam j) * s.β (Pi.single j 1)) * _ +
    MvPowerSeries.C (∑ j, s.G.io (M.lam j) * s.γ (Pi.single j 1)) * _ = 0
  rw [h0, hγ]
  simp

theorem graded_matrix_on_line_modulo_cusp (hD : Dat_Cut p) (hL : GaussLineGradedMatrixExists p) {g : ℕ} {α β : Fin g → M.V} {y : Fin 1 → M.V}
    (hM : AbsoluteGrothendieck.CuspedSurfaceGroupWeights.MarkSys p α β y) (hC : AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x M.V y) :
    ∃ T', Grd s.G.FF s.β (M.T.map (onS s.G.io s.β)) (fun i => onS s.G.io s.β (zA p (th p (s.δ i))) - 1)
      (Submodule.span (PowerSeries s.G.CC) {fun i => onS s.G.io s.β (zA p (M.D (y 0) i))}) T' := by
  obtain ⟨n, act', N, -, -, -, hI, -, hw, -⟩ := hD X M s.act s.c s.up s.U s.pair s.fox
    ⟨s.ht, s.H0, s.H1, s.n1, s.c', s.gal, s.sen⟩ g 1 α β y hM hC
  simp only [form_coords_eq_point_coords] at hw
  have hk : ∀ k : {k : Fin (M.d + 1 + M.e) // Fin.append z.c (0 : Fin M.e → Fin M.h → ℂ_[p]) k ≠ 0},
      ∃ j, k.1 = Fin.castAdd M.e j := by
    rintro ⟨k, hk⟩
    induction k using Fin.addCases with
    | left j => exact ⟨j, rfl⟩
    | right j => simp at hk
  choose u hu using hk
  obtain ⟨T', hT⟩ := hL _ _ _ _ _ _ _ _ _ _ _ hI _ s.G (Fin.append z.c (0 : Fin M.e → Fin M.h → ℂ_[p])) s.β 1
    (fun e => z.c_ind.ne_zero 0 (by simpa using congrFun e (Fin.castAdd M.e 0)))
    (fun k => by
      induction k using Fin.addCases with
      | left j => simpa using hw j
      | right j =>
        obtain ⟨H, a1, a2, -⟩ := hw 0
        exact ⟨H, a1, a2, fun σ _ a => by
          have e : ∀ b, form (0 : Fin M.h → ℂ_[p]) b = 0 := fun b => by simp [form]
          have e' : (σ : MultiplicativeFormalGroupLeaf₂.Gal.padicAbsGaloisGroup p) • (0 : ℂ_[p]) = 0 := smul_zero _
          rw [Fin.append_right, Pi.zero_apply, e, e, e', mul_zero]⟩)
    (by
      convert z.c_ind.comp u fun k l e => Subtype.ext (by rw [hu, hu, e]) using 1
      funext k
      simp [hu k])
    (by
      funext a
      simp [Src.β, beta, Fin.sum_univ_add, s.c_eq, form]) ⟨0, fun i => by simp⟩
  refine ⟨T', ?_⟩
  have e : TransportRankOne.res p s.G.io s.β 1 = onS s.G.io s.β := by
    funext f
    rw [TransportRankOne.res, shift_one_eq_id, id]
  have e1 : dL s.G.io s.β 1 s.δ = fun i => onS s.G.io s.β (zA p (th p (s.δ i))) - 1 := by
    funext i
    rw [dL, e, iA_eq_zA]
  have e2 : cL s.G.io s.β 1 (fun k => M.D (y k)) =
      Submodule.span (PowerSeries s.G.CC) {fun i => onS s.G.io s.β (zA p (M.D (y 0) i))} := by
    rw [cL, Set.range_unique]
    congr 2
    funext i
    rw [cuspVectorOnLine, e, iA_eq_zA]
    rfl
  rw [← e1, ← e2, ← e]
  exact hT

theorem degeneratePlaneFamiliesExist_of (hD : Dat_Cut p) (hL : GaussLineGradedMatrixExists p) : DegeneratePlaneFamiliesExist p := by
  intro X M z s H b hO g α β y cu hM hC _ _ _ hγ r hG _ x
  have hl := plane_forms_linear s b
  have h1 : bt s 1 = 0 := hγ
  obtain ⟨T', hT⟩ := graded_matrix_on_line_modulo_cusp s hD hL hM hC
  obtain ⟨⟨j, hj, -⟩, -, hr, -⟩ := hO
  have hφ : ∀ f, onS s.G.io s.β f = (ConstantClassPlane.restrictYZero.comp j) f := fun f => by rw [RingHom.comp_apply, hj, hr]
  obtain ⟨XX, x1, x2, hF⟩ := eigenvector_family_firstVariableInclusion (β := bt s) (beta_add_of_lin s.G.io hl) h1 hT
    (fun k l i => onS s.G.io s.β (zA p (kos p s.δ k l i))) (fun k l => ⟨fun i =>
      ((b.hFun s.G.CC s.G.io M.h s.β s.G.io_norm b.β_lin).2.2.2.2.2.2.2.2.2 _ (zA_mem_H _)).1, by
        have e : (fun i => th p (s.δ i) - 1) ⬝ᵥ kos p s.δ k l = 0 := by
          simp only [kos, dotProduct_sub, dotProduct_smul, dotProduct_single, smul_eq_mul]; ring
        have := congrArg (fun t => (ConstantClassPlane.restrictYZero.comp j) (zA p t)) e
        simpa only [hφ, dotProduct, map_sum, map_mul, map_sub, map_one, map_zero] using this⟩) x
  refine ⟨XX, x1, x2, fun n => ?_⟩
  have hJ : ∀ f, firstVariableInclusion (onS s.G.io s.β f) = restrictToPlane s f := fun f => firstVariableInclusion_restriction (β := bt s) h1 f
  have := hF _ fun i => (hG n i).1
  simp only [map_sub, map_one, hJ] at this
  have eT : (M.T.map (onS s.G.io s.β)).map firstVariableInclusion = M.T.map (restrictToPlane s) + Matrix.diagonal fun _ => restrictToPlane s (OpenSubgroupModule.lg p M.lam) := by
    rw [restrict_logForm_eq_zero_of_degenerate s hγ]
    ext1 i j
    simp [hJ]
  have ed : ∀ a, restrictToPlane s (zA p (th p a)) = br (bt s) a := onL_th _ _ hl
  simpa only [eT, ed] using this

theorem splittingWithClassBound_of_degenerate (hD : Dat_Cut p) (hL : GaussLineGradedMatrixExists p) (hB : Bd_Cut p) (X : Up.L0.Ctx p) (M : Up.L0.Mod X)
    (z : Up.L0.Pt M) (s : Src z) (H : Subgroup s.Γ) (b : s.IsPlaneBase H) (hO : s.OnP) (g : ℕ) (α β : Fin g → M.V)
    (y : Fin 1 → M.V) (cu : Fin M.R → ConstantClassPlane.IteratedPowerSeries s.G.CC) (hM : AbsoluteGrothendieck.CuspedSurfaceGroupWeights.MarkSys p α β y)
    (hC : AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x M.V y) (hcu : cu = fun r : Fin M.R => s.iwasawaToPlane (M.D (y 0) r))
    (hTh : ConstantClassPlane.ThP s.T cu = cu) (hγ : s.γ = 0) (x : s.G.CC) : splittingWithClassBound s H b cu x :=
  splittingWithClassBound_of_families s hB b hcu hTh (degeneratePlaneFamiliesExist_of hD hL X M z s H b hO g α β y cu hM hC hcu hTh (Or.inl hγ) hγ) x

theorem planeSplitting_of_data_line_bound_mid (hD : Dat_Cut p) (hL : GaussLineGradedMatrixExists p) (hB : Bd_Cut p) (h1 : NondegeneratePlaneFamiliesExist p) : Up.ConstantClassPlane.PlaneSplittingModCuspVector p :=
  plane_splitting_of_families_exist hB (degeneratePlaneFamiliesExist_of hD hL) h1

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.DegeneratePlaneSplitting
