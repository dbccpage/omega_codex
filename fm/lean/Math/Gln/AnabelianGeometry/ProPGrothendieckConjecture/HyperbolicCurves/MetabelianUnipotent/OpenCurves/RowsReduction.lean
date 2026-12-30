import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.LineLemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.CompleteCurveAbove
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.WeightOneBases.WeightOneBasis
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Linear.Part01

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter AbsoluteGrothendieck ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
theorem rowsOfRankTwo_reduction (rc : RowsAtZerosFirstCase) (rf : RowsAtZerosSecondCase) : RowsOfRankTwo := by
  intro p _ X hp Q _ _ _ _ _ _ A tg rk
  obtain ⟨M, C, k, G, hJ, hI⟩ := id tg
  by_cases cs : ∃ V, A.IsCuspPlace V
  · obtain ⟨g, n, a, b, y, ⟨fr, -⟩, -⟩ := exists_mc_of_normal_of_cusp (O := ⊤) hp G hJ hI isOpen_univ cs
    generalize Fin.append (Fin.append a b) (y ∘ .succ) = x at fr
    generalize g + g + n = N at x fr
    have := rank_le_card_of_homs_determined A hp rk x (hom_eq_zero_of_isFreeProPOn fr)
    rw [Fintype.card_fin] at this
    obtain ⟨r, rfl⟩ : ∃ r, N = r + 1 := ⟨N - 1, by omega⟩
    exact rf p X hp Q A ⊤ r x (by omega) fr rfl tg
  have nc := not_exists.1 cs
  have G' : IsProPCurveGroup p ∅ k := ⟨⟨G.1.1, G.1.2.1, G.1.2.2.1, G.1.2.2.2.1, Set.finite_empty⟩, G.2.1, G.2.2.1, G.2.2.2.trans (by_contra fun n => cs (exists_cusp_of_nu_ne G hJ hI n))⟩
  have := G.1.2.2.2.1
  obtain ⟨g, gn⟩ := exists_genus_of_curve G.1
  have g2 : 2 ≤ g := by
    obtain ⟨n, l, f, -, n2, li, sp, -⟩ := u5_b (u := id) hp tg tg ⟨fun l z => ⟨z, id, fun _ _ _ => rfl⟩, ∅, Set.finite_empty, fun s _ μ κ a b l _ => ⟨(galoisActionAndLayers_holds p X hp Q A tg).2.1 _ _ _ a b ▸ rfl, rfl⟩⟩ rk
    obtain ⟨_, _, _, rfl⟩ := gn
    have hL : (M : Set X.Ω) = A.LayerFunctionSet ⊤ := Set.ext fun z => ⟨fun m s o => mem_Fx_iff_forall_apply_eq.1 (hJ ▸ o.1) z m, fun m => th_fix (X' := X) fun u => m (restrictScalarsAut₂ u) ⟨(mem_J_and_proj_eq hJ hI u).1, trivial⟩⟩
    have tL : A.t ∈ M := hL.ge fun s hs => mem_Fx_singleton_iff.1 (A.mp.ft hs.1)
    obtain ⟨d0, lw⟩ := dx_ne_zero_and_lw_iff_mem_ws hp nc hL tL
    have w := fun i => (sp _).2 (Submodule.subset_span ⟨i, rfl⟩)
    have := finiteDimensional_WS (0 : FunctionFieldAdelesRiemannRoch.Dv (Qb p) M)
    have := (LinearIndependent.of_comp (v := fun i => (⟨_, (lw ⟨f i, hL.ge (w i).1⟩).1 (w i)⟩ : FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (0 : FunctionFieldAdelesRiemannRoch.Dv (Qb p) M)))
      (M.val.toLinearMap ∘ₗ LinearMap.mulRight (Qb p) (dx (Qb p) M ⟨A.t, tL⟩)⁻¹ ∘ₗ Submodule.subtype _) (by
        exact (congrArg (fun v : Fin n → X.Ω => LinearIndependent (Qb p) v) (funext fun i => congrArg Subtype.val (mul_inv_cancel_right₀ d0 (⟨f i, hL.ge (w i).1⟩ : M)))).mpr li)).fintype_card_le_finrank
    have r := riemann_roch₂ (0 : FunctionFieldAdelesRiemannRoch.Dv (Qb p) M)
    rw [dm_WW_eq_finrank_WS, dim_riemannRoch_zero] at r
    simp [deg] at r this
    omega
  obtain ⟨Y, h, rfl, H⟩ := f2_grp hp g2 gn
  obtain ⟨φ, c, e⟩ := exists_lift_of_maxProPUnramifiedKernel_le_ker G' h H.2.1 H.2.2.2.ge
  obtain ⟨d, d1, d2, -⟩ := exists_dual_basis_homs₂ (symplectic_generators_sumElim Y)
  obtain ⟨-, -, g, a, b, hQ, s, ⟨S⟩⟩ := completeCurveAbove_exists_surface_pro_p_group hp G' g2 (fun i => d i ∘ φ) (Fintype.linearIndependent_iff.2 fun t o j => by
    obtain ⟨u, q⟩ := H.2.2.1 (Sum.elim Y.a Y.b j)
    simpa only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, e, q, show ∀ i, d i (Sum.elim Y.a Y.b j) = _ from fun i => congrFun (d2 i) j, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Pi.zero_apply] using congrFun o (k u)) fun i =>
    ⟨continuousOn_const, ((continuousOn_univ.1 (d1 i).2.1).comp c).continuousOn, rfl, fun _ _ _ _ => by simp [trivial_cocycle_map_mul (d1 i) trivial trivial]⟩
  let Z : ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := hp, pro := hQ, sf := s }
  exact rc p Z S ⊤ _ _ (symplectic_generators_sumElim Z) characteristic_top_subgroup X A tg nc rfl
end ProPGrothendieck.HyperbolicCurves
