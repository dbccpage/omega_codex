import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasXi.Part01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasXi.Part02

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.Z
open Polynomial Filter Topology PadicSections.GrothendieckTeichmullerTheory.X

theorem hom_loop_eq_one_of_circle_eq_one (ta : T.PathGroupTopologyFacts) {W H : Type} [TopologicalSpace W] [Group H] (k : PathGroupoidUniversalGroup W →* H) (t0 : ℂ)
    {r ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 r) (e : C({v : ℂ × ℂ // ‖v.1 - t0‖ < r ∧ ‖v.2‖ ∈ Set.Ioo 0 r}, W))
    (hk : ∀ u (γ : Path u u), (∀ s : unitInterval, (γ s).1 = (t0, ρ * unitCirclePoint₂ s)) → k (umap e (discretePathClass γ)) = 1)
    (u) (γ : Path u u) : k (umap e (discretePathClass γ)) = 1 := by
  have hr : 0 < r := hρ.1.trans hρ.2
  let c : ℂ → Prop := fun w => ‖w‖ ∈ Set.Ioo 0 r
  let i : C(Subtype c, {v : ℂ × ℂ // ‖v.1 - t0‖ < r ∧ ‖v.2‖ ∈ Set.Ioo 0 r}) :=
    ⟨fun w => ⟨(t0, w.1), by simpa using hr, w.2⟩, by fun_prop⟩
  let π : C({v : ℂ × ℂ // ‖v.1 - t0‖ < r ∧ ‖v.2‖ ∈ Set.Ioo 0 r}, Subtype c) :=
    ⟨fun v => ⟨v.1.2, v.2.2⟩, by fun_prop⟩
  let F : ((e.comp i).comp π).Homotopy e :=
    { toFun := fun x => e ⟨(t0 + ((x.1 : ℝ) : ℂ) * (x.2.1.1 - t0), x.2.1.2), by
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg x.1.2.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) x.1.2.2).trans_lt x.2.2.1, x.2.2.2⟩
      continuous_toFun := e.continuous.comp (by fun_prop)
      map_zero_left := fun x => congrArg e (Subtype.ext (by simp [i, π]))
      map_one_left := fun x => congrArg e (Subtype.ext (by simp)) }
  have h1 := (ta.homotopy_holds _ _ _ _ F u u).1 _ ⟨γ, rfl⟩
  have nρ : ∀ s : ℝ, c (ρ * unitCirclePoint₂ s) := fun s => by
    change ‖_‖ ∈ _
    rwa [norm_mul, xa_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ.1.le]
  let o : Subtype c := ⟨ρ * unitCirclePoint₂ 0, nρ 0⟩
  let δ : Path o o := ⟨⟨fun s => ⟨ρ * unitCirclePoint₂ s, nρ s⟩, by unfold unitCirclePoint₂; fun_prop⟩, rfl,
    Subtype.ext (by simp [o, unitCirclePoint_apply_zero, unitCirclePoint_apply_one])⟩
  have hu : u.1.2 ≠ 0 := norm_pos_iff.1 u.2.2.1
  have na : ∀ s : unitInterval, c (Complex.exp (((1 - s : ℝ) : ℂ) * (Real.log ρ : ℝ) +
      ((s : ℝ) : ℂ) * Complex.log u.1.2)) := fun s => by
    refine ⟨norm_pos_iff.2 (Complex.exp_ne_zero _), ?_⟩
    rw [Complex.norm_exp, ← Real.lt_log_iff_exp_lt hr, Complex.add_re, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, Complex.ofReal_re, Complex.log_re]
    exact convex_Iio (Real.log r) (Real.log_lt_log hρ.1 hρ.2) (Real.log_lt_log u.2.2.1 u.2.2.2)
      (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel _ _)
  let a : Path o (π u) := ⟨⟨fun s => ⟨_, na s⟩, by fun_prop⟩, Subtype.ext (by
      simp [o, unitCirclePoint_apply_zero, ← Complex.ofReal_exp, Real.exp_log hρ.1]),
    Subtype.ext (by simp [π, Complex.exp_log hu])⟩
  obtain ⟨m, hm⟩ := ta.hRing1 c 0 (Set.Ioo 0 r) Set.ordConnected_Ioo (by simp) (fun w h => by rwa [sub_zero] at h)
    o δ ((a.trans (γ.map π.continuous)).trans a.symm)
    (fun s => by change (ρ : ℂ) * unitCirclePoint₂ s = _; simp [o, unitCirclePoint₂, mul_comm])
    (fun s => by rw [sub_zero]; exact ((a.trans (γ.map π.continuous)).trans a.symm s).2)
  rw [ucls_path_trans, ucls_path_trans, discretePathClass_symm_eq_inv₂] at hm
  have h2 : k (umap (e.comp i) (discretePathClass δ)) = 1 := by
    rw [← hk _ (δ.map i.continuous) fun s => rfl, discretePathMap_discretePathClass_eq_map, discretePathMap_discretePathClass_eq_map]; rfl
  have h3 := congrArg (fun x => k (umap (e.comp i) x)) hm
  simp only [map_mul, map_inv, map_zpow, h2, one_zpow, inv_mul_eq_one, right_eq_mul] at h3
  have h4 : k (umap ((e.comp i).comp π) (discretePathClass γ)) = 1 := by
    rw [← h3, discretePathMap_discretePathClass_eq_map, discretePathMap_discretePathClass_eq_map]; rfl
  have h5 := congrArg k h1
  rw [map_mul, map_mul, h4, mul_one] at h5
  exact mul_eq_right.1 h5

theorem exists_nhds_Kil_of_vertical_circle (ta : T.PathGroupTopologyFacts) {H : Type} [Group H] {U : Set (ℂ × ℂ)} {W : Set U} (k : PathGroupoidUniversalGroup W →* H)
    (z : U) (c : ℂ → ℂ) {r ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 r) (cc : ∀ u ∈ U, ContinuousAt c u.1)
    (c0 : c z.1.1 = z.1.2) (hne : ∀ u : W, u.1.1.2 - c u.1.1.1 ≠ 0)
    (h1 : ∀ v : ℂ × ℂ, ‖v.1 - z.1.1‖ < r ∧ ‖v.2‖ ∈ Set.Ioo 0 r → (v.1, c v.1 + v.2) ∈ U)
    (h2 : ∀ v hv, ⟨_, h1 v hv⟩ ∈ W) (hk : ∀ (w : W) (γ : Path w w),
      (∀ s, (γ s).1.1 = (z.1.1, z.1.2 + ρ * unitCirclePoint₂ s)) → k (discretePathClass γ) = 1) :
    ∃ V ∈ 𝓝 z, T.KillsLoopsIn k (Subtype.val ⁻¹' V) := by
  have hr : 0 < r := hρ.1.trans hρ.2
  have c1 : Continuous fun v : {v : ℂ × ℂ // ‖v.1 - z.1.1‖ < r ∧ ‖v.2‖ ∈ Set.Ioo 0 r} => c v.1.1 :=
    continuous_iff_continuousAt.2 fun v => ContinuousAt.comp_of_eq (cc _ (h1 _ v.2))
      (continuous_fst.comp continuous_subtype_val).continuousAt rfl
  let e : C({v : ℂ × ℂ // ‖v.1 - z.1.1‖ < r ∧ ‖v.2‖ ∈ Set.Ioo 0 r}, W) :=
    ⟨fun v => ⟨⟨_, h1 _ v.2⟩, h2 _ v.2⟩, (((continuous_fst.comp continuous_subtype_val).prodMk
      (c1.add (continuous_snd.comp continuous_subtype_val))).subtype_mk _).subtype_mk _⟩
  have cU : Continuous fun u : U => u.1.2 - c u.1.1 := (continuous_snd.comp continuous_subtype_val).sub
    (continuous_iff_continuousAt.2 fun u => ContinuousAt.comp_of_eq (cc _ u.2)
      (continuous_fst.comp continuous_subtype_val).continuousAt rfl)
  refine ⟨{u | ‖u.1.1 - z.1.1‖ < r ∧ ‖u.1.2 - c u.1.1‖ < r}, IsOpen.mem_nhds
    (IsOpen.and (isOpen_lt (by fun_prop) continuous_const) (isOpen_lt cU.norm continuous_const))
    ⟨by simpa using hr, by simpa [c0] using hr⟩, fun x γ hγ => ?_⟩
  let g : unitInterval → {v : ℂ × ℂ // ‖v.1 - z.1.1‖ < r ∧ ‖v.2‖ ∈ Set.Ioo 0 r} := fun s =>
    ⟨((γ s).1.1.1, (γ s).1.1.2 - c (γ s).1.1.1), (hγ ⟨s, rfl⟩).1, norm_pos_iff.2 (hne _), (hγ ⟨s, rfl⟩).2⟩
  have cg : Continuous g := (Continuous.prodMk (by fun_prop)
      (cU.comp (continuous_subtype_val.comp γ.continuous))).subtype_mk _
  let δ : Path (g 0) (g 0) := ⟨⟨g, cg⟩, rfl, Subtype.ext (by simp [g])⟩
  rw [← discretePathMap_discretePathClass_of_apply_eq e δ γ fun s => Subtype.ext (Subtype.ext (Prod.ext rfl (add_sub_cancel _ _)))]
  refine hom_loop_eq_one_of_circle_eq_one ta k _ hρ e (fun u η h => ?_) _ δ
  rw [discretePathMap_discretePathClass_eq_map]
  refine hk _ _ fun s => ?_
  change ((η s).1.1, c (η s).1.1 + (η s).1.2) = _
  rw [h, c0]

theorem xiClauseOne_holds : xiClauseOne := by
  intro tl J H _ _ U α β W k hU hα hW h1 hk
  classical
  have ta := tl.lib.ta
  have := Fintype.ofFinite J
  let F : J → ℂ × ℂ → ℂ := fun j z => (α j).eval z.1 * z.2 + (β j).eval z.1
  have cF : ∀ j, Continuous (F j) := fun j => by fun_prop
  refine ta.hFillExt U H W k ?_ fun z => ?_
  · have := (ta.hThin _ U hU).2 (fun z => ∏ j, F j z) (fun z _ => Finset.analyticAt_fun_prod _ fun j _ =>
      ((((α j).differentiable.analyticAt _).comp analyticAt_fst).mul analyticAt_snd).add
        (((β j).differentiable.analyticAt _).comp analyticAt_fst)) fun z hz => ?_
    · convert this using 1
      ext z; simp [hW, Finset.prod_ne_zero_iff, F]
    · have ht : Tendsto (fun q : ℂ => (z.1, q)) (𝓝[≠] z.2) (𝓝 z) :=
        (Continuous.tendsto' (by fun_prop) _ _ rfl).mono_left nhdsWithin_le_nhds
      refine ht.frequently (Eventually.frequently ?_)
      simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, true_imp_iff, eventually_all]
      intro j
      by_cases h : F j z = 0
      · filter_upwards [self_mem_nhdsWithin] with q hq e
        apply hq
        have : (α j).eval z.1 * (q - z.2) = 0 := by simp only [F] at h e; linear_combination e - h
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (hα z hz j))
      · exact ht.eventually ((cF j).continuousAt.eventually_ne h)
  by_cases hz : z ∈ W
  · have : ∀ᶠ v in 𝓝 z.1, v ∈ U ∧ ∀ j, F j v ≠ 0 := (hU.eventually_mem z.2).and
      (eventually_all.2 fun j => (cF j).continuousAt.eventually_ne ((hW z).1 hz j))
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 this
    refine ⟨Subtype.val ⁻¹' Metric.ball z.1 r, continuous_subtype_val.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds _ hr), fun x γ hγ => ?_⟩
    have := (convex_ball z.1 r).contractibleSpace ⟨_, Metric.mem_ball_self hr⟩
    let e : C(Metric.ball z.1 r, W) := ⟨fun v => ⟨⟨v.1, (hb _ v.2).1⟩, (hW _).2 (hb _ v.2).2⟩, by fun_prop⟩
    let δ : Path (⟨x.1.1, hγ ⟨0, γ.source⟩⟩ : Metric.ball z.1 r) ⟨x.1.1, hγ ⟨0, γ.source⟩⟩ :=
      ⟨⟨fun s => ⟨(γ s).1.1, hγ ⟨s, rfl⟩⟩, by fun_prop⟩, by simp, by simp⟩
    rw [← discretePathMap_discretePathClass_of_apply_eq e δ γ fun _ => rfl, discretePathClass_loop_eq_one_of_simplyConnected, map_one, map_one]
  obtain ⟨j, hj⟩ := not_forall.1 (mt (hW z).2 hz)
  replace hj : F j z = 0 := not_not.1 hj
  let c : ℂ → ℂ := fun t => -(β j).eval t / (α j).eval t
  have hc : ∀ t w, (α j).eval t ≠ 0 → F j (t, c t + w) = (α j).eval t * w := fun t w h => by
    simp only [F, c]; field_simp; ring
  have cc : ∀ t, (α j).eval t ≠ 0 → ContinuousAt c t := fun t h =>
    ContinuousAt.div (by fun_prop) (by fun_prop) h
  have a0 := hα z z.2 j
  have c0 : c z.1.1 = z.1.2 := by
    have := hc z.1.1 (z.1.2 - c z.1.1) a0
    rw [add_sub_cancel] at this
    exact (sub_eq_zero.1 ((mul_eq_zero.1 (this.symm.trans hj)).resolve_left a0)).symm
  have ht : Tendsto (fun v : ℂ × ℂ => (v.1, c v.1 + v.2)) (𝓝 (z.1.1, 0)) (𝓝 z.1) := by
    have : ContinuousAt (fun v : ℂ × ℂ => (v.1, c v.1 + v.2)) (z.1.1, 0) :=
      continuousAt_fst.prodMk ((ContinuousAt.comp_of_eq (cc _ a0)
        (continuousAt_fst (p := (z.1.1, (0 : ℂ)))) rfl).add continuousAt_snd)
    simpa [ContinuousAt, c0] using this
  have : ∀ᶠ v in 𝓝 z.1, v ∈ U ∧ ∀ i, i ≠ j → F i v ≠ 0 := (hU.eventually_mem z.2).and
    (eventually_all.2 fun i => eventually_all.2 fun hi =>
      (cF i).continuousAt.eventually_ne fun h => hi (h1 z z.2 h hj))
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.1 (ht.eventually this)
  obtain ⟨ρ, hρ1, hρ2⟩ := ((hk z hz).and (Ioo_mem_nhdsGT hr)).exists
  have hb' : ∀ v : ℂ × ℂ, ‖v.1 - z.1.1‖ < r ∧ ‖v.2‖ ∈ Set.Ioo 0 r → _ := fun v hv =>
    hb (y := v) (by rw [Prod.dist_eq, dist_eq_norm, dist_zero_right]; exact max_lt hv.1 hv.2.2)
  refine exists_nhds_Kil_of_vertical_circle ta k z c hρ2 (fun u hu => cc _ (hα u hu j)) c0 (fun u h => (hW _).1 u.2 j ?_)
    (fun v hv => (hb' v hv).1) (fun v hv => (hW _).2 fun i => ?_) hρ1
  · have := hc _ (u.1.1.2 - c u.1.1.1) (hα _ u.1.2 j)
    rwa [add_sub_cancel, h, mul_zero] at this
  · by_cases hi : i = j
    · subst hi
      have := hα _ (hb' v hv).1 i
      exact (hc _ _ this).trans_ne (mul_ne_zero this (norm_pos_iff.1 hv.2.1))
    · exact (hb' v hv).2 i hi

end PadicSections.GrothendieckTeichmullerTheory.Z
