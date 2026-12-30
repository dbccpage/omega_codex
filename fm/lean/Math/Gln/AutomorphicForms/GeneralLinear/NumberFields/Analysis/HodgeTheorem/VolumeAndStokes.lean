import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.KahlerCharts

open Filter MeasureTheory ComplexConjugate Set Arakelov.Hodge Arakelov.Hodge.Ext Topology
open Complex (I)
open scoped ContDiff InnerProductSpace

noncomputable section
namespace GeneralLinearForms.KahlerHodge.VolumeStokes
variable {n : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] {M : Kahler n X}

theorem piece (O : M.Ops) {χ : X → ℝ} (c : Continuous χ) (p : ∀ x, 0 ≤ χ x) {o} (h : tsupport χ ⊆ (M.chart o).y.source) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ ∀ f : X → ℂ, Continuous f → ∫ x, f x ∂μ = ChartIntegral M o fun x => χ x • f x := by
  have i := dens_int O c h
  have m := (M.chart o).y.open_target.measurableSet
  have := isFiniteMeasure_withDensity_ofReal i.hasFiniteIntegral
  refine ⟨.map (M.chart o).y.symm (((lebesgueMeasureCoordinates n).restrict (M.chart o).y.target).withDensity fun t => .ofReal (((M.chart o).B t).det • χ ((M.chart o).y.symm t))),
    inferInstance, fun f hf => ?_⟩
  rw [integral_map (((M.chart o).y.continuousOn_symm.aemeasurable m).mono_ac (withDensity_absolutelyContinuous _ _)) hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ i.aemeasurable.ennreal_ofReal (by simp)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  beta_reduce
  rw [ENNReal.toReal_ofReal (smul_nonneg ((O.density o).2 t).le (p _)), smul_assoc]

theorem exists_chart (L : M.Local) (O : M.Ops) : ∃ μ : Measure X, IsFiniteMeasure μ ∧
    ∀ (o) (f : X → ℂ), Continuous f → tsupport f ⊆ (M.chart o).y.source → ∫ x, f x ∂μ = ChartIntegral M o f := by
  obtain ⟨s, χ, hχ, one⟩ := L.unity (fun x => (M.chart x).y.source) fun x => (M.chart x).y.open_source.mem_nhds (M.mem x)
  have c (o : s) : Continuous fun x => χ o x ^ 2 := (Complex.continuous_re.comp (L.cont (hχ o o.2).1)).pow 2
  have t (o : s) : tsupport (fun x => χ o x ^ 2) ⊆ (M.chart o).y.source := by
    simpa only [sq] using tsupport_mul_subset_left.trans (hχ o o.2).2
  choose μ fin e using fun o : s => piece O (c o) (fun _ => sq_nonneg _) (t o)
  refine ⟨∑ o, μ o, inferInstance, fun o f hf h => ?_⟩
  rw [integral_finsetSum_measure fun o _ => hf.integrable_of_hasCompactSupport (.of_compactSpace _)]
  have u (o' : s) : tsupport (fun x => χ o' x ^ 2 • f x) ⊆ (M.chart o).y.source := (tsupport_smul_subset_right _ _).trans h
  rw [Finset.sum_congr rfl fun o' _ => (e o' f hf).trans (Ic_eq_of_chart_change L O ((tsupport_smul_subset_left _ _).trans (t o')) (u o'))]
  unfold ChartIntegral
  rw [← integral_finsetSum _ fun (o' : s) _ => dens_int O (f := fun x => χ o' x ^ 2 • f x) ((c o').smul hf) (u o')]
  congr 1; ext t
  rw [← Finset.smul_sum, ← Finset.sum_smul, Finset.sum_coe_sort s fun o' => χ o' _ ^ 2, one, one_smul]

theorem flat {α : E n → Ext (E n)} (h : ContDiff ℝ ∞ α) (c : HasCompactSupport α) : ∫ t, top (d α t) ∂lebesgueMeasureCoordinates n = 0 := by
  let l (i) : Ext (E n) →L[ℝ] ℂ := (ipL (om n ^ n) ∘ₗ .mulLeft ℂ (ι (coord (E n) i))).toContinuousLinearMap.restrictScalars ℝ
  have s (i) : ContDiff ℝ ∞ (l i ∘ α) := (l i).contDiff.comp h
  have k (i) : HasCompactSupport (l i ∘ α) := c.comp_left (map_zero _)
  have j (i v) : Integrable (fun t => fderiv ℝ (l i ∘ α) t v) (lebesgueMeasureCoordinates n) :=
    (((s i).continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport ((k i).fderiv_apply ℝ v)
  have e (t) : top (d α t) = ∑ i, fderiv ℝ (l i ∘ α) t (Module.finBasis ℝ (E n) i) := by
    refine (map_sum (ipL (om n ^ n)) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [((l i).hasFDerivAt.comp t h.contDiffAt.diff.hasFDerivAt).fderiv]; rfl
  simp only [e]
  rw [integral_finsetSum _ fun i _ => j i _]
  refine Finset.sum_eq_zero fun i _ => ?_
  simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := lebesgueMeasureCoordinates n) (f := fun _ => (1 : ℂ)) (g := l i ∘ α) (v := Module.finBasis ℝ (E n) i)
    (by simp) (by simpa using j i _) (by simpa using! (s i).continuous.integrable_of_hasCompactSupport (k i)) (fun _ _ => differentiableAt_const _)
    fun _ _ => (s i).contDiffAt.diff

theorem top_cont (L : M.Local) (O : M.Ops) (a : M.Ω) : Continuous fun x => top (a.1 x) := by
  simpa [M.k_eq] using! L.cont (O.innerProductMem (M.k ^ n) a)

theorem top_loc (T : St_top n) (a : M.Ω) {o t} (ht : t ∈ (M.chart o).y.target) :
    ((M.chart o).B t).det • top ((M.D a).1 ((M.chart o).y.symm t)) = top (d ((M.chart o).loc a.1) t) := by
  rw [← M.d_eq o a ht, Chart.loc, T.top_map, Complex.real_smul]

theorem top_zero : top (0 : Ext (E n)) = 0 := map_zero (ipL _)

theorem stokes_loc (T : St_top n) (O : M.Ops) (a : M.Ω) {o K} (hK : IsClosed K) (h : K ⊆ (M.chart o).y.source) (z : ∀ x ∉ K, a.1 x = 0) :
    tsupport (fun x => top ((M.D a).1 x)) ⊆ K ∧ ChartIntegral M o (fun x => top ((M.D a).1 x)) = 0 := by
  constructor
  · refine closure_minimal (fun x hx => by_contra fun k => hx ?_) hK
    have := top_loc T a ((M.chart x).y.map_source (M.mem x))
    rw [d_congr (β := fun _ => 0), d_const, top_zero, (M.chart x).y.left_inv (M.mem x)] at this
    · exact (smul_eq_zero.1 this).resolve_left ((O.density x).2 _).ne'
    · filter_upwards [((M.chart x).y.tendsto_symm (M.mem x)).eventually (hK.isOpen_compl.mem_nhds k)] with t ht
      simp [Chart.loc, z _ ht]
  · obtain ⟨s, c, u⟩ := contDiff_extension_by_zero (M.chart o).y hK h (M.smooth o a) fun t _ ht => by simp [Chart.loc, z _ ht]
    rw [← flat s c, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (M.chart o).y.target)]
    · refine setIntegral_congr_fun (M.chart o).y.open_target.measurableSet fun t ht => (top_loc T a ht).trans ?_
      exact congrArg top (d_congr (mem_of_superset ((M.chart o).y.open_target.mem_nhds ht) fun u hu => (indicator_of_mem hu _).symm))
    · intro t ht
      rw [d_congr (β := fun _ => 0), d_const, top_zero]
      exact notMem_tsupport_iff_eventuallyEq.1 fun k => by obtain ⟨x, hx, rfl⟩ := u k; exact ht ((M.chart o).y.map_source (h hx))

end VolumeStokes
open VolumeStokes

theorem s_volume : St_volume := fun n X _ _ _ _ _ M _ T L O => by
  obtain ⟨μ, fin, ch⟩ := exists_chart L O
  refine ⟨μ, fin, ⟨fun U hU ⟨x, hx⟩ z => ?_⟩, ch, fun a => ?_⟩
  · obtain ⟨θ, a, b, p, c⟩ := bump L isClosed_singleton (hU.inter (M.chart x).y.open_source) (singleton_subset_iff.2 ⟨hx, M.mem x⟩)
    have k : Continuous θ := Complex.continuous_re.comp (L.cont a)
    have b' := b.trans inter_subset_right
    have e := ch x _ (L.cont a) (by rwa [tsupport_ofReal])
    have m := (M.chart x).y.map_source (M.mem x)
    have := (dens O k b').1.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := lebesgueMeasureCoordinates n) (x := (M.chart x).y x) (dens O k b').2
      (fun t => indicator_nonneg (fun t _ => smul_nonneg ((O.density x).2 t).le (p _)) _)
      (by simpa [m, M.mem x, (c x rfl).self_of_nhds] using ((O.density x).2 _).ne')
    rw [integral_indicator (M.chart x).y.open_target.measurableSet] at this
    rw [integral_eq_zero_of_ae (measure_mono_null (fun y hy => (b (subset_closure (by simpa using hy))).1) z)] at e
    refine this.ne (Complex.ofReal_injective ?_)
    rw [← integral_complex_ofReal]
    simpa [ChartIntegral] using e
  · obtain ⟨s, χ, hχ, one⟩ := L.unity (fun x => (M.chart x).y.source) fun x => (M.chart x).y.open_source.mem_nhds (M.mem x)
    let b (o : s) : M.Ω := ⟨_, (hχ o o.2).1⟩ * (⟨_, (hχ o o.2).1⟩ * a)
    have hb (o x) : (b o).1 x = ((χ o x ^ 2 : ℝ) : ℂ) • a.1 x := by simp [b, sq, smul_smul, -Complex.coe_smul]
    have e : a = ∑ o, b o := by
      ext x
      simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, hb]
      rw [← Finset.sum_smul, ← Complex.ofReal_sum, Finset.sum_coe_sort s fun o' => χ o' _ ^ 2, one]; simp
    have e' (x) : top ((M.D a).1 x) = ∑ o, top ((M.D (b o)).1 x) := by
      conv_lhs => rw [e]
      simp only [map_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
      exact map_sum (ipL _) _ _
    simp only [e']
    rw [integral_finsetSum _ fun o _ => (top_cont L O _).integrable_of_hasCompactSupport (.of_compactSpace _)]
    refine Finset.sum_eq_zero fun o _ => ?_
    obtain ⟨u, v⟩ := stokes_loc T O (b o) isClosed_closure (hχ o o.2).2 fun x hx => by simp [hb, image_eq_zero_of_notMem_tsupport hx]
    rw [ch o _ (top_cont L O _) (u.trans (hχ o o.2).2), v]

end GeneralLinearForms.KahlerHodge
