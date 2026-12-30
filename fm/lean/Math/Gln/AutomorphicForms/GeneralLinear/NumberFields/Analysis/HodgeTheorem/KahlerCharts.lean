import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.KahlerSteps
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

open Filter MeasureTheory ComplexConjugate Set Arakelov.Hodge Arakelov.Hodge.Ext Topology
open Complex (I)
open scoped ContDiff InnerProductSpace

noncomputable section
namespace GeneralLinearForms.KahlerHodge.VolumeStokes
variable {n : ℕ}

def re (j : RealCoordinateIndex n) (v : E n) : ℝ := if j.2 then (v j.1).im else (v j.1).re

theorem co_apply (j : RealCoordinateIndex n) (v : E n) : co j v = re j v := by
  obtain ⟨k, _ | _⟩ := j <;> simp [co, re]

theorem sum_apply (t : RealCoordinateIndex n → ℝ) (k) : (∑ j, t j • bs j : E n) k = t (k, false) + t (k, true) * I := by
  simp [Fintype.sum_prod_type, bs, Finset.sum_apply, Pi.single_apply, add_comm]

def realCoordinateEquiv₂ (n : ℕ) : (RealCoordinateIndex n → ℝ) ≃L[ℝ] E n := LinearEquiv.toContinuousLinearEquiv
  { toFun t := ∑ j, t j • bs j
    invFun v j := re j v
    map_add' := by simp [add_smul, Finset.sum_add_distrib]
    map_smul' := by simp [mul_smul, Finset.smul_sum]
    left_inv t := by ext ⟨k, _ | _⟩ <;> simp only [re, sum_apply] <;> simp
    right_inv v := by ext k; simp only [re, sum_apply]; simp }

theorem realCoordinates_symm_apply (v : E n) (j) : (realCoordinateEquiv₂ n).symm v j = re j v := rfl
theorem lebesgue_eq_map_volume : lebesgueMeasureCoordinates n = .map (realCoordinateEquiv₂ n) volume := rfl
instance : (lebesgueMeasureCoordinates n).IsAddHaarMeasure := lebesgue_eq_map_volume (n := n) ▸ inferInstance

def ipL (a : Ext (E n)) : Ext (E n) →ₗ[ℂ] ℂ where
  toFun := ip a
  map_add' := by simp [ip, mul_add, Finset.sum_add_distrib]
  map_smul' := by simp [ip, Finset.mul_sum, mul_left_comm]

theorem formInner_conj_symm (a b : Ext (E n)) : conj (ip a b) = ip b a := by simp [ip, mul_comm]

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

theorem contDiff_extension_by_zero (y : OpenPartialHomeomorph X (E n)) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {k} {K : Set X} (hK : IsClosed K) (hs : K ⊆ y.source)
    {g : E n → V} (hg : ContDiffOn ℝ k g y.target) (h0 : ∀ t ∈ y.target, y.symm t ∉ K → g t = 0) :
    ContDiff ℝ k (y.target.indicator g) ∧ HasCompactSupport (y.target.indicator g) ∧ tsupport (y.target.indicator g) ⊆ y '' K := by
  have c : IsCompact (y '' K) := hK.isCompact.image_of_continuousOn (y.continuousOn.mono hs)
  have s : tsupport (y.target.indicator g) ⊆ y '' K := by
    refine closure_minimal (fun t ht => ?_) c.isClosed
    rw [support_indicator] at ht
    exact ⟨y.symm t, by_contra fun h => ht.2 (h0 t ht.1 h), y.right_inv ht.1⟩
  refine ⟨contDiff_iff_contDiffAt.2 fun t => ?_, c.of_isClosed_subset isClosed_closure s, s⟩
  by_cases h : t ∈ y.target
  · have := y.open_target.mem_nhds h
    exact (hg.contDiffAt this).congr_of_eventuallyEq (mem_of_superset this fun u hu => indicator_of_mem hu _)
  · have : t ∉ tsupport (y.target.indicator g) := fun h' => by obtain ⟨x, hx, rfl⟩ := s h'; exact h (y.map_source (hs hx))
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 this)

variable {M : Kahler n X}

theorem fn_smooth {f} (h : M.Fn f) (o) : ContDiffOn ℝ ∞ (f ∘ (M.chart o).y.symm) (M.chart o).y.target := by
  have := ((Ext.const (E := E n)).toLinearMap.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp_contDiffOn (M.smooth o ⟨_, h⟩)
  refine this.congr fun t _ => ?_
  simp [Chart.loc]

theorem fn_mul {f g} (h : M.Fn f) (k : M.Fn g) : M.Fn fun x => f x * g x := by
  have := M.Ω.mul_mem h k
  unfold Kahler.Fn; convert this using 1; ext x; simp [smul_smul, mul_comm]

theorem fn_const (c : ℂ) : M.Fn fun _ => c := M.Ω.smul_mem M.Ω.one_mem c

theorem fn_sub {f g} (h : M.Fn f) (k : M.Fn g) : M.Fn fun x => f x - g x := by
  have := M.Ω.sub_mem h k
  unfold Kahler.Fn; convert this using 1; ext x; simp [sub_smul]

theorem fn_sum {κ : Type} (s : Finset κ) {f : κ → X → ℂ} (h : ∀ i ∈ s, M.Fn (f i)) : M.Fn fun x => ∑ i ∈ s, f i x := by
  have := M.Ω.sum_mem h
  unfold Kahler.Fn; convert this using 1; ext x; simp [Finset.sum_smul]

theorem fn_cut {θ : X → ℂ} (h : M.Fn θ) {o} (hs : tsupport θ ⊆ (M.chart o).y.source) {g : E n → ℂ} (hg : ContDiffOn ℝ ∞ g (M.chart o).y.target) :
    M.Fn fun x => θ x * g ((M.chart o).y x) := by
  obtain ⟨a, b, c⟩ := contDiff_extension_by_zero (M.chart o).y isClosed_closure hs ((fn_smooth h o).mul hg)
    fun t _ ht => by simp [image_eq_zero_of_notMem_tsupport ht]
  have := M.extend o _ a b (c.trans (by rintro _ ⟨x, hx, rfl⟩; exact (M.chart o).y.map_source (hs hx)))
  unfold Kahler.Fn; convert this using 1; ext x; congr 1
  by_cases hx : x ∈ (M.chart o).y.source
  · simp [hx, (M.chart o).y.map_source hx]
  · simp [hx, image_eq_zero_of_notMem_tsupport fun h => hx (hs h)]

theorem tsupport_ofReal (θ : X → ℝ) : tsupport (fun x => (θ x : ℂ)) = tsupport θ := by
  simp only [tsupport]; congr 1; ext; simp

theorem bump (L : M.Local) {K U : Set X} (hK : IsClosed K) (hU : IsOpen U) (h : K ⊆ U) :
    ∃ θ : X → ℝ, M.Fn (θ ·) ∧ tsupport θ ⊆ U ∧ (∀ x, 0 ≤ θ x) ∧ ∀ x ∈ K, ∀ᶠ z in 𝓝 x, θ z = 1 := by
  classical
  obtain ⟨K', c, i, s⟩ := exists_compact_between hK.isCompact hU h
  obtain ⟨t, χ, hχ, one⟩ := L.unity (fun x => if x ∈ K' then U else K'ᶜ) fun x => by
    split_ifs with hx
    exacts [hU.mem_nhds (s hx), c.isClosed.isOpen_compl.mem_nhds hx]
  refine ⟨fun x => ∑ o ∈ t.filter (· ∈ K'), χ o x ^ 2, ?_, ?_, fun x => by positivity, fun x hx => ?_⟩
  · simpa [sq] using fn_sum (t.filter (· ∈ K')) fun o ho => fn_mul (hχ o (Finset.mem_filter.1 ho).1).1 (hχ o (Finset.mem_filter.1 ho).1).1
  · refine (closure_minimal (t := ⋃ o ∈ t.filter (· ∈ K'), tsupport (χ o)) (fun x hx => ?_) (isClosed_biUnion_finset fun _ _ => isClosed_closure)).trans ?_
    · obtain ⟨o, ho, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      exact mem_biUnion ho (subset_closure (by simpa using e))
    · refine iUnion₂_subset fun o ho => ?_
      obtain ⟨a, b⟩ := Finset.mem_filter.1 ho
      simpa [b] using (hχ o a).2
  · filter_upwards [mem_interior_iff_mem_nhds.1 (i hx)] with z hz
    rw [← one z, Finset.sum_filter]
    refine Finset.sum_congr rfl fun o ho => ?_
    split_ifs with b
    · rfl
    · have := (hχ o ho).2
      simp only [b, ite_false] at this
      simp [image_eq_zero_of_notMem_tsupport fun h => this h hz]

theorem B_T (c : Chart n X) {x} (h : x ∈ c.y.source) (v) : c.B (c.y x) (c.T x v) = v := by simp [Chart.B, h]

theorem df_loc (L : M.Local) {f} (h : M.Fn f) {o x} (hx : x ∈ (M.chart o).y.source) (w : Cov n) (e : f =ᶠ[𝓝 x] fun z => w ((M.chart o).y z)) (v) :
    M.df f x v = w ((M.chart o).T x v) := by
  have a := L.df_eq o h _ ((M.chart o).y.map_source hx)
  have b : f ∘ (M.chart o).y.symm =ᶠ[𝓝 ((M.chart o).y x)] w := by
    filter_upwards [((M.chart o).y.tendsto_symm hx).eventually e, (M.chart o).y.open_target.mem_nhds ((M.chart o).y.map_source hx)] with t h1 h2
    simp [h1, h2]
  rw [b.fderiv_eq, w.fderiv, (M.chart o).y.left_inv hx] at a
  rw [← a]; simp [B_T _ hx]

theorem trans_deriv (L : M.Local) {o o' t} (ht : t ∈ (M.chart o).y.target) (hx : (M.chart o).y.symm t ∈ (M.chart o').y.source) :
    HasFDerivAt ((M.chart o').y ∘ (M.chart o).y.symm)
      ((((M.chart o').T ((M.chart o).y.symm t)).toContinuousLinearMap.restrictScalars ℝ).comp ((M.chart o).B t)) t := by
  obtain ⟨θ, a, b, -, c⟩ := bump L isClosed_singleton (M.chart o').y.open_source (singleton_subset_iff.2 hx)
  refine hasFDerivAt_pi'' fun i => ?_
  let w : Cov n := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℂ) i
  have f := fn_cut a (o := o') (by rwa [tsupport_ofReal]) w.contDiff.contDiffOn
  have e : (fun x => (θ x : ℂ) * w ((M.chart o').y x)) =ᶠ[𝓝 ((M.chart o).y.symm t)] fun z => w ((M.chart o').y z) := by
    filter_upwards [c _ rfl] with z hz; simp [hz]
  have d := ((fn_smooth f o).contDiffAt ((M.chart o).y.open_target.mem_nhds ht)).diff.hasFDerivAt
  rw [← L.df_eq o f t ht] at d
  refine (d.congr_of_eventuallyEq ?_).congr_fderiv ?_
  · filter_upwards [((M.chart o).y.continuousAt_symm ht).eventually e] with u hu
    exact hu.symm
  · ext1 v; exact df_loc L f hx w e _

def ChartIntegral (M : Kahler n X) (o : X) (f : X → ℂ) : ℂ := ∫ t in (M.chart o).y.target, ((M.chart o).B t).det • f ((M.chart o).y.symm t) ∂lebesgueMeasureCoordinates n

theorem Ic_eq_of_chart_change (L : M.Local) (O : M.Ops) {o o'} {f : X → ℂ} (h : tsupport f ⊆ (M.chart o).y.source) (h' : tsupport f ⊆ (M.chart o').y.source) :
    ChartIntegral M o f = ChartIntegral M o' f := by
  let e := (M.chart o).y.symm.trans (M.chart o').y
  have a := integral_target_eq_integral_abs_det_fderiv_smul (lebesgueMeasureCoordinates n) (f := e) (fun t ht => trans_deriv L ht.1 ht.2)
    fun t => ((M.chart o').B t).det • f ((M.chart o').y.symm t)
  unfold ChartIntegral
  rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := e.target) (M.chart o').y.open_target.measurableSet (fun t ht => ht.1) ?_ |>.symm, a,
    ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := e.source) (M.chart o).y.open_target.measurableSet (fun t ht => ht.1) ?_ |>.symm]
  · refine setIntegral_congr_fun e.open_source.measurableSet fun t ht => ?_
    have hx : (M.chart o).y.symm t ∈ (M.chart o').y.source := ht.2
    have : e t = (M.chart o').y ((M.chart o).y.symm t) := rfl
    simp only [this, (M.chart o').y.left_inv hx, smul_smul]
    congr 1
    rw [← abs_of_pos ((O.density o').2 _), ← abs_mul, mul_comm, ← abs_of_pos ((O.density o).2 t)]
    congr 1
    simp only [ContinuousLinearMap.det]
    rw [← LinearMap.det_comp]; congr 1; exact LinearMap.ext fun v => (B_T _ hx _).symm
  · intro t ht
    rw [image_eq_zero_of_notMem_tsupport (f := f) (x := (M.chart o).y.symm t) fun k => ht.2 ⟨ht.1, h' k⟩, smul_zero]
  · intro t ht
    rw [image_eq_zero_of_notMem_tsupport (f := f) fun k => ht.2 ⟨ht.1, h k⟩, smul_zero]

theorem dens (O : M.Ops) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : X → V} (c : Continuous f) {o} (h : tsupport f ⊆ (M.chart o).y.source) :
    letI g := (M.chart o).y.target.indicator fun t => ((M.chart o).B t).det • f ((M.chart o).y.symm t)
    Continuous g ∧ HasCompactSupport g := by
  obtain ⟨a, b, -⟩ := contDiff_extension_by_zero (k := 0) (M.chart o).y isClosed_closure h (g := fun t => ((M.chart o).B t).det • f ((M.chart o).y.symm t))
    (contDiffOn_zero.2 ((O.density o).1.continuousOn.smul (c.comp_continuousOn (M.chart o).y.continuousOn_symm)))
    fun t _ ht => by rw [image_eq_zero_of_notMem_tsupport ht, smul_zero]
  exact ⟨a.continuous, b⟩

theorem dens_int (O : M.Ops) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : X → V} (c : Continuous f) {o} (h : tsupport f ⊆ (M.chart o).y.source) :
    IntegrableOn (fun t => ((M.chart o).B t).det • f ((M.chart o).y.symm t)) (M.chart o).y.target (lebesgueMeasureCoordinates n) :=
  (integrable_indicator_iff (M.chart o).y.open_target.measurableSet).1 ((dens O c h).1.integrable_of_hasCompactSupport (dens O c h).2)

end GeneralLinearForms.KahlerHodge.VolumeStokes
