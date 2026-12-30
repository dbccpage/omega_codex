import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.KahlerSteps
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.PartitionOfUnity

open Filter Set Arakelov.Hodge Arakelov.Hodge.Ext Topology
open scoped ContDiff

noncomputable section
namespace GeneralLinearForms.KahlerHodge.Loc
variable {n : ℕ} {X : Type} [TopologicalSpace X]

theorem ι_inj {w w' : Cov n} (h : ι w = ι w') : w = w' := by
  ext1 v
  have k (u : Cov n) : Ext.const (contract v (ι u)) = u v := by
    have := contract_ι_mul u 1 v
    rw [mul_one] at this
    simp [this]
  rw [← k, h, k]

abbrev A (c : Chart n X) (x : X) : E n →L[ℝ] E n := (c.T x).toContinuousLinearMap.restrictScalars ℝ

theorem B_A (c : Chart n X) (t) : (c.B t).comp (A c (c.y.symm t)) = .id ℝ _ := by
  ext1 v; simp [Chart.B]

theorem A_B (c : Chart n X) (t) : (A c (c.y.symm t)).comp (c.B t) = .id ℝ _ := by
  ext1 v; simp [Chart.B]

theorem back' (c : Chart n X) (a : X → Ext (E n)) (t) : Ext.map (A c (c.y.symm t)) (c.loc a t) = a (c.y.symm t) := by
  rw [Chart.loc, Ext.map_map, B_A, Ext.map_id]

theorem back (c : Chart n X) (a : X → Ext (E n)) {x} (h : x ∈ c.y.source) : Ext.map (A c x) (c.loc a (c.y x)) = a x := by
  simpa [c.y.left_inv h] using back' c a (c.y x)

theorem loc_fn (c : Chart n X) (f : X → ℂ) : c.loc (fun x => f x • 1) = fn (f ∘ c.y.symm) := by
  ext t; simp [Chart.loc, fn_apply]

variable (M : Kahler n X)

theorem sm (a : M.Ω) (o) {t} (h : t ∈ (M.chart o).y.target) : ContDiffAt ℝ ∞ ((M.chart o).loc a.1) t :=
  (M.smooth o a).contDiffAt ((M.chart o).y.open_target.mem_nhds h)

variable {M}

theorem contDiffAt_chart_of_smoothFunction {f} (hf : M.Fn f) (o) {t} (h : t ∈ (M.chart o).y.target) : ContDiffAt ℝ ∞ (f ∘ (M.chart o).y.symm) t := by
  have := smooth_linear (Ext.const (E := E n)).toLinearMap (sm M ⟨_, hf⟩ o h)
  simp only [loc_fn, fn_apply, AlgHom.toLinearMap_apply, map_smul, map_one, smul_eq_mul, mul_one] at this
  exact this

theorem cont {f} (hf : M.Fn f) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have h := M.mem x
  have := ContinuousAt.comp (contDiffAt_chart_of_smoothFunction hf x ((M.chart x).y.map_source h)).continuousAt ((M.chart x).y.continuousAt h)
  refine this.congr ?_
  filter_upwards [(M.chart x).y.open_source.mem_nhds h] with z hz
  simp [(M.chart x).y.left_inv hz]

theorem loc_d {f} (hf : M.Fn f) (o) {t} (h : t ∈ (M.chart o).y.target) :
    (M.chart o).loc (M.D ⟨_, hf⟩).1 t = ι (fderiv ℝ (f ∘ (M.chart o).y.symm) t) := by
  rw [M.d_eq o _ h]; simp only [loc_fn]; exact Arakelov.Hodge.d_fn (contDiffAt_chart_of_smoothFunction hf o h).diff

theorem d_fn' {f} (hf : M.Fn f) (o) {x} (h : x ∈ (M.chart o).y.source) :
    (M.D ⟨_, hf⟩).1 x = Ext.map (A (M.chart o) x) (ι (fderiv ℝ (f ∘ (M.chart o).y.symm) ((M.chart o).y x))) := by
  rw [← loc_d hf o ((M.chart o).y.map_source h), back _ _ h]

theorem d_fn {f} (hf : M.Fn f) (x) : (M.D ⟨_, hf⟩).1 x = ι (M.df f x) := by
  rw [d_fn' hf x (M.mem x), map_ι]; rfl

theorem df_eq {f} (o) (hf : M.Fn f) (t) (h : t ∈ (M.chart o).y.target) :
    (M.df f ((M.chart o).y.symm t)).comp ((M.chart o).B t) = fderiv ℝ (f ∘ (M.chart o).y.symm) t := by
  apply ι_inj
  rw [← loc_d hf o h, Chart.loc, d_fn, map_ι]

variable (M) in
structure Closed (P : M.Ω → Prop) : Prop where
  fn : ∀ f (h : M.Fn f), P ⟨_, h⟩
  add : ∀ a b, P a → P b → P (a + b)
  mul : ∀ f (h : M.Fn f) a, P a → P (M.D ⟨_, h⟩ * a)

def Good (P : M.Ω → Prop) (a : X → Ext (E n)) : Prop := ∃ h : a ∈ M.Ω, P ⟨a, h⟩

variable {P : M.Ω → Prop}

theorem Good.congr {a b} (h : Good P a) (e : ∀ z, b z = a z) : Good P b := (funext e : b = a) ▸ h

theorem good_sum (hP : Closed M P) {κ : Type} (s : Finset κ) (a : κ → X → Ext (E n)) (h : ∀ k ∈ s, Good P (a k)) : Good P (∑ k ∈ s, a k) := by
  refine Finset.sum_induction a (Good P) (fun _ _ ⟨h, p⟩ ⟨h', p'⟩ => ⟨add_mem h h', hP.add _ _ p p'⟩) ?_ h
  have e : (fun x => (0 : X → ℂ) x • (1 : Ext (E n))) = 0 := by ext; simp
  have z : M.Fn 0 := by rw [Kahler.Fn, e]; exact zero_mem _
  exact e ▸ ⟨z, hP.fn 0 z⟩

theorem good_const (hP : Closed M P) (o) (f : E n → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ (M.chart o).y.target) (e : Ext (E n)) :
    Good P fun z => (M.chart o).y.source.indicator (f ∘ (M.chart o).y) z • Ext.map (A (M.chart o) z) e := by
  induction e with
  | one c =>
    have h := M.extend o (fun t => c * f t) (contDiff_const.mul hf) hc.mul_left ((tsupport_mul_subset_right (f := fun _ => c)).trans hs)
    have p := hP.fn _ h
    refine Good.congr ⟨h, p⟩ fun z => ?_
    by_cases hz : z ∈ (M.chart o).y.source <;> simp [hz, smul_smul, mul_comm]
  | add _ _ a b =>
    obtain ⟨h, p⟩ := a
    obtain ⟨h', p'⟩ := b
    refine Good.congr ⟨add_mem h h', hP.add _ _ p p'⟩ fun z => ?_
    simp
  | ι_mul w a ih =>
    obtain ⟨h, p⟩ := ih
    obtain ⟨K, hK, h1, h2⟩ := exists_compact_between hc.isCompact (M.chart o).y.open_target hs
    obtain ⟨K', hK', h3, h4⟩ := exists_compact_between hK (M.chart o).y.open_target h2
    obtain ⟨θ, hθ, -, s0, s1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_interior hK.isClosed h3
    have ts : tsupport (fun t => (θ t : ℂ) * w t) ⊆ K' := by
      refine closure_minimal (fun t ht => interior_subset ?_) hK'.isClosed
      rw [← s0]; intro z; exact ht (by simp [z])
    have g := M.extend o (fun t => (θ t : ℂ) * w t) ((Complex.ofRealCLM.contDiff.comp hθ).mul w.contDiff) (hK'.of_isClosed_subset (isClosed_tsupport _) ts) (ts.trans h4)
    refine Good.congr ⟨(M.D ⟨_, g⟩ * ⟨_, h⟩).2, hP.mul _ g _ p⟩ fun z => ?_
    change _ = (M.D ⟨_, g⟩).1 z * _
    by_cases hz : z ∈ (M.chart o).y.source
    swap
    · simp [hz]
    by_cases h0 : f ((M.chart o).y z) = 0
    · simp [hz, h0]
    have e : ((M.chart o).y.source.indicator ((fun t => (θ t : ℂ) * w t) ∘ (M.chart o).y)) ∘ (M.chart o).y.symm =ᶠ[𝓝 ((M.chart o).y z)] w := by
      filter_upwards [isOpen_interior.mem_nhds (h1 (subset_tsupport _ h0))] with t ht
      have ht' := interior_subset ht
      simp [(M.chart o).y.map_target (h2 ht'), (M.chart o).y.right_inv (h2 ht'), (s1 t).1 ht']
    rw [d_fn' g o hz, e.fderiv_eq, w.fderiv]
    simp

variable [CompactSpace X] [T2Space X]

theorem good_supp (hP : Closed M P) (o) (a : X → Ext (E n)) (K : Set X) (hK : IsClosed K) (hs : K ⊆ (M.chart o).y.source) (h0 : ∀ x ∉ K, a x = 0)
    (ha : ∀ x ∈ K, ContDiffAt ℝ ∞ ((M.chart o).loc a) ((M.chart o).y x)) : Good P a := by
  let b := Module.finBasis ℂ (Ext (E n))
  set y := (M.chart o).y
  have hc : IsCompact (y '' K) := hK.isCompact.image_of_continuousOn (y.continuousOn.mono hs)
  have ht : y '' K ⊆ y.target := image_subset_iff.2 fun x hx => y.map_source (hs hx)
  let f k : E n → ℂ := y.target.indicator fun t => b.coord k ((M.chart o).loc a t)
  have ts k : tsupport (f k) ⊆ y '' K := by
    refine closure_minimal (fun t h => ?_) hc.isClosed
    by_cases m : t ∈ y.target
    · refine ⟨y.symm t, by_contra fun q => h ?_, y.right_inv m⟩
      simp [f, m, Chart.loc, h0 _ q, show (M.chart o).y = y from rfl]
    · exact absurd (by simp [f, m]) h
  have sm k : ContDiff ℝ ∞ (f k) := by
    refine contDiff_iff_contDiffAt.2 fun t => ?_
    by_cases m : t ∈ tsupport (f k)
    · obtain ⟨x, hx, rfl⟩ := ts k m
      refine (smooth_linear (b.coord k) (ha x hx)).congr_of_eventuallyEq ?_
      filter_upwards [y.open_target.mem_nhds (y.map_source (hs hx))] with t ht
      simp [f, ht]
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 m)
  refine Good.congr (good_sum hP Finset.univ _ fun k _ => good_const hP o (f k) (sm k) (hc.of_isClosed_subset (isClosed_tsupport _) (ts k)) ((ts k).trans ht) (b k)) fun z => ?_
  rw [Finset.sum_apply]
  by_cases hz : z ∈ y.source
  · rw [← back (M.chart o) a hz]
    conv_lhs => rw [← b.sum_repr ((M.chart o).loc a _)]
    simp [show (M.chart o).y = y from rfl, hz, f, y.map_source hz, -Module.Basis.sum_repr]
  · simp [show (M.chart o).y = y from rfl, hz, h0 z fun q => hz (hs q)]

theorem closed_true : Closed M fun _ => True := ⟨fun _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩

theorem contDiffAt_chart_of_real_smoothFunction {f : X → ℝ} (hf : M.Fn (f ·)) (o) {t} (h : t ∈ (M.chart o).y.target) : ContDiffAt ℝ ∞ (f ∘ (M.chart o).y.symm) t :=
  Complex.reCLM.contDiff.comp_contDiffAt t (contDiffAt_chart_of_smoothFunction hf o h)

theorem bump (o) (U : Set X) (hU : U ∈ 𝓝 o) : ∃ b : X → ℝ, M.Fn (b ·) ∧ b o = 1 ∧ tsupport b ⊆ U ∩ (M.chart o).y.source := by
  set y := (M.chart o).y
  have ho : o ∈ y.source := M.mem o
  have hn : y.target ∩ y.symm ⁻¹' U ∈ 𝓝 (y o) :=
    inter_mem (y.open_target.mem_nhds (y.map_source ho)) ((y.continuousAt_symm (y.map_source ho)) (by rwa [y.left_inv ho]))
  obtain ⟨β, hs, hc, hβ, -, h1⟩ := exists_contDiff_tsupport_subset (n := ⊤) hn
  have e : tsupport (fun t => (β t : ℂ)) = tsupport β := by
    unfold tsupport; congr 1; ext t; simp
  refine ⟨y.source.indicator (β ∘ y), ?_, by simp [ho, h1], ?_⟩
  · have := M.extend o (fun t => (β t : ℂ)) (Complex.ofRealCLM.contDiff.comp hβ) (by rw [HasCompactSupport, e]; exact hc) (e ▸ hs.trans inter_subset_left)
    unfold Kahler.Fn
    convert this using 3 with z
    by_cases hz : z ∈ y.source <;> simp [hz, show (M.chart o).y = y from rfl]
  · have k : IsCompact (y.symm '' tsupport β) := hc.isCompact.image_of_continuousOn (y.continuousOn_symm.mono (hs.trans inter_subset_left))
    refine (closure_minimal (fun z hz => ?_) k.isClosed).trans (image_subset_iff.2 fun t ht => ⟨(hs ht).2, y.map_target (hs ht).1⟩)
    by_cases m : z ∈ y.source
    · exact ⟨y z, subset_tsupport _ (by simpa [m] using hz), y.left_inv m⟩
    · exact absurd (by simp [m]) hz

theorem unity (U : X → Set X) (hU : ∀ x, U x ∈ 𝓝 x) : ∃ (s : Finset X) (χ : X → X → ℝ), (∀ o ∈ s, M.Fn (χ o ·) ∧ tsupport (χ o) ⊆ U o) ∧ ∀ x, ∑ o ∈ s, χ o x ^ 2 = 1 := by
  choose b hb h1 hs using fun o => bump (M := M) o (U o) (hU o)
  have cb o : Continuous (b o) := Complex.continuous_re.comp (cont (hb o))
  obtain ⟨s, -, cov⟩ := isCompact_univ.elim_nhds_subcover (fun o => {x | b o x ≠ 0}) fun o _ => (isOpen_ne_fun (cb o) continuous_const).mem_nhds (by simp [h1])
  have pos x : 0 < ∑ o ∈ s, b o x ^ 2 := by
    obtain ⟨o, ho, h⟩ := mem_iUnion₂.1 (cov (mem_univ x))
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨o, ho, pow_two_pos_of_ne_zero h⟩
  refine ⟨s, fun o x => b o x * (√(∑ o ∈ s, b o x ^ 2))⁻¹, fun o _ => ⟨?_, tsupport_mul_subset_left.trans ((hs o).trans inter_subset_left)⟩, fun x => ?_⟩
  · refine (good_supp closed_true o _ (tsupport (b o)) (isClosed_tsupport _) ((hs o).trans inter_subset_right) (fun x hx => ?_) fun x hx => ?_).1
    · simp [image_eq_zero_of_notMem_tsupport hx]
    · have m := (M.chart o).y.map_source (hs o hx).2
      rw [loc_fn]
      refine smooth_fn (Complex.ofRealCLM.contDiff.comp_contDiffAt _ ((contDiffAt_chart_of_real_smoothFunction (hb o) o m).mul (.inv (.sqrt (.sum fun o' _ => (contDiffAt_chart_of_real_smoothFunction (hb o') o m).pow 2) (pos _).ne') ?_)))
      exact (Real.sqrt_pos.2 (pos _)).ne'
  · simp only [mul_pow, inv_pow, Real.sq_sqrt (pos x).le, ← Finset.sum_mul]
    exact mul_inv_cancel₀ (pos x).ne'

theorem good (hP : Closed M P) (a) (h : ∀ x, ∃ o, ∀ᶠ z in 𝓝 x, z ∈ (M.chart o).y.source ∧ ContDiffAt ℝ ∞ ((M.chart o).loc a) ((M.chart o).y z)) : Good P a := by
  choose o ho using h
  obtain ⟨s, χ, h1, h2⟩ := unity (M := M) _ ho
  have : a = ∑ x ∈ s, fun z => ((χ x z : ℂ) ^ 2) • a z := by
    ext z
    rw [Finset.sum_apply, ← Finset.sum_smul]
    norm_cast
    simp [h2]
  rw [this]
  refine good_sum hP s _ fun x hx => good_supp hP (o x) _ (tsupport (χ x)) (isClosed_tsupport _) (fun z hz => ((h1 x hx).2 hz).1) (fun z hz => ?_) fun z hz => ?_
  · simp [image_eq_zero_of_notMem_tsupport hz]
  · have q := (h1 x hx).2 hz
    have := ((contDiffAt_chart_of_smoothFunction (h1 x hx).1 (o x) ((M.chart _).y.map_source q.1)).pow 2).smul q.2
    convert this using 1
    ext t
    simp [Chart.loc]

theorem mem (a) (h : ∀ x, ∃ o U, IsOpen U ∧ x ∈ (M.chart o).y.source ∧ (M.chart o).y x ∈ U ∧ ContDiffOn ℝ ∞ ((M.chart o).loc a) U) : a ∈ M.Ω := by
  refine (good closed_true a fun x => ?_).1
  obtain ⟨o, U, hU, h1, h2, h3⟩ := h x
  refine ⟨o, ?_⟩
  filter_upwards [(M.chart o).y.open_source.mem_nhds h1, (M.chart o).y.continuousAt h1 (hU.mem_nhds h2)] with z a b
  exact ⟨a, h3.contDiffAt (hU.mem_nhds b)⟩

theorem comp {f} {F : ℂ → ℂ} (hf : M.Fn f) (hF : ∀ x, ContDiffAt ℝ ∞ F (f x)) : M.Fn (F ∘ f) ∧ ∀ x, M.df (F ∘ f) x = (fderiv ℝ F (f x)).comp (M.df f x) := by
  refine ⟨mem _ fun x => ⟨x, _, (M.chart x).y.open_target, M.mem x, (M.chart x).y.map_source (M.mem x), fun t ht => ?_⟩, fun x => ?_⟩
  · rw [loc_fn]
    exact (smooth_fn ((hF _).comp t (contDiffAt_chart_of_smoothFunction hf x ht))).contDiffWithinAt
  · have h := contDiffAt_chart_of_smoothFunction hf x ((M.chart x).y.map_source (M.mem x))
    unfold Kahler.df
    rw [Function.comp_assoc, fderiv_comp (f := f ∘ (M.chart x).y.symm) (g := F) _ ((hF _).differentiableAt (by simp)) (h.differentiableAt (by simp))]
    simp only [Function.comp_apply, (M.chart x).y.left_inv (M.mem x)]
    rfl

end Loc

theorem s_local : St_local := fun _ _ _ _ _ _ _ M _ _ =>
  { mem := Loc.mem, cont := Loc.cont, d_fn := Loc.d_fn, df_eq := Loc.df_eq, comp := Loc.comp, unity := Loc.unity
    induction := fun _ a b c z => (Loc.good ⟨a, b, c⟩ z.1 fun x => ⟨x, ((M.chart x).y.open_source.eventually_mem (M.mem x)).mono
      fun _ h => ⟨h, Loc.sm M z x ((M.chart x).y.map_source h)⟩⟩).2 }

end GeneralLinearForms.KahlerHodge
