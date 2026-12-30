import Gln.AutomorphicForms.GeneralLinear.DirichletAnalysis.SeriesAndEntireFunctions

open Filter Complex Set Metric Topology
noncomputable section
namespace GeneralLinearForms.Proofs₂.DirichletAnalysis_pole
open GeneralLinearForms.DirichletAnalysis

variable {ι : Type} {Q : ι → ℝ}

lemma p_add {I : Set ℝ} {f f' : ι → ℂ} {a a' : ℂ} (h : PoleOn Q I f a) (h' : PoleOn Q I f' a') :
    PoleOn Q I (fun p => f p + f' p) (a + a') := by
  obtain ⟨g, hg, hs⟩ := h
  obtain ⟨g', hg', hs'⟩ := h'
  refine ⟨fun z => g z + g' z, fun x hx => (hg x hx).add (hg' x hx), ?_⟩
  filter_upwards [hs, hs'] with x h1 h2
  convert h1.add h2 using 1
  · funext p; ring
  · ring

lemma p_smul {I : Set ℝ} {f : ι → ℂ} {a : ℂ} (c : ℂ) (h : PoleOn Q I f a) :
    PoleOn Q I (fun p => c * f p) (c * a) := by
  obtain ⟨g, hg, hs⟩ := h
  refine ⟨fun z => c * g z, fun x hx => analyticAt_const.mul (hg x hx), ?_⟩
  filter_upwards [hs] with x h1
  have h2 := h1.mul_left c
  have e1 : (fun p => c * f p * ((Q p ^ (-x) : ℝ) : ℂ)) = fun p => c * (f p * ((Q p ^ (-x) : ℝ) : ℂ)) := by
    funext p; ring
  have e2 : c * g x + c * a / (x - 1) = c * (g x + a / (x - 1)) := by ring
  rw [e1, e2]; exact h2

lemma p_zero (I : Set ℝ) : PoleOn Q I (fun _ => 0) 0 :=
  ⟨fun _ => 0, fun _ _ => analyticAt_const, Eventually.of_forall fun x => by simpa using hasSum_zero⟩

lemma p_sum (κ : Type) (m : Multiset κ) (I : Set ℝ) (f : κ → ι → ℂ) (a : κ → ℂ)
    (h : ∀ i ∈ m, PoleOn Q I (f i) (a i)) :
    PoleOn Q I (fun p => (m.map fun i => f i p).sum) (m.map a).sum := by
  induction m using Multiset.induction_on with
  | empty => simpa using p_zero (Q := Q) I
  | cons i m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact p_add (h i (Multiset.mem_cons_self i m)) (ih fun j hj => h j (Multiset.mem_cons_of_mem hj))

lemma p_down (hQ : ∀ p, 1 < Q p) {f : ι → ℂ} {a : ℂ} {η : ℝ} (hη : 0 < η) (h : PoleOn Q (Ici 1) f a) :
    PoleOn Q (Ici 1) (fun p => ((Q p ^ (-η) : ℝ) : ℂ) * f p) 0 := by
  obtain ⟨g, hg, hs⟩ := h
  refine ⟨fun z => g (z + η) + a / (z + η - 1), fun x hx => ?_, ?_⟩
  · have hx' : (1 : ℝ) ≤ x := hx
    have h1 : AnalyticAt ℂ g ((x : ℂ) + η) := by
      have := hg (x + η) (show (1 : ℝ) ≤ x + η by linarith)
      rwa [Complex.ofReal_add] at this
    have h2 : AnalyticAt ℂ (g ∘ fun z : ℂ => z + η) (x : ℂ) := h1.comp_of_eq (by fun_prop) rfl
    have h3 : (x : ℂ) + η - 1 ≠ 0 := by
      have : ((x + η - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      simpa using this
    exact h2.add (analyticAt_const.div (by fun_prop) h3)
  · have hs' := (tendsto_atTop_add_const_right atTop η tendsto_id).eventually hs
    filter_upwards [hs'] with x hx
    convert hx using 1
    · funext p
      have hp : 0 < Q p := lt_trans zero_lt_one (hQ p)
      simp only [id]
      rw [neg_add', sub_eq_add_neg, Real.rpow_add hp]
      push_cast; ring
    · simp only [id]; push_cast; ring

lemma p_shift (hQ : ∀ p, 1 < Q p) {f : ι → ℂ} {σ y : ℝ} (h : PoleOn Q (Ioi σ) f 0) :
    PoleOn Q (Ioi (σ + y)) (fun p => ((Q p ^ y : ℝ) : ℂ) * f p) 0 := by
  obtain ⟨g, hg, hs⟩ := h
  refine ⟨fun z => g (z - y), fun x hx => ?_, ?_⟩
  · have hx' : σ + y < x := hx
    have h1 : AnalyticAt ℂ g ((x : ℂ) - y) := by
      have := hg (x - y) (show σ < x - y by linarith)
      rwa [Complex.ofReal_sub] at this
    exact h1.comp_of_eq (f := fun z : ℂ => z - y) (by fun_prop) rfl
  · have hs' := (tendsto_atTop_add_const_right atTop (-y) tendsto_id).eventually hs
    filter_upwards [hs'] with x hx
    simp only [id, zero_div, add_zero] at hx ⊢
    convert hx using 1
    · funext p
      have hp : 0 < Q p := lt_trans zero_lt_one (hQ p)
      rw [show -(x + -y) = y + -x by ring, Real.rpow_add hp]
      push_cast; ring
    · push_cast; ring_nf

lemma p_uniq {f : ι → ℂ} {a a' : ℂ} (h : PoleOn Q (Ici 1) f a) (h' : PoleOn Q (Ici 1) f a') : a = a' := by
  obtain ⟨g, hg, hs⟩ := h
  obtain ⟨g', hg', hs'⟩ := h'
  let φ : ℂ → ℂ := fun z => (z - 1) * (g z - g' z) - (a' - a)
  obtain ⟨X, hX⟩ := eventually_atTop.mp (hs.and hs')
  have hzero : ∀ x : ℝ, max X 1 < x → φ x = 0 := by
    intro x hx
    have hxX : X ≤ x := le_trans (le_max_left _ _) hx.le
    have hx1 : (x : ℂ) - 1 ≠ 0 := by
      have : ((x - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [le_max_right X 1])
      simpa using this
    have e := (hX x hxX).1.unique (hX x hxX).2
    simp only [φ]
    field_simp at e
    linear_combination e
  let U : Set ℂ := (fun t : ℝ => (t : ℂ)) '' Ici 1
  have hU : IsPreconnected U := isPreconnected_Ici.image _ continuous_ofReal.continuousOn
  have han : AnalyticOnNhd ℂ φ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact ((analyticAt_id.sub analyticAt_const).mul ((hg x hx).sub (hg' x hx))).sub analyticAt_const
  set x₀ : ℝ := max X 1 + 1
  have hx₀ : (x₀ : ℂ) ∈ U := ⟨x₀, by simp only [mem_Ici, x₀]; linarith [le_max_right X 1], rfl⟩
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] x₀) (𝓝[≠] (x₀ : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (htt : x₀ < t)
    simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_inj]
    exact ne_of_gt htt
  have hev : ∀ᶠ t : ℝ in 𝓝[>] x₀, φ (t : ℂ) = 0 := by
    filter_upwards [self_mem_nhdsWithin] with t (htt : x₀ < t)
    exact hzero t (by simp only [x₀] at htt; linarith)
  have hfr : ∃ᶠ z in 𝓝[≠] (x₀ : ℂ), φ z = 0 := ht.frequently hev.frequently
  have hEq := han.eqOn_zero_of_preconnected_of_frequently_eq_zero hU hx₀ hfr
  have h1 : φ 1 = 0 := hEq ⟨1, by simp, by simp⟩
  simp only [φ, sub_self, zero_mul, zero_sub, neg_eq_zero] at h1
  exact (sub_eq_zero.mp h1).symm

lemma p_conv (hQ : ∀ p, 1 < Q p) (f : ι → ℂ) (σ : ℝ)
    (hsum : ∀ x : ℝ, σ < x → Summable fun p => ‖f p‖ * Q p ^ (-x)) : PoleOn Q (Ioi σ) f 0 := by
  have hp : ∀ p, 0 < Q p := fun p => lt_trans zero_lt_one (hQ p)
  refine ⟨fun z => ∑' p, f p * (Q p : ℂ) ^ (-z), fun x hx => ?_, ?_⟩
  · have hx' : σ < x := hx
    set σ' := (σ + x) / 2
    have hU : IsOpen {z : ℂ | σ' < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hd : DifferentiableOn ℂ (fun z => ∑' p, f p * (Q p : ℂ) ^ (-z)) {z : ℂ | σ' < z.re} := by
      refine differentiableOn_tsum_of_summable_norm (hsum σ' (by simp only [σ']; linarith))
        (fun p => ?_) hU (fun p w hw => ?_)
      · intro z _
        have : (Q p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp p).ne'
        exact (differentiableAt_const _).mul ((differentiableAt_id.neg).const_cpow (Or.inl this))
          |>.differentiableWithinAt
      · rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hp p), Complex.neg_re]
        have hw' : σ' < w.re := hw
        gcongr <;> first | exact (hQ p).le | linarith
    exact hd.analyticAt (hU.mem_nhds (by simp only [Set.mem_ofPred_eq, Complex.ofReal_re, σ']; linarith))
  · filter_upwards [eventually_gt_atTop σ] with x hx
    rw [zero_div, add_zero]
    have hs : Summable fun p => f p * (Q p : ℂ) ^ (-(x : ℂ)) := by
      refine Summable.of_norm ?_
      convert hsum x hx using 2 with p
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hp p), Complex.neg_re, Complex.ofReal_re]
    convert hs.hasSum using 2 with p
    rw [Complex.ofReal_cpow (hp p).le, Complex.ofReal_neg]

theorem main : St_pole := by
  intro ι Q hQ
  exact
    { add := fun _ _ _ _ _ h h' => p_add h h'
      smul := fun _ _ _ c h => p_smul c h
      sum := fun κ m I f a h => p_sum κ m I f a h
      mono := fun _ _ _ _ hII' ⟨g, hg, hs⟩ => ⟨g, fun x hx => hg x (hII' hx), hs⟩
      down := fun _ _ _ hη h => p_down hQ hη h
      shift := fun _ _ _ h => p_shift hQ h
      uniq := fun _ _ _ h h' => p_uniq h h'
      conv := fun f σ h => p_conv hQ f σ h }

end GeneralLinearForms.Proofs₂.DirichletAnalysis_pole
