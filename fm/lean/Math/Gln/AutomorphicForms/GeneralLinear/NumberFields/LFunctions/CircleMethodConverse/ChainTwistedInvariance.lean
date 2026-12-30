import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Steps

noncomputable section
namespace GeneralLinearForms.Arcs.TwistedChainBound
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise
variable {E : Type} [Field E] [NumberField E] {r n : ℕ}

def Nice (F : GA r E → ℂ) : Prop := Continuous F ∧ Integrable F .haar ∧ ∀ t : ℝ, ∃ Ω, IsCompact Ω ∧ ∀ x, F x ≠ 0 → detPos x ≤ t → x ∈ Ω

lemma Nice.low {F : GA r E → ℂ} (h : Nice F) : ∃ c, ∀ x, F x ≠ 0 → -c ≤ detPos x := by
  obtain ⟨Ω, c, h⟩ := h.2.2 0
  obtain ⟨T, hT⟩ := exists_subset_slab_of_isCompact₂ c
  refine ⟨|T|, fun x hx => ?_⟩
  rcases le_total (detPos x) 0 with l | l
  · have := (abs_le.1 (mem_boundedDeterminantSet_iff.1 (hT (h x hx l)))).1; have := le_abs_self T; linarith
  · have := abs_nonneg T; linarith

lemma int_good {C : ℝ} {k : GA r E → ℂ} (h : Good C k) : Integrable k .haar :=
  ⟨h.continuous.aestronglyMeasurable, h.mass.trans_lt ENNReal.ofReal_lt_top⟩

lemma nice_good {C : ℝ} {k : GA r E → ℂ} (h : Good C k) : Nice k := ⟨h.continuous, int_good h, h.compact⟩

lemma Nice.mul_compatibility {F c : GA r E → ℂ} (h : Nice F) (hc : Bc c) : Nice fun g => c g * F g := by
  obtain ⟨c1, C, c2⟩ := hc
  refine ⟨c1.mul h.1, h.2.1.bdd_mul c1.aestronglyMeasurable (.of_forall c2), fun t => ?_⟩
  obtain ⟨Ω, a, b⟩ := h.2.2 t
  exact ⟨Ω, a, fun x hx => b x (right_ne_zero_of_mul hx)⟩

lemma int_conv {F k : GA r E → ℂ} (h : Integrable F .haar) (hk : Integrable k .haar) :
    Integrable (fun p : GA r E × GA r E => F (p.1 * p.2⁻¹) * k p.2) (Measure.haar.prod .haar) := by
  have := (measurePreserving_div_prod (Measure.haar : Measure (GA r E)) Measure.haar).integrable_comp_of_integrable (h.mul_prod hk)
  simpa [Function.comp_def, div_eq_mul_inv] using this

lemma Nice.conv {F k : GA r E → ℂ} (h : Nice F) (hk : Nice k) : Nice fun g => ∫ x, F (g * x⁻¹) * k x ∂.haar := by
  obtain ⟨c, hc⟩ := h.low
  obtain ⟨c', hc'⟩ := hk.low
  have s : ∀ t, ∃ Ω Ω', IsCompact Ω ∧ IsCompact Ω' ∧ ∀ g x, detPos g ≤ t → F (g * x⁻¹) * k x ≠ 0 → g * x⁻¹ ∈ Ω ∧ x ∈ Ω' := fun t => by
    obtain ⟨Ω, a, b⟩ := h.2.2 (t + c')
    obtain ⟨Ω', a', b'⟩ := hk.2.2 (t + c)
    refine ⟨Ω, Ω', a, a', fun g x hg h0 => ?_⟩
    have h1 := hc _ (left_ne_zero_of_mul h0)
    have h2 := hc' _ (right_ne_zero_of_mul h0)
    have := detPos_mul g x⁻¹
    rw [detPos_inv] at this
    exact ⟨b _ (left_ne_zero_of_mul h0) (by linarith), b' _ (right_ne_zero_of_mul h0) (by linarith)⟩
  refine ⟨continuous_iff_continuousAt.2 fun g => ?_, (int_conv h.2.1 hk.2.1).integral_prod_left, fun t => ?_⟩
  · obtain ⟨Ω, Ω', -, a, b⟩ := s (detPos g + 1)
    have c1 := h.1
    have c2 := hk.1
    refine (continuousOn_integral_of_compact_support (s := {g' | detPos g' < detPos g + 1}) a (Continuous.continuousOn ?_) ?_).continuousAt
      ((isOpen_lt continuous_detPos continuous_const).mem_nhds (by simp))
    · unfold Function.uncurry; fun_prop
    · intro p x hp hx
      by_contra e
      exact hx (b p x (le_of_lt hp) e).2
  · obtain ⟨Ω, Ω', a', a, b⟩ := s t
    refine ⟨Ω * Ω', a'.mul a, fun g h0 hg => ?_⟩
    obtain ⟨x, hx⟩ : ∃ x, F (g * x⁻¹) * k x ≠ 0 := by
      by_contra e
      push Not at e
      simp [e] at h0
    exact ⟨_, (b g x hg hx).1, _, (b g x hg hx).2, by simp⟩

lemma Nice.finite {F : GA r E → ℂ} (h : Nice F) {K : Set (GA r E)} (hK : IsCompact K) :
    ∃ S : Finset (GL (Fin r) E), ∀ g ∈ K, ∀ γ ∉ S, F (global γ * g) = 0 := by
  obtain ⟨T, hT⟩ := exists_subset_slab_of_isCompact₂ hK
  obtain ⟨Ω, a, b⟩ := h.2.2 T
  refine ⟨(finite_moves hK a).toFinset, fun g hg γ hγ => ?_⟩
  by_contra e
  refine hγ ((Set.Finite.mem_toFinset _).2 ⟨g, hg, b _ e ?_⟩)
  rw [detPos_mul, detPos_global, zero_add]
  exact (abs_le.1 (mem_boundedDeterminantSet_iff.1 (hT hg))).2

lemma Nice.cont_tsum {F : GA r E → ℂ} (h : Nice F) {X : Type} [TopologicalSpace X] {p : X → GA r E} (hp : Continuous p)
    {T : GL (Fin r) E → X → ℂ} (hT : ∀ γ, Continuous (T γ)) (h0 : ∀ γ x, F (global γ * p x) = 0 → T γ x = 0) :
    Continuous fun x => ∑' γ, T γ x := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨K, hK, m⟩ := exists_compact_mem_nhds (p x)
  obtain ⟨S, hS⟩ := h.finite hK
  refine (continuous_finset_sum S fun γ _ => hT γ).continuousAt.congr ?_
  filter_upwards [hp.continuousAt.preimage_mem_nhds m] with y hy
  exact (tsum_eq_sum fun γ hγ => h0 γ y (hS _ hy γ hγ)).symm

lemma Nice.bound_tsum {F : GA r E → ℂ} (h : Nice F) (t : ℝ) : ∃ C : ℝ, ∀ g, detPos g ≤ t → ∀ T : GL (Fin r) E → ℂ,
    (∀ γ, ‖T γ‖ ≤ ‖F (global γ * g)‖) → ‖∑' γ, T γ‖ ≤ C := by
  obtain ⟨Ω, a, b⟩ := h.2.2 t
  obtain ⟨N, hN⟩ := exists_multiplicity a
  obtain ⟨C, hC⟩ := a.exists_bound_of_continuousOn h.1.continuousOn
  refine ⟨N * |C|, fun g hg T hT => ?_⟩
  have f : {γ | global γ * g ∈ Ω}.Finite := Set.finite_of_encard_le_coe (hN g)
  rw [tsum_eq_sum (s := f.toFinset) fun γ hγ => ?_]
  · refine (norm_sum_le_of_le _ (n := fun _ => |C|) fun γ hγ => (hT γ).trans ((hC _ (by simpa using hγ)).trans (le_abs_self C))).trans ?_
    have := hN g
    rw [f.encard_eq_coe_toFinset_card] at this
    simp only [Finset.sum_const, nsmul_eq_mul]
    gcongr
    exact_mod_cast this
  · by_contra e
    refine hγ ((Set.Finite.mem_toFinset _).2 (b _ (fun z => e (norm_le_zero_iff.1 (by simpa [z] using hT γ))) ?_))
    rwa [detPos_mul, detPos_global, zero_add]

lemma wt_eq (j : ℝ) (g : GA r E) : wt j g = (max (1 - |detPos g - j|) 0 : ℝ) := rfl

lemma cont_wt (j : ℝ) : Continuous (wt j : GA r E → ℂ) := by
  have := continuous_detPos (n := r) (E := E)
  rw [funext (wt_eq j)]; fun_prop

lemma norm_wt (j : ℝ) (g : GA r E) : ‖wt j g‖ = max (1 - |detPos g - j|) 0 := by
  rw [wt_eq, Complex.norm_real, Real.norm_of_nonneg (le_max_right _ _)]

lemma wt_global (j : ℝ) (γ : GL (Fin r) E) (g : GA r E) : wt j (global γ * g) = wt j g := by
  rw [wt_eq, wt_eq, detPos_mul, detPos_global, zero_add]

lemma local_bound {Ω : Set (GA r E)} (h : IsCompact Ω) (hs : Ω ⊆ boundedDeterminantSet₂ r E (1 / 2)) : ∃ B : NNReal, ∀ (F : GA r E → ℂ) (z : GA r E),
    Continuous F → (∀ γ g, F (global γ * g) = F g) → ∫⁻ g in Ω, ‖F (g * z)‖ₑ ∂.haar ≤ B * n2 (wt (detPos z) * F) := by
  obtain ⟨B, hB⟩ := Spectral.exists_local_bound h
  refine ⟨2 * (B + 1), fun F z c l => ?_⟩
  by_cases e : n2 (wt (detPos z) * F) = ⊤
  · rw [e, ENNReal.mul_top (by simp)]; exact le_top
  obtain ⟨w, hw⟩ := Spectral.exists_rep (φ := wt (detPos z) * F) (lt_top_iff_ne_top.2 e)
    fun γ g => by simp [wt_global, l]
  have h1 := hB (Spectral.right z w)
  rw [lintegral_congr_ae (ae_restrict_of_ae ((hw.right z).mono fun g hg => congrArg enorm hg)), ← ofReal_norm_eq_enorm,
    Spectral.norm_right, ofReal_norm_eq_enorm, ← hw.enorm] at h1
  calc _ ≤ ∫⁻ g in Ω, 2 * ‖wt (detPos z) (g * z) * F (g * z)‖ₑ ∂.haar := by
        refine setLIntegral_mono' h.measurableSet fun g hg => ?_
        have := mem_boundedDeterminantSet_iff.1 (hs hg)
        rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two, norm_mul,
          norm_wt, detPos_mul, add_sub_cancel_right]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [le_max_left (1 - |detPos g|) 0, norm_nonneg (F (g * z))]
    _ ≤ 2 * (B * n2 (wt (detPos z) * F)) := by
        rw [lintegral_const_mul' _ _ (by simp)]; gcongr; exact h1
    _ ≤ _ := by push_cast; rw [mul_assoc]; gcongr; exact le_self_add

lemma twisted_global (D : Data E n) (a : ℕ → Place E → ℂ) (y : Fin (n + 1) → Adele E) (γ : GL (Fin (n + 1)) E) (g : GA (n + 1) E) :
    D.twisted a y (global γ * g) = D.twisted a y g := by
  unfold Data.twisted
  symm
  rw [← (Equiv.mulRight γ).tsum_eq]
  simp only [Equiv.coe_mulRight, map_mul, mul_assoc]

end GeneralLinearForms.Arcs.TwistedChainBound
