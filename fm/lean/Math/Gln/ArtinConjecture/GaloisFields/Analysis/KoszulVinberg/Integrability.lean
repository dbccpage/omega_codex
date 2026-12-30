import Gln.ArtinConjecture.GaloisFields.Analysis.KoszulVinberg.Defs

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinGaloisProofs.KoecherVinbergIntegrable
open Classical Pointwise ArtinGalois.TFan ArtinGalois.TFanR Filter Topology MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma isCompact_base (Ω : Set E) : IsCompact (closure Ω ∩ Metric.sphere (0 : E) 1) :=
  (isCompact_sphere (0 : E) 1).inter_left isClosed_closure

lemma smul_mem_closure {Ω : Set E} (h : OpenCone Ω) {x : E} (hx : x ∈ closure Ω) {t : ℝ} (ht : 0 < t) :
    t • x ∈ closure Ω :=
  map_mem_closure (continuous_const_smul t) hx fun y hy => h.2.2.2.2.1 y hy t ht

lemma zero_mem_closure {Ω : Set E} (h : OpenCone Ω) : (0 : E) ∈ closure Ω := by
  obtain ⟨x, hx⟩ := h.2.2.1
  have ht : Tendsto (fun t : ℝ => t • x) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => t • x) (𝓝 0) (𝓝 ((0 : ℝ) • x)) :=
      (continuous_id.smul continuous_const).tendsto 0
    rw [zero_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with t ht using h.2.2.2.2.1 x hx t ht

lemma mem_openDualCone_of_base {Ω : Set E} (h : OpenCone Ω) {ξ : E}
    (hb : ∀ y ∈ closure Ω ∩ Metric.sphere (0 : E) 1, 0 < inner ℝ ξ y) : ξ ∈ openDualCone Ω := by
  intro x hx hx0
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have := hb (‖x‖⁻¹ • x) ⟨smul_mem_closure h hx (inv_pos.2 hn), by
    simp [norm_smul, hn.ne']⟩
  rw [real_inner_smul_right] at this
  exact (mul_pos_iff_of_pos_left (inv_pos.2 hn)).1 this

lemma ne_zero_of_base {Ω : Set E} {y : E} (hy : y ∈ closure Ω ∩ Metric.sphere (0 : E) 1) : y ≠ 0 :=
  Metric.ne_of_mem_sphere hy.2 one_ne_zero

lemma isOpen_openDualCone {Ω : Set E} (h : OpenCone Ω) : IsOpen (openDualCone Ω) := by
  rw [isOpen_iff_eventually]
  intro ξ hξ
  have : ∀ᶠ η in 𝓝 ξ, ∀ y ∈ closure Ω ∩ Metric.sphere (0 : E) 1, 0 < inner ℝ η y := by
    refine (isCompact_base Ω).eventually_forall_of_forall_eventually fun y hy => ?_
    exact (continuous_fst.inner continuous_snd).continuousAt.eventually
      (isOpen_Ioi.mem_nhds (hξ y hy.1 (ne_zero_of_base hy)))
  exact this.mono fun η hη => mem_openDualCone_of_base h hη

lemma exists_nonneg_pos {Ω : Set E} (h : OpenCone Ω) {x : E} (hx : x ∈ closure Ω) (hx0 : x ≠ 0) :
    ∃ ξ : E, (∀ c ∈ closure Ω, 0 ≤ inner ℝ ξ c) ∧ 0 < inner ℝ ξ x := by
  have hnx : -x ∉ closure Ω := fun hn => hx0 (h.2.2.2.2.2 x hx hn)
  obtain ⟨f, u, hfu, huf⟩ := geometric_hahn_banach_point_closed h.2.1.closure isClosed_closure hnx
  have hu : u < 0 := by simpa using huf 0 (zero_mem_closure h)
  have hnn : ∀ c ∈ closure Ω, 0 ≤ f c := by
    intro c hc
    by_contra hneg
    rw [not_le] at hneg
    have := huf _ (smul_mem_closure h hc (div_pos_of_neg_of_neg hu hneg))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg.ne] at this
    exact lt_irrefl _ this
  refine ⟨(InnerProductSpace.toDual ℝ E).symm f, fun c hc => ?_, ?_⟩
  · rw [InnerProductSpace.toDual_symm_apply]
    exact hnn c hc
  · rw [InnerProductSpace.toDual_symm_apply]
    rw [map_neg] at hfu
    linarith

lemma openDualCone_nonempty {Ω : Set E} (h : OpenCone Ω) : (openDualCone Ω).Nonempty := by
  have hw : ∀ y : {y // y ∈ closure Ω ∩ Metric.sphere (0 : E) 1},
      ∃ ξ : E, (∀ c ∈ closure Ω, 0 ≤ inner ℝ ξ c) ∧ 0 < inner ℝ ξ (y : E) :=
    fun y => exists_nonneg_pos h y.2.1 (ne_zero_of_base y.2)
  choose w hwn hwp using hw
  obtain ⟨s, hs⟩ := (isCompact_base Ω).elim_finite_subcover
    (fun y => {z : E | 0 < inner ℝ (w y) z})
    (fun y => isOpen_lt continuous_const (continuous_const.inner continuous_id))
    (fun z hz => Set.mem_iUnion.2 ⟨⟨z, hz⟩, hwp ⟨z, hz⟩⟩)
  refine ⟨∑ y ∈ s, w y, mem_openDualCone_of_base h fun z hz => ?_⟩
  obtain ⟨y, hy, hyz⟩ : ∃ y ∈ s, 0 < inner ℝ (w y) z := by
    simpa only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] using hs hz
  rw [sum_inner]
  exact Finset.sum_pos' (fun i _ => hwn i z hz.1) ⟨y, hy, hyz⟩

lemma exists_lower_bound {Ω : Set E} (h : OpenCone Ω) {x : E} (hx : x ∈ Ω) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ξ ∈ openDualCone Ω, δ * ‖ξ‖ ≤ inner ℝ ξ x := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 h.1 x hx
  refine ⟨ε / 2, by linarith, fun ξ hξ => ?_⟩
  rcases eq_or_ne ξ 0 with rfl | hξ0
  · simp
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ0
  have hmem : x - (ε / 2 / ‖ξ‖) • ξ ∈ Ω := hball (by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), div_mul_cancel₀ _ hn.ne']
    linarith)
  have := hξ _ (subset_closure hmem) (fun e => h.2.2.2.1 (e ▸ hmem))
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at this
  have e : ε / 2 / ‖ξ‖ * ‖ξ‖ ^ 2 = ε / 2 * ‖ξ‖ := by field_simp
  linarith

lemma integrable_exp_neg_norm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure] {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun y : F => Real.exp (-(δ * ‖y‖))) μ := by
  set m : ℕ := Module.finrank ℝ F + 1 with hm
  have hI : Integrable (fun y : F => (1 + ‖y‖) ^ (-(m : ℝ))) μ :=
    integrable_one_add_norm (by rw [hm]; push_cast; linarith)
  refine (hI.const_mul ((m.factorial : ℝ) / δ ^ m * Real.exp δ)).mono'
    (by fun_prop) (Eventually.of_forall fun y => ?_)
  have hy : (0 : ℝ) < 1 + ‖y‖ := by positivity
  have h1 := Real.pow_div_factorial_le_exp (x := δ * (1 + ‖y‖)) (by positivity) m
  rw [mul_pow, div_le_iff₀ (by positivity)] at h1
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.rpow_neg hy.le, Real.rpow_natCast, Real.exp_neg,
    div_mul_eq_mul_div, ← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (Real.exp_pos _)]
  calc δ ^ m * (1 + ‖y‖) ^ m ≤ Real.exp (δ * (1 + ‖y‖)) * m.factorial := h1
    _ = Real.exp (δ * ‖y‖) * ((m.factorial : ℝ) * Real.exp δ) := by
      rw [mul_add, mul_one, Real.exp_add]; ring

end ArtinGaloisProofs.KoecherVinbergIntegrable

open ArtinGalois.TFan ArtinGalois.TFanR MeasureTheory ArtinGaloisProofs.KoecherVinbergIntegrable in
theorem ArtinGalois.TFanR.koszulVinbergIntegrable_holds : ArtinGalois.TFanR.KoszulVinbergIntegrable := by
  unfold ArtinGalois.TFanR.KoszulVinbergIntegrable
  intro E _ _ _ Ω h x hx
  obtain ⟨δ, hδ, hb⟩ := exists_lower_bound h hx
  set S : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := (coord E).symm ⁻¹' openDualCone Ω with hS
  have hopen : IsOpen S := (isOpen_openDualCone h).preimage (coord E).symm.continuous
  have hne : S.Nonempty := by
    obtain ⟨ξ, hξ⟩ := openDualCone_nonempty h
    exact ⟨coord E ξ, by simpa [hS] using hξ⟩
  have hint : IntegrableOn (fun y => Real.exp (-inner ℝ ((coord E).symm y) x)) S := by
    refine Integrable.mono' ((integrable_exp_neg_norm volume hδ).integrableOn)
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem hopen.measurableSet] with y hy
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have := hb _ hy
    rw [LinearIsometryEquiv.norm_map] at this
    exact Real.exp_le_exp.2 (by linarith)
  refine ⟨hint, ?_⟩
  unfold kv
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun y => (Real.exp_pos _).le) hint]
  have hsupp : Function.support (fun y => Real.exp (-inner ℝ ((coord E).symm y) x)) = Set.univ :=
    Set.eq_univ_of_forall fun y => (Real.exp_pos _).ne'
  rw [hsupp, Set.univ_inter]
  exact hopen.measure_pos volume hne
