import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.GaussExpansion
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.LatticeCoverIntegrals
section grp
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {N : Subgroup G}
def Md (ν : Measure N) (t : G) (c : ℝ≥0) : Prop := ∀ φ : G → ℝ≥0∞, Measurable φ →
  ∫⁻ a, φ (t⁻¹ * a.1 * t) ∂ν = c * ∫⁻ a, φ a.1 ∂ν
theorem exists_isConjugationModulus (hN : IsClosed (N : Set G)) (ν : Measure N) [ν.IsHaarMeasure] {t : G}
    (h : ∀ u, u ∈ N ↔ t⁻¹ * u * t⁻¹⁻¹ ∈ N) : ∃ c, c ≠ 0 ∧ Md ν t c := by
  have := locallyCompactSpace_closed_subgroup hN
  have : (ν.map (conjSubgroupEquiv₂ t⁻¹ h)).IsHaarMeasure := (conjSubgroupEquiv₂ t⁻¹ h).isHaarMeasure_map ν
  obtain ⟨c, hc, e⟩ := haar_eq_smul (ν.map (conjSubgroupEquiv₂ t⁻¹ h)) ν
  refine ⟨c, hc, fun φ hφ => ?_⟩
  have := lintegral_map (μ := ν) (f := fun a : N => φ a.1) (hφ.comp measurable_subtype_coe)
    (conjSubgroupEquiv₂ t⁻¹ h).continuous.measurable
  rw [show ν.map (conjSubgroupEquiv₂ t⁻¹ h).toHomeomorph = c • ν from e, lintegral_smul_measure] at this
  rw [ENNReal.smul_def, smul_eq_mul] at this
  rw [this]
  exact lintegral_congr fun a => by simp [conjSubgroupEquiv₂]
theorem Md.mul {ν : Measure N} {t t' c c'} (h : Md ν t c) (h' : Md ν t' c') : Md ν (t * t') (c * c') := by
  intro φ hφ
  have := h (fun g => φ (t'⁻¹ * g * t')) (hφ.comp (by fun_prop))
  simp only [_root_.mul_inv_rev, mul_assoc] at this ⊢
  rw [this]
  have := h' φ hφ
  simp only [mul_assoc] at this
  rw [this, ENNReal.coe_mul, mul_assoc]
theorem exists_test (hN : IsClosed (N : Set G)) (ν : Measure N) [ν.IsHaarMeasure] :
    ∃ K : Set G, IsCompact K ∧ ν {a | a.1 ∈ K} ≠ 0 ∧ ν {a | a.1 ∈ K} ≠ ⊤ := by
  obtain ⟨K, hK, h1⟩ := exists_compact_mem_nhds (1 : G)
  refine ⟨K, hK, (Measure.measure_pos_of_mem_nhds ν (x := 1) ?_).ne',
    (hN.isClosedEmbedding_subtypeVal.isCompact_preimage hK).measure_lt_top.ne⟩
  exact continuous_subtype_val.continuousAt.preimage_mem_nhds h1
theorem Md.uniq (hN : IsClosed (N : Set G)) {ν : Measure N} [ν.IsHaarMeasure] {t c c'} (h : Md ν t c)
    (h' : Md ν t c') : c = c' := by
  obtain ⟨K, hK, h0, h1⟩ := exists_test hN ν
  have hm : Measurable (K.indicator (1 : G → ℝ≥0∞)) := measurable_one.indicator hK.measurableSet
  have e := (h _ hm).symm.trans (h' _ hm)
  have : ∫⁻ a : N, K.indicator (1 : G → ℝ≥0∞) a.1 ∂ν = ν {a | a.1 ∈ K} :=
    lintegral_indicator_one (s := {a : N | a.1 ∈ K}) (hK.measurableSet.preimage measurable_subtype_coe)
  rw [this] at e
  exact_mod_cast (ENNReal.mul_left_inj h0 h1).1 e
theorem exists_mod (hN : IsClosed (N : Set G)) (ν : Measure N) [ν.IsHaarMeasure] {T : Type} [Group T]
    (τ : T →* G) (h : ∀ t, ∀ u ∈ N, τ t * u * (τ t)⁻¹ ∈ N) :
    ∃ Δ : T →* ℝ≥0, ∀ t, Δ t ≠ 0 ∧ Md ν (τ t) (Δ t) := by
  have : ∀ t, ∃ c, c ≠ 0 ∧ Md ν (τ t) c := fun t => exists_isConjugationModulus hN ν fun u =>
    ⟨fun hu => by simpa using h t⁻¹ u hu, fun hu => by simpa [mul_assoc] using h t _ hu⟩
  choose c h0 hc using this
  refine ⟨⟨⟨c, ?_⟩, fun s t => (hc _).uniq hN (by rw [map_mul]; exact (hc s).mul (hc t))⟩,
    fun t => ⟨h0 t, hc t⟩⟩
  exact (hc 1).uniq hN fun φ _ => by simp
theorem bruhat_bd (hN : IsClosed (N : Set G)) (ν : Measure N) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (μ : Measure G) [μ.IsHaarMeasure] {β : G → ℝ≥0} (hβ : Continuous β) (hβ1 : ∀ x, ∫⁻ a, β (a.1 * x) ∂ν = 1)
    {Λ : Type} [Countable Λ] (t : Λ → G) (c : Λ → ℝ≥0) (hc : ∀ l, c l ≠ 0 ∧ Md ν (t l) (c l))
    {Ω : Set G} (hΩ : IsCompact Ω) (w : G → ℝ≥0∞) (m : Λ → ℝ≥0)
    (hw : ∀ g, ∃ l, ∃ x ∈ N, ∃ y ∈ Ω, g = x * t l * y ∧ w g ≤ m l) (hs : Summable fun l => m l / c l) :
    ∫⁻ g, β g * w g ∂μ < ⊤ := by
  have := locallyCompactSpace_closed_subgroup hN
  have := haar_inv_of_right ν
  obtain ⟨K, hK, h0, h1⟩ := exists_test hN ν
  set ν0 := ν {a | a.1 ∈ K}
  have hΩ' := hK.mul hΩ
  set χ : G → ℝ≥0∞ := (K * Ω).indicator 1
  have hχ : Measurable χ := measurable_one.indicator hΩ'.measurableSet
  let h : Λ → G → ℝ≥0∞ := fun l g => ∫⁻ a : N, χ ((t l)⁻¹ * a.1 * g) ∂ν
  have hj (l) : Measurable fun p : G × N => χ ((t l)⁻¹ * p.2.1 * p.1) := hχ.comp (by fun_prop)
  have hh (l) : Measurable (h l) := (hj l).lintegral_prod_right'
  have hβm : Measurable fun g => (β g : ℝ≥0∞) := hβ.measurable.coe_nnreal_ennreal
  have e1 (l) : ∫⁻ g, β g * h l g ∂μ = μ (K * Ω) := by
    calc ∫⁻ g, β g * h l g ∂μ = ∫⁻ g, ∫⁻ a : N, β g * χ ((t l)⁻¹ * a.1 * g) ∂ν ∂μ :=
          lintegral_congr fun g => (lintegral_const_mul _ (hχ.comp (by fun_prop))).symm
      _ = ∫⁻ a : N, ∫⁻ g, β g * χ ((t l)⁻¹ * a.1 * g) ∂μ ∂ν :=
          lintegral_lintegral_swap ((hβm.comp measurable_fst).mul (hj l)).aemeasurable
      _ = ∫⁻ a : N, ∫⁻ g, β ((a⁻¹).1 * g) * χ ((t l)⁻¹ * g) ∂μ ∂ν := lintegral_congr fun a => by
          rw [← lintegral_mul_left_eq_self _ (a.1)⁻¹]; simp [mul_assoc]
      _ = ∫⁻ g, ∫⁻ a : N, β ((a⁻¹).1 * g) * χ ((t l)⁻¹ * g) ∂ν ∂μ :=
          lintegral_lintegral_swap ((hβm.comp (by fun_prop)).mul (hχ.comp (by fun_prop))).aemeasurable
      _ = ∫⁻ g, χ ((t l)⁻¹ * g) ∂μ := lintegral_congr fun g => by
          rw [lintegral_mul_const _ (f := fun a : N => (β ((a⁻¹).1 * g) : ℝ≥0∞)) (hβm.comp (by fun_prop)),
            lintegral_inv_eq_self (fun a : N => (β (a.1 * g) : ℝ≥0∞)), hβ1, one_mul]
      _ = μ (K * Ω) := by
          rw [lintegral_mul_left_eq_self χ, lintegral_indicator_one hΩ'.measurableSet]
  have e2 (g) : w g ≤ ∑' l, (m l / c l : ℝ≥0) * ν0⁻¹ * h l g := by
    obtain ⟨l, x, hx, y, hy, rfl, hw⟩ := hw g
    refine hw.trans (le_trans ?_ (ENNReal.le_tsum l))
    have a1 : h l (x * t l * y) = c l * ∫⁻ a : N, χ (a.1 * y) ∂ν := by
      rw [← (hc l).2 (fun g => χ (g * y)) (hχ.comp (by fun_prop)),
        ← lintegral_mul_right_eq_self (fun a : N => χ ((t l)⁻¹ * a.1 * t l * y)) ⟨x, hx⟩]
      simp [h, mul_assoc]
    have a2 : ν0 ≤ ∫⁻ a : N, χ (a.1 * y) ∂ν := by
      refine (lintegral_indicator_one (s := {a : N | a.1 ∈ K})
        (hK.measurableSet.preimage measurable_subtype_coe)).ge.trans ?_
      refine lintegral_mono fun a => ?_
      by_cases ha : a.1 ∈ K
      · rw [indicator_of_mem (by exact ha)]
        exact (indicator_of_mem (mul_mem_mul ha hy) (1 : G → ℝ≥0∞)).ge
      · rw [indicator_of_notMem (by exact ha)]; exact zero_le
    rw [a1]
    calc (m l : ℝ≥0∞) = (m l / c l : ℝ≥0) * ν0⁻¹ * (c l * ν0) := by
          rw [mul_mul_mul_comm, ENNReal.inv_mul_cancel h0 h1, mul_one, ← ENNReal.coe_mul,
            div_mul_cancel₀ _ (hc l).1]
      _ ≤ _ := by gcongr
  calc ∫⁻ g, β g * w g ∂μ ≤ ∫⁻ g, ∑' l, (m l / c l : ℝ≥0) * ν0⁻¹ * (β g * h l g) ∂μ :=
        lintegral_mono fun g => by
          refine (mul_le_mul_right (e2 g) _).trans_eq ?_
          rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun l => by ring
    _ = ∑' l, (m l / c l : ℝ≥0) * (ν0⁻¹ * μ (K * Ω)) := by
        have hb (l) : Measurable fun g => β g * h l g := hβm.mul (hh l)
        rw [lintegral_tsum fun l => ((hb l).const_mul _).aemeasurable]
        exact tsum_congr fun l => by rw [lintegral_const_mul _ (hb l), e1, mul_assoc]
    _ < ⊤ := by
        rw [ENNReal.tsum_mul_right]
        exact ENNReal.mul_lt_top (ENNReal.tsum_coe_ne_top_iff_summable.2 hs).lt_top
          (ENNReal.mul_lt_top (ENNReal.inv_ne_top.2 h0).lt_top hΩ'.measure_lt_top)
end grp
theorem summable_zpow_div_one_add_zpow_pow {y b : ℝ} (hy : 1 < y) (hb : 1 < b) : ∃ A : ℕ, ∀ A' ≥ A,
    Summable fun k : ℤ => y ^ k / (1 + b ^ k) ^ A' := by
  obtain ⟨A, hA⟩ := pow_unbounded_of_one_lt y hb
  have b0 : 0 < b := by linarith
  refine ⟨A, fun A' h => Summable.of_nat_of_neg ?_ ?_⟩
  · have hlt : y < b ^ A' := hA.trans_le (pow_le_pow_right₀ hb.le h)
    refine (summable_geometric_of_lt_one (r := y / b ^ A') (by positivity)
      ((div_lt_one (by positivity)).2 hlt)).of_nonneg_of_le (fun k => by positivity) fun k => ?_
    rw [zpow_natCast, zpow_natCast, div_pow, ← pow_mul, mul_comm, pow_mul]
    gcongr; linarith
  · refine (summable_geometric_of_lt_one (r := y⁻¹) (by positivity)
      (inv_lt_one_of_one_lt₀ hy)).of_nonneg_of_le (fun k => by positivity) fun k => ?_
    rw [zpow_neg, zpow_natCast, inv_pow]
    exact div_le_self (by positivity) (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
theorem summable_prod_zpow_div_one_add_zpow_pow {I : Type} [Fintype I] {y b : I → ℝ} (hy : ∀ i, 1 < y i) (hb : ∀ i, 1 < b i) : ∃ A : ℕ,
    Summable fun k : I → ℤ => ∏ i, y i ^ k i / (1 + b i ^ k i) ^ A := by
  choose A hA using fun i => summable_zpow_div_one_add_zpow_pow (hy i) (hb i)
  have p (i) (k : ℤ) : 0 ≤ y i ^ k / (1 + b i ^ k) ^ (∑ i, A i) := by
    have := hy i; have := hb i
    have : 0 < y i := by linarith
    have : 0 < b i := by linarith
    positivity
  refine ⟨∑ i, A i, (CellEstimates.summable_pi_prod (fun k => ∑ i, y i ^ k / (1 + b i ^ k) ^ (∑ i, A i))
    (fun k => Finset.sum_nonneg fun i _ => p i k) (summable_sum fun i _ => hA i _
      (Finset.single_le_sum (f := A) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))) I).of_nonneg_of_le
    (fun k => Finset.prod_nonneg fun i _ => p i _) fun k => Finset.prod_le_prod₀ (fun i _ => p i _) fun i _ =>
      Finset.single_le_sum (f := fun j => y j ^ k i / (1 + b j ^ k i) ^ (∑ i, A i)) (fun j _ => p j _)
        (Finset.mem_univ i)⟩
theorem prod_bd {I X : Type} [Fintype I] {e : X → ℝ} {x : I → X → ℝ} (he : ∀ g, 0 ≤ e g) (hx : ∀ i g, 0 ≤ x i g)
    (h0 : ∃ C, ∀ g, e g ≤ C) (h : ∀ i (A : ℕ), ∃ C, ∀ g, e g * x i g ^ A ≤ C) (A : ℕ) :
    ∃ C, ∀ g, e g * ∏ i, (1 + x i g) ^ A ≤ C := by
  obtain ⟨C0, h0⟩ := h0
  set D := A * Fintype.card I
  choose C hC using fun i => h i D
  refine ⟨2 ^ D * (C0 + ∑ i, C i), fun g => ?_⟩
  have key : ∃ m : ℝ, 1 ≤ m ∧ (∀ i, x i g ≤ m) ∧ m ^ D ≤ 1 + ∑ i, x i g ^ D := by
    have s0 : 0 ≤ ∑ i, x i g ^ D := Finset.sum_nonneg fun i _ => pow_nonneg (hx i g) _
    by_cases h : ∀ i, x i g ≤ 1
    · exact ⟨1, le_rfl, h, by simpa using s0⟩
    · push Not at h
      obtain ⟨j, hj⟩ := h
      obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (x · g) ⟨j, Finset.mem_univ _⟩
      refine ⟨x i g, hj.le.trans (hi j (Finset.mem_univ _)), fun k => hi k (Finset.mem_univ _), ?_⟩
      have := Finset.single_le_sum (f := fun i => x i g ^ D) (fun i _ => pow_nonneg (hx i g) _) (Finset.mem_univ i)
      linarith
  obtain ⟨m, h1, h2, h3⟩ := key
  have : ∏ i, (1 + x i g) ^ A ≤ 2 ^ D * m ^ D := by
    rw [← mul_pow, pow_mul, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun i _ => pow_nonneg (by linarith [hx i g]) _) fun i _ =>
      pow_le_pow_left₀ (by linarith [hx i g]) (by linarith [h2 i]) _
  calc _ ≤ e g * (2 ^ D * (1 + ∑ i, x i g ^ D)) := mul_le_mul_of_nonneg_left (this.trans (by gcongr)) (he g)
    _ = 2 ^ D * (e g + ∑ i, e g * x i g ^ D) := by rw [← Finset.mul_sum]; ring
    _ ≤ _ := by gcongr with i; exacts [h0 g, hC i g]
theorem holo {X : Type} [MeasurableSpace X] {μ : Measure X} {u : X → ℂ} {H : X → ℝ} (hu : AEStronglyMeasurable u μ)
    (hH : Measurable H) (h0 : ∀ g, 0 < H g) {x : ℝ} (hi : ∀ σ, x < σ → Integrable (fun g => ‖u g‖ * H g ^ σ) μ) :
    DifferentiableOn ℂ (fun s : ℂ => ∫ g, u g * (H g : ℂ) ^ s ∂μ) {s | x < s.re} := by
  intro s hs
  obtain ⟨ε, hε, hx⟩ : ∃ ε > (0 : ℝ), x < s.re - 2 * ε := ⟨(s.re - x) / 3, by simpa using hs, by
    have : x < s.re := hs
    linarith⟩
  have hm (z : ℂ) : AEStronglyMeasurable (fun g => (H g : ℂ) ^ z) μ :=
    ((Complex.measurable_ofReal.comp hH).pow_const z).aestronglyMeasurable
  have hn (z : ℂ) (g) : ‖u g * (H g : ℂ) ^ z‖ = ‖u g‖ * H g ^ z.re := by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (h0 g)]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (s := Metric.ball s ε)
    (F := fun z g => u g * (H g : ℂ) ^ z) (F' := fun z g => u g * ((H g : ℂ) ^ z * Complex.log (H g)))
    (bound := fun g => ε⁻¹ * (‖u g‖ * H g ^ (s.re + 2 * ε) + ‖u g‖ * H g ^ (s.re - 2 * ε)))
    (Metric.ball_mem_nhds s hε) (.of_forall fun z => hu.mul (hm z))
    ((hi s.re hs).mono' (hu.mul (hm s)) (.of_forall fun g => (hn s g).le))
    (hu.mul ((hm s).mul (Complex.measurable_ofReal.comp hH).clog.aestronglyMeasurable))
    (.of_forall fun g z hz => ?_) (((hi _ (by linarith)).add (hi _ hx)).const_mul _)
    (.of_forall fun g z _ => ?_)).2.differentiableAt.differentiableWithinAt
  · have hz' : |z.re - s.re| < ε := (Complex.abs_re_le_norm (z - s)).trans_lt (by simpa [dist_eq_norm] using hz)
    rw [← mul_assoc, norm_mul, hn, ← Complex.ofReal_log (h0 g).le, Complex.norm_real, Real.norm_eq_abs,
      ← mul_add, mul_left_comm, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simp only [Real.rpow_def_of_pos (h0 g)]
    set l := Real.log (H g)
    rw [le_inv_mul_iff₀ hε]
    obtain ⟨z1, z2⟩ := abs_lt.1 hz'
    have k (a : ℝ) : a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
    rcases le_total 0 l with hl | hl
    · rw [abs_of_nonneg hl]
      calc ε * (Real.exp (l * z.re) * l) ≤ Real.exp (l * z.re) * Real.exp (ε * l) := by
            rw [mul_left_comm]; gcongr; exact k _
        _ ≤ Real.exp (l * (s.re + 2 * ε)) := by rw [← Real.exp_add]; gcongr; nlinarith
        _ ≤ _ := le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos hl]
      calc ε * (Real.exp (l * z.re) * -l) ≤ Real.exp (l * z.re) * Real.exp (ε * -l) := by
            rw [mul_left_comm]; gcongr; exact k _
        _ ≤ Real.exp (l * (s.re - 2 * ε)) := by rw [← Real.exp_add]; gcongr; nlinarith
        _ ≤ _ := le_add_of_nonneg_left (Real.exp_pos _).le
  · simpa using ((hasDerivAt_id z).const_cpow (c := (H g : ℂ)) (.inl (by exact_mod_cast (h0 g).ne'))).const_mul (u g)
end SymplecticTransfer.LatticeCoverIntegrals
