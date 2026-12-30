import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.AbstractSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.LatticeComparison.GeometricSide

open MeasureTheory Topology Filter
open scoped ENNReal NNReal Classical Pointwise

noncomputable section
namespace GeneralLinearForms.TwistedTrace
open GeneralLinearForms.JacquetLanglandsSteinberg

theorem weight_eq {S Z : Type} [Group S] [Countable S] [MeasurableSpace Z] {μ : Measure Z} (A : S → Z → Z) (hA : ∀ s, MeasurePreserving (A s) μ μ)
    (hi : ∀ s z, A s (A s⁻¹ z) = z) {ω ω' F : Z → ℝ≥0∞} (m1 : Measurable ω) (m2 : Measurable ω') (m3 : Measurable F)
    (h1 : ∀ z, ∑' s, ω (A s z) = 1) (h2 : ∀ z, ∑' s, ω' (A s z) = 1) (hF : ∀ s z, F (A s z) = F z) :
    ∫⁻ z, ω z * F z ∂μ = ∫⁻ z, ω' z * F z ∂μ := by
  have mA := fun s => (hA s).measurable
  calc _ = ∫⁻ z, ∑' s, ω' (A s z) * (ω z * F z) ∂μ := by simp only [ENNReal.tsum_mul_right, h2, one_mul]
    _ = ∑' s, ∫⁻ z, ω (A s⁻¹ z) * (ω' z * F z) ∂μ := by
      rw [lintegral_tsum fun s => Measurable.aemeasurable (by fun_prop)]
      refine tsum_congr fun s => ?_
      rw [← (hA s⁻¹).lintegral_comp (by fun_prop)]
      simp only [hi, hF, mul_left_comm]
    _ = _ := by
      rw [← lintegral_tsum fun s => Measurable.aemeasurable (by fun_prop)]
      refine lintegral_congr fun z => ?_
      rw [ENNReal.tsum_mul_right, show ∑' s, ω (A s⁻¹ z) = 1 from ((Equiv.inv S).tsum_eq fun s => ω (A s z)).trans (h1 z), one_mul]

variable {G G' : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LocallyCompactBorelGroup G] [Group G'] [TopologicalSpace G'] [MeasurableSpace G'] [LocallyCompactBorelGroup G']

theorem unfold_one {Λ X S : Type} [Group Λ] [Countable X] [MulAction Λ X] [Group S] {j : Λ →* G} {D : Set G} (m : Measure G) [m.IsMulLeftInvariant]
    (hD : Exact j D) (σ : S →* Λ) (hσ : Function.Injective σ) (b : X) (hb : ∀ l, l • b = b ↔ ∃ s, σ s = l) {Φ : X → G → ℝ≥0∞} (mΦ : ∀ y, Measurable (Φ y))
    (hΦ : ∀ l y x, Φ (l • y) (j l * x) = Φ y x) : ∃ ω : G → ℝ≥0∞, Measurable ω ∧ (∀ g, ∑' s, ω (j (σ s) * g) = 1) ∧
      ∑' y : MulAction.orbit Λ b, ∫⁻ x in D, Φ y x ∂m = ∫⁻ x, ω x * Φ b x ∂m := by
  choose r hr using fun y : MulAction.orbit Λ b => y.2
  dsimp only at hr
  have mi : ∀ y, Measurable fun g => D.indicator (1 : G → ℝ≥0∞) (j (r y) * g) := fun y =>
    (measurable_one.indicator hD.1).comp (measurable_const_mul _)
  refine ⟨fun g => ∑' y, D.indicator 1 (j (r y) * g), .tsum mi, fun g => ?_, ?_⟩
  · have bij : Function.Bijective fun q : S × MulAction.orbit Λ b => r q.2 * σ q.1 := by
      refine ⟨fun q q' h => ?_, fun l => ?_⟩
      · have e : q.2 = q'.2 := Subtype.ext (by
          have := congrArg (· • b) h
          simpa only [mul_smul, (hb _).2 ⟨_, rfl⟩, hr] using this)
        exact Prod.ext (hσ (by simpa [e] using h)) e
      · obtain ⟨s, hs⟩ := (hb ((r ⟨l • b, l, rfl⟩)⁻¹ * l)).1 (by rw [mul_smul, inv_smul_eq_iff, hr])
        exact ⟨(s, ⟨l • b, l, rfl⟩), by simp [hs]⟩
    obtain ⟨c, hc, hu⟩ := hD.2 g
    have := (Equiv.ofBijective _ bij).tsum_eq fun l => D.indicator (1 : G → ℝ≥0∞) (j l * g)
    rw [ENNReal.tsum_prod', tsum_eq_single c fun l hl => Set.indicator_of_notMem (fun h => hl (hu l h)) _, Set.indicator_of_mem hc] at this
    simpa [mul_assoc] using this
  · simp only [← ENNReal.tsum_mul_right]
    rw [lintegral_tsum fun y => ((mi y).fun_mul (mΦ b)).aemeasurable]
    refine tsum_congr fun y => ?_
    rw [← lintegral_indicator hD.1, ← lintegral_mul_left_eq_self _ (j (r y))]
    refine lintegral_congr fun x => ?_
    by_cases h : j (r y) * x ∈ D <;> simp [h, ← hΦ (r y) b x, hr]

theorem split_orb {Λ X I : Type} [Group Λ] [MulAction Λ X] (b : I → X) (h1 : ∀ p q (l : Λ), l • b p = b q → p = q) (f : X → ℝ≥0∞)
    (h2 : ∀ y, f y ≠ 0 → ∃ (p : I) (l : Λ), l • b p = y) : ∑' y, f y = ∑' p, ∑' y : MulAction.orbit Λ (b p), f y := by
  simp only [tsum_subtype]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun y => ?_
  by_cases h : f y = 0
  · simp [Set.indicator_apply, h]
  obtain ⟨p, l, rfl⟩ := h2 y h
  rw [tsum_eq_single p fun q hq => Set.indicator_of_notMem ?_ _, Set.indicator_of_mem (MulAction.mem_orbit _ l)]
  exact fun ⟨l', h'⟩ => hq (h1 q p (l⁻¹ * l') (by rw [mul_smul, inv_smul_eq_iff]; exact h'))

theorem cell_term {S : Type} [Group S] [Countable S] {m : Measure G} {m' : Measure G'} [m.IsHaarMeasure] [m.IsMulRightInvariant] [m'.IsHaarMeasure]
    {e : G →* G'} (he : Continuous e) {C : Set G'} {a : G' → ℝ≥0} (hC : Cell e C a) {K : Set G} (hK : IsCompact K) (σ : S →* G)
    {ω Φ : G → ℝ≥0∞} {ω' Ψ : G' → ℝ≥0∞} (m1 : Measurable ω) (m2 : Measurable Φ) (m3 : Measurable ω') (m4 : Measurable Ψ)
    (h1 : ∀ g, ∑' s, ω (σ s * g) = 1) (h2 : ∀ g, ∑' s, ω' (e (σ s) * g) = 1) (i1 : ∀ s g, Φ (σ s * g) = Φ g) (i2 : ∀ s g, Ψ (e (σ s) * g) = Ψ g)
    (f1 : ∀ x, ∀ c ∈ C, Ψ (e x * c) = a c • Φ x) (f2 : ∀ g, Ψ g ≠ 0 → ∃ x, ∃ c ∈ C, g = e x * c) :
    (∫⁻ g, ω' g * Ψ g ∂m') * m (e ⁻¹' (e '' K * C))⁻¹ = (∫⁻ g in e '' K * C, a g ∂m') * ∫⁻ x, ω x * Φ x ∂m := by
  set Ω := e '' K * C with hΩ
  have cΩ : IsCompact Ω := (hK.image he).mul hC.cpt
  have mΩ := cΩ.measurableSet
  have me := he.measurable
  have mχ : Measurable (Ω.indicator (1 : G' → ℝ≥0∞)) := measurable_one.indicator mΩ
  have cl : ∀ x, ∀ c ∈ C, ∀ c' ∈ C, e x * c ∈ Ω → e x * c' ∈ Ω := by
    rintro x c hc c' hc' ⟨_, ⟨k, hk, rfl⟩, d, hd, h⟩
    refine ⟨_, ⟨k, hk, rfl⟩, _, hC.cl (k⁻¹ * x) c hc c' hc' ?_, by simp [mul_assoc]⟩
    dsimp only at h
    simpa [mul_assoc, ← h] using hd
  have key := weight_eq (μ := m'.prod m) (fun s => Prod.map (e (σ s) * ·) (σ s * ·))
    (fun s => (measurePreserving_mul_left m' _).prod (measurePreserving_mul_left m _)) (fun s z => by simp [Prod.map])
    (ω := fun z => ω' z.1) (ω' := fun z => ω z.2) (F := fun z => Ψ z.1 * Ω.indicator 1 (e z.2⁻¹ * z.1)) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun z => h2 _) (fun z => h1 _) fun s z => by simp [i2, mul_assoc]
  rw [lintegral_prod _ (Measurable.aemeasurable (by fun_prop)), lintegral_prod_symm _ (Measurable.aemeasurable (by fun_prop))] at key
  calc _ = _ := ?_
    _ = _ := key
    _ = ∫⁻ y, ∫⁻ g, Ω.indicator 1 g * (ω y * Ψ (e y * g)) ∂m' ∂m := lintegral_congr fun y => by
      rw [← lintegral_mul_left_eq_self _ (e y)]
      exact lintegral_congr fun g => by simp [mul_comm, mul_assoc]
    _ = _ := ?_
  · rw [← lintegral_mul_const _ (m3.fun_mul m4)]
    refine lintegral_congr fun g => ?_
    by_cases h : Ψ g = 0
    · simp [h]
    obtain ⟨x, c, hc, rfl⟩ := f2 g h
    simp only [← mul_assoc]
    rw [lintegral_const_mul _ (by fun_prop), ← lintegral_mul_left_eq_self _ x, ← lintegral_indicator_one (me mΩ).inv]
    congr 2 with y
    have : e y⁻¹ * c ∈ Ω ↔ e y⁻¹ * 1 ∈ Ω := ⟨cl _ _ hc _ hC.one, cl _ _ hC.one _ hc⟩
    simp only [map_inv, mul_one] at this
    simp [Set.indicator_apply, this]
  · have ma : AEMeasurable (fun g => (a g : ℝ≥0∞)) (m'.restrict Ω) :=
      ((hC.cont.mono (Set.mul_subset_mul_right (Set.image_subset_range ..))).aemeasurable mΩ).coe_nnreal_ennreal
    rw [lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop)), ← lintegral_mul_const'' _ ma, ← lintegral_indicator mΩ]
    refine lintegral_congr fun g => ?_
    by_cases h : g ∈ Ω
    swap
    · simp [h]
    simp only [Set.indicator_of_mem h, Pi.one_apply, one_mul]
    obtain ⟨_, ⟨k, -, rfl⟩, c, hc, rfl⟩ := h
    rw [weight_eq (fun s => (σ s * ·)) (fun s => measurePreserving_mul_left m _) (fun s z => by simp) m1 (ω' := fun y => ω (y * k⁻¹)) (by fun_prop) m2 h1
      (fun z => by simp only [mul_assoc, h1]) i1, ← lintegral_mul_right_eq_self _ k⁻¹, ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun y => ?_
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel_right, f1 _ c hc, hC.inv _ c hc, ENNReal.smul_def, smul_eq_mul]
    ring

theorem s_orb : St_orb := by
  intro G G' _ _ _ _ _ _ _ _ m m' e C a _ _ _ he hC
  obtain ⟨N, cN, hN⟩ := exists_compact_mem_nhds (1 : G')
  have hK := he.isCompact_preimage (cN.mul hC.cpt.inv)
  set K := e ⁻¹' (N * C⁻¹)
  set Ω := e '' K * C
  have cΩ : IsCompact Ω := (hK.image he.continuous).mul hC.cpt
  have nΩ : Ω ∈ 𝓝 1 := by
    filter_upwards [hN, hC.nhd]
    rintro _ hg ⟨_, ⟨x, rfl⟩, c, hc, rfl⟩
    exact ⟨_, ⟨x, ⟨_, hg, _, Set.inv_mem_inv.2 hc, by simp⟩, rfl⟩, c, hc, rfl⟩
  have ca := hC.cont.mono (show Ω ⊆ _ from Set.mul_subset_mul_right (Set.image_subset_range ..))
  have b0 : m (e ⁻¹' Ω)⁻¹ ≠ 0 := (Measure.measure_pos_of_mem_nhds m (inv_mem_nhds_one _ (he.continuous.continuousAt (by rwa [map_one])))).ne'
  have b1 : m (e ⁻¹' Ω)⁻¹ ≠ ⊤ := (he.isCompact_preimage cΩ).inv.measure_ne_top
  have a1 : ∫⁻ g in Ω, a g ∂m' ≠ ⊤ := by
    obtain ⟨M, hM⟩ := cΩ.bddAbove_image ca
    refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' cΩ.measurableSet (g := fun _ => M) fun g hg => ENNReal.coe_le_coe.2 (hM ⟨g, hg, rfl⟩))
    rw [setLIntegral_const]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top cΩ.measure_ne_top
  have a0 : ∫⁻ g in Ω, a g ∂m' ≠ 0 := fun h => by
    rw [lintegral_eq_zero_iff' (ca.aemeasurable cΩ.measurableSet).coe_nnreal_ennreal, EventuallyEq, ae_restrict_iff' cΩ.measurableSet, ae_iff] at h
    refine (Measure.measure_pos_of_mem_nhds m' (x := 1) ?_).ne' h
    filter_upwards [nΩ, (ca.continuousAt nΩ).eventually_ne hC.pos] with g h1 h2
    simp [h1, h2]
  have c1 := ENNReal.div_ne_top a1 b0
  refine ⟨_, ENNReal.toNNReal_ne_zero.2 ⟨ENNReal.div_ne_zero.2 ⟨a0, b1⟩, c1⟩, ?_⟩
  intro Λ Λ' X X' I _ _ _ _ _ _ _ _ j j' D D' i b b' Φ Φ' hD hD' hi mΦ mΦ' iΦ iΦ' u u' o o' st tt
  rw [ENNReal.coe_toNNReal c1, lintegral_tsum fun y => (mΦ y).aemeasurable, lintegral_tsum fun y => (mΦ' y).aemeasurable,
    split_orb b u _ fun y h => by_contra fun n => h (by simp [show Φ y = 0 from funext fun x => by_contra fun k => n (o y x k)]),
    split_orb b' u' _ fun y h => by_contra fun n => h (by simp [show Φ' y = 0 from funext fun x => by_contra fun k => n (o' y x k)]), ← ENNReal.tsum_mul_left]
  refine tsum_congr fun p => ?_
  obtain ⟨t, t1, t2, t3⟩ := tt p
  let σ := (MulAction.stabilizer Λ (b p)).subtype
  obtain ⟨ω, w1, w2, w3⟩ := unfold_one m hD σ Subtype.val_injective (b p) (fun l => ⟨fun h => ⟨⟨l, h⟩, rfl⟩, fun ⟨s, h⟩ => h ▸ s.2⟩) mΦ iΦ
  obtain ⟨ω', w1', w2', w3'⟩ := unfold_one m' hD' (i.comp σ) (fun s s' h => Subtype.ext (hD.inj (he.injective (by rw [← hi, ← hi]; exact congrArg j' h)))) (b' p)
    (fun l => (st p l).trans ⟨fun ⟨l, h, k⟩ => ⟨⟨l, h⟩, k⟩, fun ⟨s, h⟩ => ⟨s, s.2, h⟩⟩) mΦ' iΦ'
  have cm : ∀ s g, t * (e (j.comp σ s) * g) = j' (i.comp σ s) * (t * g) := fun s g => ((t1 s s.2).left_comm g).trans (by rw [← hi]; rfl)
  have := cell_term (m := m) (m' := m') he.continuous hC hK (j.comp σ) w1 (mΦ (b p)) (ω' := fun g => ω' (t * g)) (Ψ := fun g => Φ' (b' p) (t * g))
    (by fun_prop) (by fun_prop) w2 (fun g => by simp only [cm, w2']) (fun s g => by simpa only [show σ s • b p = b p from s.2] using! iΦ (σ s) (b p) g)
    (fun s g => by simpa only [cm, (st p _).2 ⟨s, s.2, rfl⟩] using! iΦ' (i s) (b' p) (t * g)) t2 t3
  rw [w3, w3', ← lintegral_mul_left_eq_self _ t, ← ENNReal.mul_left_inj b0 b1, this, mul_right_comm, ENNReal.div_mul_cancel b0 b1]

end GeneralLinearForms.TwistedTrace
