import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.LatticeComparison.KernelVectors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.LatticeComparison.QuotientMeasure

open MeasureTheory Topology Filter
open scoped ComplexConjugate ENNReal InnerProductSpace Classical Pointwise

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg
variable {G Λ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LocallyCompactBorelGroup G] [Group Λ] [Countable Λ]
  {j : Λ →* G} {m : Measure G} {D : Set G} {h : G → ℂ}

theorem Disc.ker_cont (d : Disc j) (c : Continuous h) (s : HasCompactSupport h) (x : G) : Continuous (ker j h x) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨L, hL, hp⟩ := exists_compact_mem_nhds p
  obtain ⟨S, hS⟩ := fin_terms d (isCompact_singleton (x := x)) hL s
  refine (show Continuous fun y => ∑ γ ∈ S, conj (h (x⁻¹ * j γ * y)) by fun_prop).continuousAt.congr ?_
  filter_upwards [hp] with y hy
  exact (tsum_eq_sum fun γ hγ => by rw [image_eq_zero_of_notMem_tsupport (hS x rfl y hy γ hγ), map_zero]).symm

theorem Disc.ker_bound (d : Disc j) (c : Continuous h) (s : HasCompactSupport h) (x : G) : ∃ C : NNReal, ∀ y, ∑' γ, ‖h (x⁻¹ * j γ * y)‖ₑ ≤ C := by
  obtain ⟨B, hB⟩ := c.bounded_above_of_compact_support s
  obtain ⟨C, hC⟩ := sum_bdd d ((IsCompact.smul x s).insert x) s hB fun t => image_eq_zero_of_notMem_tsupport
  refine ⟨C, fun y => ?_⟩
  by_cases h0 : ∀ γ, h (x⁻¹ * j γ * y) = 0
  · simp [h0]
  obtain ⟨δ, hδ⟩ := not_forall.1 h0
  rw [← (Equiv.mulRight δ).tsum_eq]
  simpa [mul_assoc] using hC x (.inl rfl) (j δ * y) (.inr ⟨_, subset_tsupport _ hδ, by simp [mul_assoc]⟩)

theorem side_of_bound (hm : m.IsHaarMeasure ∧ m.IsMulRightInvariant) (ex : Exact j D) (d : Disc j) (fin : m D ≠ ⊤) (c : Continuous h)
    (s : HasCompactSupport h) {C : ℝ≥0∞} (hC : C ≠ ⊤) (b : ∀ x, ‖∫ g, h g * ker j h x (x * g) ∂m‖ₑ ≤ C * ∫⁻ y in D, ‖ker j h x y‖ₑ ∂m) :
    Side j m D h := by
  have := hm.1
  have : IsFiniteMeasure (m.restrict D) := isFiniteMeasure_restrict.2 fin
  have hV : C * m D ^ (1 / 2 : ℝ) ≠ ⊤ := by finiteness
  refine ⟨hm, ex, d, fin, ⟨c, s⟩, (C * m D ^ (1 / 2 : ℝ)).toNNReal, fun x => ?_⟩
  obtain ⟨M, hM⟩ := d.ker_bound c s x
  have cf := d.ker_cont c s x
  have iv := fun γ => ker_right (j := j) (h := h) γ x
  have b := b x
  have ef : ∀ y, ∑' γ, h (x⁻¹ * j γ * y) = conj (ker j h x y) := fun y => by simp [ker, ← Complex.conj_tsum]
  have hb : ∀ y, ‖ker j h x y‖ₑ ≤ M := fun y => enorm_tsum_le_tsum_enorm.trans (by simpa [enorm] using hM y)
  generalize ker j h x = f at *
  have l2 : MemLp f 2 (m.restrict D) := .of_bound cf.aestronglyMeasurable M (.of_forall fun y => ENNReal.coe_le_coe.1 (hb y))
  have h2 : Integrable (fun y => h (x⁻¹ * y) * f y) m :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (s.comp_homeomorph (.mulLeft x⁻¹)).mul_right
  have fi : ∑' γ, ∫⁻ y in D, ‖h (x⁻¹ * j γ * y) * f y‖ₑ ∂m ≠ ∞ := by
    simpa only [HasFiniteIntegral, ex.unfold.1, iv, mul_assoc, lt_top_iff_ne_top] using h2.2
  have e : ∫ g, h g * f (x * g) ∂m = ⟪l2.toLp f, l2.toLp f⟫_ℂ := by
    rw [← integral_mul_left_eq_self _ x⁻¹]
    simp only [mul_inv_cancel_left]
    rw [ex.unfold.2.1 _ h2]
    simp only [iv, ← mul_assoc]
    rw [← integral_tsum (fun γ => Continuous.aestronglyMeasurable (by fun_prop)) fi, L2.inner_def]
    refine integral_congr_ae (l2.coeFn_toLp.mono fun y e1 => ?_)
    simp only [e1, tsum_mul_right, ef]
    simp [Complex.conj_mul']
  have e2 : ‖⟪l2.toLp f, l2.toLp f⟫_ℂ‖ₑ = eLpNorm f 2 (m.restrict D) * eLpNorm f 2 (m.restrict D) := by
    rw [inner_self_eq_norm_sq_to_K, sq, enorm_mul, ← Lp.enorm_toLp l2]
    generalize l2.toLp f = v
    simp [enorm]
  have l1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := m.restrict D) one_le_two cf.aestronglyMeasurable
  rw [e, e2, ← eLpNorm_one_eq_lintegral_enorm cf.aestronglyMeasurable] at b
  rw [ENNReal.coe_toNNReal hV]
  by_cases h0 : eLpNorm f 2 (m.restrict D) = 0
  · simp [h0]
  refine (ENNReal.mul_le_mul_iff_right h0 l2.ne).1 (b.trans ?_)
  rw [mul_left_comm]
  gcongr
  refine l1.trans_eq ?_
  norm_num

theorem mean {X : Type} [TopologicalSpace X] [SecondCountableTopology X] [T2Space X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) {A : Set X} (hA : IsCompact A)
    [IsLocallyFiniteMeasure μ] (m1 : μ A = 1) [m.IsHaarMeasure] [m.IsMulRightInvariant] {p : X → G} {w : X → ℂ} (cp : Continuous p) (cw : Continuous w)
    (c : Continuous h) (s : HasCompactSupport h) {H : G → ℂ} (e : ∀ y, H y = ∫ t in A, h (y * p t) * w t ∂μ) :
    Continuous H ∧ HasCompactSupport H ∧ (∀ y, H y ≠ 0 → ∃ t, h (y * p t) ≠ 0) ∧
      ∀ F : G → ℂ, Continuous F → (∀ t y, F (y * p t) = w t * F y) → ∫ y, H y * F y ∂m = ∫ y, h y * F y ∂m := by
  obtain rfl := funext e
  have : IsProbabilityMeasure (μ.restrict A) := ⟨by simpa using m1⟩
  have hK : IsCompact (tsupport h * (p '' A)⁻¹) := s.isCompact.mul (hA.image cp).inv
  have z : ∀ y ∉ tsupport h * (p '' A)⁻¹, ∀ t ∈ A, h (y * p t) = 0 := fun y hy t ht => image_eq_zero_of_notMem_tsupport fun h1 =>
    hy ⟨_, h1, (p t)⁻¹, Set.inv_mem_inv.2 ⟨t, ht, rfl⟩, by simp⟩
  refine ⟨continuous_parametric_integral_of_continuous (by fun_prop) hA, .intro hK fun y hy =>
    setIntegral_eq_zero_of_forall_eq_zero fun t ht => by simp [z y hy t ht], fun y hy => ?_, fun F cF eF => ?_⟩
  · by_contra! h0
    simp [h0] at hy
  have i : Integrable (fun q : G × X => h (q.1 * p q.2) * w q.2 * F q.1) (m.prod (μ.restrict A)) := by
    have : IntegrableOn (fun q : G × X => h (q.1 * p q.2) * w q.2 * F q.1) (_ ×ˢ A) (m.prod (μ.restrict A)) :=
      ContinuousOn.integrableOn_compact (hK.prod hA) (by fun_prop)
    refine (this.of_ae_sdiff_eq_zero (t := .univ) .univ ?_).integrable_of_forall_notMem_eq_zero (by simp)
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hA.measurableSet)] with q hq h1
    simp [z q.1 (fun h2 => h1.2 ⟨h2, hq⟩) q.2 hq]
  simp only [← integral_mul_const]
  rw [integral_integral_swap i]
  simp only [mul_assoc, ← eF, integral_mul_right_eq_self fun y => h y * F y]
  simp

end GeneralLinearForms.JacquetLanglandsSteinberg
