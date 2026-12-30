import Gln.ForMathlib.Probability.Edgeworth.Proof.Basic

open MeasureTheory ProbabilityTheory Filter Topology

namespace Science.Edgeworth

lemma continuous_fejerKernel : Continuous fejerKernel := by
  unfold fejerKernel; exact (Real.continuous_sinc.comp (by fun_prop)).pow 2

lemma fejerKernel_nonneg (u : ℝ) : 0 ≤ fejerKernel u := sq_nonneg _

lemma fejerKernel_eq {u : ℝ} (hu : u ≠ 0) : fejerKernel u = 2 * (1 - Real.cos u) / u ^ 2 := by
  unfold fejerKernel
  rw [Real.sinc_of_ne_zero (by simpa using hu)]
  have : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
    have h := Real.cos_two_mul (u / 2)
    have h2 := Real.sin_sq_add_cos_sq (u / 2)
    rw [show 2 * (u / 2) = u by ring] at h
    linarith
  rw [this]; field_simp; ring

lemma integrable_fejerKernel : Integrable fejerKernel := by
  refine (integrable_inv_one_add_sq.const_mul 5).mono' continuous_fejerKernel.aestronglyMeasurable
    (ae_of_all _ fun u => ?_)
  rw [Real.norm_of_nonneg (fejerKernel_nonneg u), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h1 : fejerKernel u ≤ 1 := by
    unfold fejerKernel; rw [sq_le_one_iff_abs_le_one]; exact Real.abs_sinc_le_one _
  have h2 : fejerKernel u * u ^ 2 ≤ 4 := by
    by_cases hu : u = 0
    · simp [hu]
    · rw [fejerKernel_eq hu, div_mul_cancel₀ _ (by positivity)]
      linarith [Real.neg_one_le_cos u]
  nlinarith

lemma integral_fejerKernel_pos : 0 < ∫ u, fejerKernel u :=
  integral_pos_of_integrable_nonneg_nonzero (x := 0) continuous_fejerKernel integrable_fejerKernel fejerKernel_nonneg
    (by simp [fejerKernel])

lemma fejerKernel_eq_fourier (u : ℝ) :
    (fejerKernel u : ℂ) = ∫ t in (-1 : ℝ)..1, ((1 - |t| : ℝ) : ℂ) * Complex.exp (-(t * u * Complex.I)) := by
  have hc : Continuous fun t : ℝ => ((1 - |t| : ℝ) : ℂ) * Complex.exp (-(t * u * Complex.I)) := by
    fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have e1 : ∫ t in (-1 : ℝ)..0, ((1 - |t| : ℝ) : ℂ) * Complex.exp (-(t * u * Complex.I)) =
      ∫ t in (-1 : ℝ)..0, (1 + (t : ℂ)) * Complex.exp (t * (-(u * Complex.I))) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    simp only [abs_of_nonpos ht.2]; push_cast; congr 2 <;> ring
  have e2 : ∫ t in (0 : ℝ)..1, ((1 - |t| : ℝ) : ℂ) * Complex.exp (-(t * u * Complex.I)) =
      ∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) * Complex.exp (t * (-(u * Complex.I))) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    simp only [abs_of_nonneg ht.1]; push_cast; congr 2; ring
  rw [e1, e2]
  by_cases hu : u = 0
  · subst hu
    have a1 : ∫ t in (-1 : ℝ)..0, (1 + (t : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by
      rw [show (fun t : ℝ => (1 + (t : ℂ))) = fun t : ℝ => ((1 + t : ℝ) : ℂ) by ext; simp,
        intervalIntegral.integral_ofReal, intervalIntegral.integral_add (by simp) (by simp)]
      norm_num
    have a2 : ∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by
      rw [show (fun t : ℝ => (1 - (t : ℂ))) = fun t : ℝ => ((1 - t : ℝ) : ℂ) by ext; simp,
        intervalIntegral.integral_ofReal, intervalIntegral.integral_sub (by simp) (by simp)]
      norm_num
    simp only [fejerKernel, Complex.ofReal_zero, zero_mul, neg_zero, mul_zero, Complex.exp_zero, mul_one,
      a1, a2]
    norm_num
  · set c : ℂ := -(u * Complex.I) with hc'
    have hc0 : c ≠ 0 := by simp [hc', hu]
    have hE : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (t * c)) (Complex.exp (t * c) * c) t :=
      fun t => by
        have := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const c).cexp
        simpa using this
    have hI : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := fun t =>
      Complex.ofRealCLM.hasDerivAt (x := t)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => (1 + (t : ℂ)) * Complex.exp (t * c) / c - Complex.exp (t * c) / c ^ 2)
      (fun t _ => by
        convert (((((hI t).const_add 1).mul (hE t)).div_const c).sub ((hE t).div_const (c ^ 2)))
          using 1
        field_simp; ring) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => (1 - (t : ℂ)) * Complex.exp (t * c) / c + Complex.exp (t * c) / c ^ 2)
      (fun t _ => by
        convert (((((hI t).const_sub 1).mul (hE t)).div_const c).add ((hE t).div_const (c ^ 2)))
          using 1
        field_simp; ring) (Continuous.intervalIntegrable (by fun_prop) _ _), fejerKernel_eq hu]
    have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu
    have hc2 : c ^ 2 = -(u : ℂ) ^ 2 := by rw [hc']; ring_nf; simp
    push_cast
    rw [Complex.cos, hc2]
    simp only [zero_mul, Complex.exp_zero, one_mul, neg_mul, hc', neg_neg]
    field_simp; ring

private lemma fejerKernel_tail : ∃ R : ℝ, 0 < R ∧ ∫ u in {u : ℝ | R < |u|}, fejerKernel u ≤ (∫ u, fejerKernel u) / 4 := by
  have h := tendsto_setIntegral_of_antitone (μ := volume) (f := fejerKernel)
    (s := fun n : ℕ => {u : ℝ | (n : ℝ) + 1 < |u|})
    (fun n => measurableSet_lt measurable_const (by fun_prop))
    (fun a b hab u hu => by
      have : (a : ℝ) ≤ b := by exact_mod_cast hab
      simp only [Set.mem_ofPred_eq] at *; linarith) ⟨0, integrable_fejerKernel.integrableOn⟩
  have he : ⋂ n : ℕ, {u : ℝ | (n : ℝ) + 1 < |u|} = ∅ := by
    ext u; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨n, hn⟩ := exists_nat_ge |u|
    exact ⟨n, by linarith⟩
  rw [he] at h
  simp only [Measure.restrict_empty, integral_zero_measure] at h
  obtain ⟨n, hn⟩ := (h.eventually (ge_mem_nhds (a := (∫ u, fejerKernel u) / 4) (b := 0)
    (by linarith [integral_fejerKernel_pos]))).exists
  exact ⟨n + 1, by positivity, hn⟩

lemma abs_le_of_smoothed_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : ℝ → ℝ) (m T Δ b : ℝ), Measurable D → (∀ x, |D x| ≤ b) →
    0 ≤ m → 0 < T → (∀ x s, 0 ≤ s → D x - m * s ≤ D (x + s)) →
    (∀ x, |∫ u, D (x - u / T) * fejerKernel u| ≤ Δ) → ∀ x, |D x| ≤ C * (Δ + m / T) := by
  obtain ⟨R, hR, hτ⟩ := fejerKernel_tail
  have hc := integral_fejerKernel_pos
  set c := ∫ u, fejerKernel u with hcdef
  refine ⟨2 / c + 4 * R, by positivity, fun D m T Δ b hD hb hm hT hmono hΔ => ?_⟩
  have hΔ0 : 0 ≤ Δ := (abs_nonneg _).trans (hΔ 0)
  have hbdd : BddAbove (Set.range fun x => |D x|) := ⟨b, by rintro _ ⟨x, rfl⟩; exact hb x⟩
  set η := ⨆ x, |D x| with hη
  have hle : ∀ x, |D x| ≤ η := fun x => le_ciSup hbdd x
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hle 0)
  have hS : MeasurableSet {u : ℝ | R < |u|} := measurableSet_lt measurable_const (by fun_prop)
  have hint : ∀ x, Integrable fun u => D (x - u / T) * fejerKernel u := fun x =>
    integrable_fejerKernel.bdd_mul (c := b) (hD.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun u => hb _)
  have hI : ∀ p q : ℝ, Integrable fun u => p * fejerKernel u + q * {u : ℝ | R < |u|}.indicator fejerKernel u :=
    fun p q => (integrable_fejerKernel.const_mul p).add ((integrable_fejerKernel.indicator hS).const_mul q)
  have hV : ∀ p q : ℝ, ∫ u, (p * fejerKernel u + q * {u : ℝ | R < |u|}.indicator fejerKernel u) =
      p * c + q * ∫ u in {u : ℝ | R < |u|}, fejerKernel u := fun p q => by
    rw [integral_add (integrable_fejerKernel.const_mul p) ((integrable_fejerKernel.indicator hS).const_mul q),
      integral_const_mul, integral_const_mul, integral_indicator hS]
  set τ := ∫ u in {u : ℝ | R < |u|}, fejerKernel u
  have hmR : 0 ≤ m * (2 * R / T) := by positivity
  have key : ∀ x, |D x| ≤ Δ / c + m * (2 * R / T) + η / 2 := by
    intro x
    have up : (D x - m * (2 * R / T)) * c + (-(2 * η)) * τ ≤ Δ := by
      rw [← hV]
      refine le_trans (integral_mono (hI _ _) (hint (x + R / T)) fun u => ?_)
        ((le_abs_self _).trans (hΔ _))
      have hk := fejerKernel_nonneg u
      by_cases hu : R < |u|
      · simp only [Set.indicator, Set.mem_ofPred_eq, hu, ite_true]
        have := abs_le.1 (hle x); have := abs_le.1 (hle (x + R / T - u / T))
        nlinarith
      · simp only [Set.indicator, Set.mem_ofPred_eq, hu, ite_false, mul_zero, add_zero]
        have hu' := abs_le.1 (not_lt.1 hu)
        have h1 := hmono x ((R - u) / T) (div_nonneg (by linarith) hT.le)
        have h2 : m * ((R - u) / T) ≤ m * (2 * R / T) := by gcongr; linarith
        rw [show x + (R - u) / T = x + R / T - u / T by ring] at h1
        gcongr; linarith
    have lo : -Δ ≤ (D x + m * (2 * R / T)) * c + (2 * η) * τ := by
      rw [← hV]
      refine le_trans ((abs_le.1 (hΔ (x - R / T))).1) (integral_mono (hint _) (hI _ _) fun u => ?_)
      have hk := fejerKernel_nonneg u
      by_cases hu : R < |u|
      · simp only [Set.indicator, Set.mem_ofPred_eq, hu, ite_true]
        have := abs_le.1 (hle x); have := abs_le.1 (hle (x - R / T - u / T))
        nlinarith
      · simp only [Set.indicator, Set.mem_ofPred_eq, hu, ite_false, mul_zero, add_zero]
        have hu' := abs_le.1 (not_lt.1 hu)
        have h1 := hmono (x - R / T - u / T) ((R + u) / T) (div_nonneg (by linarith) hT.le)
        have h2 : m * ((R + u) / T) ≤ m * (2 * R / T) := by gcongr; linarith
        rw [show x - R / T - u / T + (R + u) / T = x by ring] at h1
        gcongr; linarith
    have h3 : 2 * η * τ ≤ η / 2 * c := by nlinarith
    have h4 : Δ / c * c = Δ := div_mul_cancel₀ _ hc.ne'
    rw [abs_le]
    constructor
    · refine le_of_mul_le_mul_right ?_ hc; nlinarith
    · refine le_of_mul_le_mul_right ?_ hc; nlinarith
  have h5 : η ≤ Δ / c + m * (2 * R / T) + η / 2 := ciSup_le key
  intro x
  have h6 : (2 / c + 4 * R) * (Δ + m / T) =
      2 * (Δ / c) + 2 * (m * (2 * R / T)) + (2 / c * (m / T) + 4 * R * Δ) := by ring
  have h7 : 0 ≤ 2 / c * (m / T) + 4 * R * Δ := by positivity
  linarith [hle x]

end Science.Edgeworth
