import Gln.ArtinConjecture.GaloisFields.Families.WeightEstimate.UnitBoxSlices
set_option autoImplicit false
open MeasureTheory Real
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TraceWeightEstimate

theorem pow_re (t : ℝ) (m : ℕ) :
    ((Complex.exp (2 * π * Complex.I * t)) ^ m + (Complex.exp (2 * π * Complex.I * t))⁻¹ ^ m).re = 2 * cos (2 * π * m * t) := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_nat_mul]
  rw [show (m : ℂ) * (2 * π * Complex.I * t) = ((2 * π * m * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show (m : ℂ) * -(2 * π * Complex.I * t) = ((-(2 * π * m * t) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.add_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  ring

def fSp {n : ℕ} (m : ℕ) (θ : Fin n → ℝ) : ℝ := 1 + ∑ j, 2 * cos (2 * π * m * θ j)

theorem fSp_eq {n : ℕ} (m : ℕ) (θ : Fin n → ℝ) : (∑ a, (ArtinGalois.BaseChangeLemmaOfInputs.tSp (tpt θ) a) ^ m).re = fSp m θ := by
  rw [tSp_pow_sum, fSp, Complex.add_re, Complex.one_re, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  exact pow_re (θ j) m

theorem fSp_cont {n : ℕ} (m : ℕ) : Continuous (fSp (n := n) m) :=
  continuous_const.add (continuous_finset_sum _ fun j _ =>
    continuous_const.mul (continuous_cos.comp (continuous_const.mul (continuous_apply j))))

theorem volume_symplecticTorus_smallBall_le_succ (n' m : ℕ) (hm : 1 ≤ m) (r δ : ℝ) (hδ : 0 ≤ δ) :
    volume ({θ : Fin (n' + 1) → ℝ | |fSp m θ - r| ≤ δ} ∩ unitBox₂ (n' + 1)) ≤ ENNReal.ofReal (6 * Real.sqrt (δ / 2)) := by
  have hS : MeasurableSet {θ : Fin (n' + 1) → ℝ | |fSp m θ - r| ≤ δ} :=
    measurableSet_le (((fSp_cont m).sub continuous_const).abs.measurable) measurable_const
  refine (slice_le n' _ hS (fun _ => ENNReal.ofReal (6 * Real.sqrt (δ / 2))) fun y _ => ?_).trans ?_
  · set c := 1 + ∑ j, 2 * cos (2 * π * m * y j) with hc
    have hsub : {t : ℝ | t ∈ Set.Ioc (0 : ℝ) 1 ∧ (Fin.cons t y : Fin (n' + 1) → ℝ) ∈ {θ : Fin (n' + 1) → ℝ | |fSp m θ - r| ≤ δ}} ⊆
        {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ |cos (2 * π * m * t + 0) - (r - c) / 2| ≤ δ / 2} := by
      intro t ht
      refine ⟨Set.Ioc_subset_Icc_self ht.1, ?_⟩
      have h2 := ht.2
      simp only [Set.mem_ofPred_eq, fSp, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at h2
      rw [add_zero]
      have e : 1 + (2 * cos (2 * π * m * t) + ∑ j, 2 * cos (2 * π * m * y j)) - r = 2 * (cos (2 * π * m * t) - (r - c) / 2) := by
        rw [hc]; ring
      rw [e, abs_mul, abs_two] at h2
      linarith
    refine (measure_mono hsub).trans ?_
    have := small1D (m : ℝ) 0 ((r - c) / 2) (δ / 2) (by have h1 : (1 : ℝ) ≤ m := (by exact_mod_cast hm); linarith) (by positivity)
    exact this
  · rw [setLIntegral_const, volume_unitBox₂, mul_one]


def torusTracePowRealPart {k : ℕ} (φ : ℝ) (m : ℕ) (θ : Fin k → ℝ) : ℝ := ∑ j, cos (2 * π * m * θ j + φ) + cos (φ - 2 * π * m * ∑ j, θ j)

theorem continuous_torusTracePowRealPart {k : ℕ} (φ : ℝ) (m : ℕ) : Continuous (torusTracePowRealPart (k := k) φ m) :=
  (continuous_finset_sum _ fun j _ => continuous_cos.comp ((continuous_const.mul (continuous_apply j)).add continuous_const)).add
    (continuous_cos.comp (continuous_const.sub (continuous_const.mul (continuous_finset_sum _ fun j _ => continuous_apply j))))

theorem cos_pair (u a b : ℝ) : cos (u + a) + cos (u + b) = 2 * cos ((a - b) / 2) * cos (u + (a + b) / 2) := by
  rw [Real.cos_add_cos]
  have e1 : (u + a + (u + b)) / 2 = u + (a + b) / 2 := by ring
  have e2 : (u + a - (u + b)) / 2 = (a - b) / 2 := by ring
  rw [e1, e2]; ring

set_option maxHeartbeats 800000 in
theorem volume_torusTracePowRealPart_smallBall_le_add_two (k' m : ℕ) (hm : 1 ≤ m) (φ r δ : ℝ) (hδ : 0 < δ) :
    volume ({θ : Fin (k' + 2) → ℝ | |torusTracePowRealPart φ m θ - r| ≤ δ} ∩ unitBox₂ (k' + 2)) ≤
      ENNReal.ofReal (12 * Real.sqrt (Real.sqrt δ)) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hS : MeasurableSet {θ : Fin (k' + 2) → ℝ | |torusTracePowRealPart φ m θ - r| ≤ δ} :=
    measurableSet_le (((continuous_torusTracePowRealPart φ m).sub continuous_const).abs.measurable) measurable_const
  set Am : (Fin (k' + 1) → ℝ) → ℝ := fun y => 2 * cos (φ - π * m * ∑ j, y j) with hAm
  set bad := {y : Fin (k' + 1) → ℝ | |Am y| < Real.sqrt δ} with hbad
  have hbadm : MeasurableSet bad := by
    refine measurableSet_lt ?_ measurable_const
    exact (continuous_const.mul (continuous_cos.comp (continuous_const.sub (continuous_const.mul
      (continuous_finset_sum _ fun j _ => continuous_apply j))))).abs.measurable
  set C := ENNReal.ofReal (6 * Real.sqrt (Real.sqrt δ)) with hC
  have hsδ : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  refine (slice_le (k' + 1) _ hS (fun y => C + bad.indicator (fun _ => 1) y) fun y _ => ?_).trans ?_
  · set c := ∑ j, cos (2 * π * m * y j + φ) with hc
    have hf : ∀ t, torusTracePowRealPart φ m (Fin.cons t y : Fin (k' + 2) → ℝ) = Am y * cos (2 * π * m * t + π * m * ∑ j, y j) + c := by
      intro t
      simp only [torusTracePowRealPart]
      rw [Fin.sum_univ_succ (fun j => cos (2 * π * m * (Fin.cons t y : Fin (k' + 2) → ℝ) j + φ)), Fin.sum_cons]
      simp only [Fin.cons_zero, Fin.cons_succ, hAm, hc]
      have e : cos (φ - 2 * π * m * (t + ∑ j, y j)) = cos (2 * π * m * t + (2 * π * m * ∑ j, y j - φ)) := by
        rw [← Real.cos_neg]; congr 1; ring
      rw [e]
      have := cos_pair (2 * π * m * t) φ (2 * π * m * ∑ j, y j - φ)
      have e2 : (φ - (2 * π * m * ∑ j, y j - φ)) / 2 = φ - π * m * ∑ j, y j := by ring
      have e3 : (φ + (2 * π * m * ∑ j, y j - φ)) / 2 = π * m * ∑ j, y j := by ring
      rw [e2, e3] at this
      linarith
    by_cases hA : Real.sqrt δ ≤ |Am y|
    · have hA0 : 0 < |Am y| := lt_of_lt_of_le hsδ hA
      have hAne : Am y ≠ 0 := abs_pos.1 hA0
      have hsub : {t : ℝ | t ∈ Set.Ioc (0 : ℝ) 1 ∧ (Fin.cons t y : Fin (k' + 2) → ℝ) ∈ {θ : Fin (k' + 2) → ℝ | |torusTracePowRealPart φ m θ - r| ≤ δ}} ⊆
          {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ |cos (2 * π * m * t + π * m * ∑ j, y j) - (r - c) / Am y| ≤ δ / |Am y|} := by
        intro t ht
        refine ⟨Set.Ioc_subset_Icc_self ht.1, ?_⟩
        have h2 := ht.2
        simp only [Set.mem_ofPred_eq, hf] at h2
        have e : Am y * cos (2 * π * m * t + π * m * ∑ j, y j) + c - r =
            Am y * (cos (2 * π * m * t + π * m * ∑ j, y j) - (r - c) / Am y) := by field_simp; ring
        rw [e, abs_mul] at h2
        rw [le_div_iff₀ hA0, mul_comm]; exact h2
      refine (measure_mono hsub).trans ((small1D (m : ℝ) (π * m * ∑ j, y j) ((r - c) / Am y) (δ / |Am y|)
        (by linarith) (by positivity)).trans ?_)
      refine le_trans ?_ le_self_add
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num))
      rw [div_le_iff₀ hA0]
      calc δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt hδ.le).symm
        _ ≤ Real.sqrt δ * |Am y| := mul_le_mul_of_nonneg_left hA hsδ.le
    · have hyb : y ∈ bad := by simp only [hbad, Set.mem_ofPred_eq]; exact lt_of_not_ge hA
      rw [Set.indicator_of_mem hyb]
      calc volume {t : ℝ | t ∈ Set.Ioc (0 : ℝ) 1 ∧ (Fin.cons t y : Fin (k' + 2) → ℝ) ∈ {θ : Fin (k' + 2) → ℝ | |torusTracePowRealPart φ m θ - r| ≤ δ}}
          ≤ volume (Set.Ioc (0 : ℝ) 1) := measure_mono fun t ht => ht.1
        _ = 1 := by simp
        _ ≤ C + 1 := le_add_self
  · have hbadvol : volume (bad ∩ unitBox₂ (k' + 1)) ≤ C := by
      refine (slice_le k' bad hbadm (fun _ => C) fun y' _ => ?_).trans (by rw [setLIntegral_const, volume_unitBox₂, mul_one])
      have hsub : {t : ℝ | t ∈ Set.Ioc (0 : ℝ) 1 ∧ (Fin.cons t y' : Fin (k' + 1) → ℝ) ∈ bad} ⊆
          {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ |cos (2 * π * ((m : ℝ) / 2) * t + (π * m * ∑ j, y' j - φ)) - 0| ≤ Real.sqrt δ / 2} := by
        intro t ht
        refine ⟨Set.Ioc_subset_Icc_self ht.1, ?_⟩
        have h2 := ht.2
        simp only [hbad, Set.mem_ofPred_eq, hAm] at h2
        rw [Fin.sum_cons] at h2
        have e : cos (φ - π * m * (t + ∑ j, y' j)) = cos (2 * π * ((m : ℝ) / 2) * t + (π * m * ∑ j, y' j - φ)) := by
          rw [← Real.cos_neg]; congr 1; ring
        rw [e, abs_mul, abs_two] at h2
        rw [sub_zero]; linarith
      refine (measure_mono hsub).trans ((small1D ((m : ℝ) / 2) _ 0 (Real.sqrt δ / 2) (by linarith) (by positivity)).trans ?_)
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num))
    rw [lintegral_add_left measurable_const, setLIntegral_const, volume_unitBox₂, mul_one]
    rw [lintegral_indicator_const hbadm 1, one_mul, Measure.restrict_apply hbadm]
    calc C + volume (bad ∩ unitBox₂ (k' + 1)) ≤ C + C := add_le_add le_rfl hbadvol
      _ = ENNReal.ofReal (12 * Real.sqrt (Real.sqrt δ)) := by
          rw [hC, ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

end ArtinGaloisProofs.TraceWeightEstimate
