import Mathlib
noncomputable section
namespace ArtinSoluble.X.Fr.Shift
open MeasureTheory Filter Topology
open Set
variable {ι Ω : Type} [Countable ι] [MeasurableSpace Ω] {ν : Measure Ω} {f f' : Ω → ℂ} {B B' : ℝ}

def Mean (ν : Measure Ω) (f : Ω → ℂ) (B : ℝ) : Prop := ∃ g, Integrable g ν ∧ (∀ᵐ x ∂ν, ‖f x‖ ≤ g x) ∧ ∫ x, g x ∂ν ≤ B

theorem Mean.mono (h : Mean ν f B) (l : ∀ᵐ x ∂ν, ‖f' x‖ ≤ ‖f x‖) (b : B ≤ B') : Mean ν f' B' :=
  h.imp fun _ k => ⟨k.1, (l.and k.2.1).mono fun _ h => h.1.trans h.2, k.2.2.trans b⟩

theorem Mean.sum {α : Type} (F : Finset α) {f : α → Ω → ℂ} {B : α → ℝ} (h : ∀ i ∈ F, Mean ν (f i) (B i)) :
    Mean ν (fun x => ∑ i ∈ F, f i x) (∑ i ∈ F, B i) := by
  choose! g a b c using h
  exact ⟨_, integrable_finset_sum F a, ((eventually_all_finset F).2 b).mono fun _ => norm_sum_le_of_le _,
    (integral_finset_sum F a).trans_le (Finset.sum_le_sum c)⟩

theorem Mean.le (h : Mean ν f B) : ∫⁻ x, ‖f x‖ₑ ∂ν ≤ .ofReal B := by
  obtain ⟨g, a, b, c⟩ := h
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal c)
  rw [ofReal_integral_eq_lintegral_ofReal a (b.mono fun _ => (norm_nonneg _).trans)]
  exact lintegral_mono_ae (b.mono fun x h => ofReal_norm (f x) ▸ ENNReal.ofReal_le_ofReal h)

variable {w : ι → ℝ} (pos : ∀ i, 0 ≤ w i)
include pos

theorem abel {c : ι → ℂ} {s : ℂ} (hs : 0 < s.re) (h : Summable fun i => c i * .exp (-s * w i)) :
    ∑' i, c i * .exp (-s * w i) = s * ∫ u in Ioi (0 : ℝ), (∑' i, if w i < u then c i else 0) * .exp (-s * u) := by
  have neg : (-s).re < 0 := neg_lt_zero.2 hs
  have s0 : s ≠ 0 := by rintro rfl; simp at hs
  have e i : Ioi 0 ∩ Ioi (w i) = Ioi (w i) := by simp [pos i]
  have k := integral_tsum_of_summable_integral_norm (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun i => (Ioi (w i)).indicator fun u : ℝ => c i * .exp (-s * u))
    (fun i => (Integrable.const_mul (integrableOn_exp_mul_complex_Ioi neg 0) _).indicator measurableSet_Ioi)
    ((h.norm.div_const s.re).congr fun i => by
      simp only [norm_indicator_eq_indicator_norm, setIntegral_indicator measurableSet_Ioi, e, norm_mul, Complex.norm_exp,
        Complex.re_mul_ofReal, integral_const_mul, integral_exp_mul_Ioi neg]
      simp [mul_div_assoc])
  simp only [setIntegral_indicator measurableSet_Ioi, e, integral_const_mul, integral_exp_mul_complex_Ioi neg] at k
  simp only [indicator_apply, mem_Ioi] at k
  simp only [← tsum_mul_right, ite_mul, zero_mul, ← k, ← tsum_mul_left]
  exact tsum_congr fun i => by field_simp

theorem ae_bounded [SFinite ν] (fin : ∀ u, {i | w i < u}.Finite) {X : ι → Ω → ℂ} (meas : ∀ i, Measurable (X i)) {σ τ C : ℝ}
    (h : ∀ u, Mean ν (fun x => ∑ i ∈ (fin u).toFinset, X i x) (C * .exp (σ * u))) (lt : σ < τ) (hτ : 0 < τ) :
    ∀ᵐ x ∂ν, ∃ M, ∀ s : ℂ, τ ≤ s.re → (Summable fun i => X i x * .exp (-s * w i)) → ‖∑' i, X i x * .exp (-s * w i)‖ ≤ ‖s‖ * M := by
  let S (z : Ω × ℝ) := ∑' i, if w i < z.2 then X i z.1 else 0
  have sum (z : Ω × ℝ) : HasSum (fun i => if w i < z.2 then X i z.1 else 0) (∑ i ∈ (fin z.2).toFinset, X i z.1) := by
    rw [← Finset.sum_ite_of_true (p := fun i => w i < z.2) (by simp) _ fun _ => 0]
    exact hasSum_sum_of_ne_finset_zero fun i hi => if_neg (mt (fin _).mem_toFinset.2 hi)
  have mS : Measurable S := measurable_of_tendsto_metrizable' (atTop : Filter (Finset ι))
    (f := fun F (z : Ω × ℝ) => ∑ i ∈ F, if w i < z.2 then X i z.1 else 0)
    (fun F => F.measurable_fun_sum fun i _ => .ite (measurableSet_lt measurable_const measurable_snd) ((meas i).comp measurable_fst) measurable_const)
    (tendsto_pi_nhds.2 fun z => (sum z).summable.hasSum)
  have m : Measurable fun z => ‖S z‖ * .exp (-τ * z.2) := mS.norm.mul (by fun_prop)
  have int : Integrable (fun z => ‖S z‖ * .exp (-τ * z.2)) (ν.prod (volume.restrict (Ioi 0))) := by
    refine ⟨m.aestronglyMeasurable, (lintegral_prod_symm' _ m.enorm).trans_lt (lt_of_le_of_lt (lintegral_mono fun u => ?_)
      (Integrable.const_mul (integrableOn_exp_mul_Ioi (sub_neg.2 lt) 0) C).lintegral_lt_top)⟩
    simp only [enorm_mul, enorm_norm, show ∀ x, S (x, u) = _ from fun x => (sum (x, u)).tsum_eq]
    rw [lintegral_mul_const' _ _ enorm_ne_top, sub_eq_add_neg, add_mul, Real.exp_add, ← mul_assoc,
      ENNReal.ofReal_mul' (Real.exp_nonneg _), Real.enorm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul' (h u).le le_rfl
  filter_upwards [int.prod_right_ae] with x hx
  refine ⟨∫ u in Ioi 0, ‖S (x, u)‖ * .exp (-τ * u), fun s hs k => ?_⟩
  rw [abel pos (hτ.trans_le hs) k, norm_mul]
  refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hx ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)) (norm_nonneg _)
  rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hs) (le_of_lt hu))) (norm_nonneg _)

end ArtinSoluble.X.Fr.Shift
