import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
set_option autoImplicit false
open Complex Filter Topology
noncomputable section
namespace ArtinGaloisProofs.SliceClassKernel

def ser (q : ℝ) (u : ℤ → ℂ) (s : ℂ) : ℂ := ∑' t : ℤ, u t * ((q ^ t : ℝ) : ℂ) ^ s

theorem term_norm {q : ℝ} (hq : 0 < q) (u : ℤ → ℂ) (t : ℤ) (s : ℂ) :
    ‖u t * ((q ^ t : ℝ) : ℂ) ^ s‖ = ‖u t‖ * (q ^ t) ^ s.re := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (zpow_pos hq t)]

theorem rpow_le_add {x a b σ : ℝ} (hx : 0 < x) (h1 : a ≤ σ) (h2 : σ ≤ b) : x ^ σ ≤ x ^ a + x ^ b := by
  rcases le_or_gt 1 x with h | h
  · have := Real.rpow_le_rpow_of_exponent_le h h2
    have := Real.rpow_nonneg hx.le a
    linarith
  · have := Real.rpow_le_rpow_of_exponent_ge hx h.le h1
    have := Real.rpow_nonneg hx.le b
    linarith

theorem summable_norm_mul_rpow_add_rpow {q : ℝ} (hq : 0 < q) {u : ℤ → ℂ} {a b : ℝ}
    (ha : Summable fun t => u t * ((q ^ t : ℝ) : ℂ) ^ (a : ℂ)) (hb : Summable fun t => u t * ((q ^ t : ℝ) : ℂ) ^ (b : ℂ)) :
    Summable fun t => ‖u t‖ * ((q ^ t) ^ a + (q ^ t) ^ b) := by
  have h1 := summable_norm_iff.mpr ha
  have h2 := summable_norm_iff.mpr hb
  simp only [term_norm hq, Complex.ofReal_re] at h1 h2
  simpa [mul_add] using h1.add h2

theorem term_bound {q : ℝ} (hq : 0 < q) (u : ℤ → ℂ) {a b : ℝ} (t : ℤ) (s : ℂ) (h1 : a ≤ s.re) (h2 : s.re ≤ b) :
    ‖u t * ((q ^ t : ℝ) : ℂ) ^ s‖ ≤ ‖u t‖ * ((q ^ t) ^ a + (q ^ t) ^ b) := by
  rw [term_norm hq]
  exact mul_le_mul_of_nonneg_left (rpow_le_add (zpow_pos hq t) h1 h2) (norm_nonneg _)

theorem term_diff {q : ℝ} (hq : 0 < q) (u : ℤ → ℂ) (t : ℤ) :
    Differentiable ℂ fun s : ℂ => u t * ((q ^ t : ℝ) : ℂ) ^ s := by
  intro s
  refine (DifferentiableAt.const_cpow differentiableAt_id (Or.inl ?_)).const_mul _
  exact_mod_cast (zpow_pos hq t).ne'

theorem ser_strip {q : ℝ} (hq : 0 < q) {u : ℤ → ℂ} {a b : ℝ}
    (ha : Summable fun t => u t * ((q ^ t : ℝ) : ℂ) ^ (a : ℂ)) (hb : Summable fun t => u t * ((q ^ t : ℝ) : ℂ) ^ (b : ℂ)) :
    DifferentiableOn ℂ (ser q u) {s | a < s.re ∧ s.re < b} ∧ ContinuousOn (ser q u) {s | a ≤ s.re ∧ s.re ≤ b} := by
  have hs := summable_norm_mul_rpow_add_rpow hq ha hb
  constructor
  · refine differentiableOn_tsum_of_summable_norm hs (fun t => (term_diff hq u t).differentiableOn) ?_ ?_
    · exact (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
    · intro t s hs'
      exact term_bound hq u t s hs'.1.le hs'.2.le
  · refine continuousOn_tsum (fun t => (term_diff hq u t).continuous.continuousOn) hs ?_
    intro t s hs'
    exact term_bound hq u t s hs'.1 hs'.2

theorem zero_at_M {q : ℝ} (hq : 0 < q) {M b : ℝ} {u₁ u₂ : ℤ → ℂ} {B₁ B₂ C₁ C₂ : ℂ → ℂ}
    (hB₁ : Differentiable ℂ B₁) (hB₂ : Differentiable ℂ B₂) (hC₁ : Differentiable ℂ C₁) (hC₂ : Differentiable ℂ C₂)
    (hM₁ : Summable fun t => u₁ t * ((q ^ t : ℝ) : ℂ) ^ (M : ℂ))
    (hM₂ : Summable fun t => u₂ t * ((q ^ t : ℝ) : ℂ) ^ (M : ℂ))
    (hb₁ : Summable fun t => u₁ t * ((q ^ t : ℝ) : ℂ) ^ (b : ℂ))
    (hb₂ : Summable fun t => u₂ t * ((q ^ t : ℝ) : ℂ) ^ (b : ℂ))
    {z₀ : ℂ} (hz : M < z₀.re ∧ z₀.re < b)
    (hz0 : (fun s => ser q u₁ s * B₁ s * C₂ s - ser q u₂ s * B₂ s * C₁ s) =ᶠ[𝓝 z₀] 0) :
    ser q u₁ M * B₁ M * C₂ M = ser q u₂ M * B₂ M * C₁ M := by
  set H : ℂ → ℂ := fun s => ser q u₁ s * B₁ s * C₂ s - ser q u₂ s * B₂ s * C₁ s with hH
  obtain ⟨d₁, c₁⟩ := ser_strip hq hM₁ hb₁
  obtain ⟨d₂, c₂⟩ := ser_strip hq hM₂ hb₂
  have hUo : IsOpen {s : ℂ | M < s.re ∧ s.re < b} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
  have hUc : IsPreconnected {s : ℂ | M < s.re ∧ s.re < b} :=
    ((convex_halfSpace_re_gt M).inter (convex_halfSpace_re_lt b)).isPreconnected
  have hd : DifferentiableOn ℂ H {s : ℂ | M < s.re ∧ s.re < b} :=
    ((d₁.mul hB₁.differentiableOn).mul hC₂.differentiableOn).sub ((d₂.mul hB₂.differentiableOn).mul hC₁.differentiableOn)
  have heq := (hd.analyticOnNhd hUo).eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hz hz0
  have hc : ContinuousOn H {s : ℂ | M ≤ s.re ∧ s.re ≤ b} :=
    ((c₁.mul hB₁.continuous.continuousOn).mul hC₂.continuous.continuousOn).sub
      ((c₂.mul hB₂.continuous.continuousOn).mul hC₁.continuous.continuousOn)
  have hMb : M < b := hz.1.trans hz.2
  have hMm : (M : ℂ) ∈ {s : ℂ | M ≤ s.re ∧ s.re ≤ b} := by
    simp only [Set.mem_ofPred_eq, Complex.ofReal_re]; exact ⟨le_rfl, hMb.le⟩
  have hpath : Tendsto (fun e : ℝ => ((M + e : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[{s : ℂ | M ≤ s.re ∧ s.re ≤ b}] (M : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have : Tendsto (fun e : ℝ => ((M + e : ℝ) : ℂ)) (𝓝 0) (𝓝 ((M + 0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < b - M by linarith)] with e he
      simp only [Set.mem_ofPred_eq, Complex.ofReal_re]
      constructor <;> linarith [he.1, he.2]
  have hlim := (hc _ hMm).tendsto.comp hpath
  have hev : (H ∘ fun e : ℝ => ((M + e : ℝ) : ℂ)) =ᶠ[𝓝[>] 0] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < b - M by linarith)] with e he
    have hm : ((M + e : ℝ) : ℂ) ∈ {s : ℂ | M < s.re ∧ s.re < b} := by
      simp only [Set.mem_ofPred_eq, Complex.ofReal_re]
      constructor <;> linarith [he.1, he.2]
    simpa using heq hm
  have h0 : H M = 0 := tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds
  simpa [hH, sub_eq_zero] using h0

theorem cross_core {q : ℝ} (hq : 0 < q) {M M₀ : ℝ} {u₁ u₂ : ℤ → ℂ} {A K B₁ B₂ C₁ C₂ : ℂ → ℂ}
    (hA : Continuous A) (hB₁ : Differentiable ℂ B₁) (hB₂ : Differentiable ℂ B₂) (hC₁ : Differentiable ℂ C₁)
    (hC₂ : Differentiable ℂ C₂)
    (hs₁ : ∀ s : ℂ, M₀ ≤ s.re → Summable fun t => u₁ t * ((q ^ t : ℝ) : ℂ) ^ s)
    (hs₂ : ∀ s : ℂ, M₀ ≤ s.re → Summable fun t => u₂ t * ((q ^ t : ℝ) : ℂ) ^ s)
    (hM₁ : Summable fun t => u₁ t * ((q ^ t : ℝ) : ℂ) ^ (M : ℂ))
    (hM₂ : Summable fun t => u₂ t * ((q ^ t : ℝ) : ℂ) ^ (M : ℂ))
    (hid₁ : ∀ s : ℂ, max M₀ M < s.re → A s * ser q u₁ s * B₁ s = K s * C₁ s)
    (hid₂ : ∀ s : ℂ, max M₀ M < s.re → A s * ser q u₂ s * B₂ s = K s * C₂ s)
    (hne : (∃ s : ℂ, max M₀ M < s.re ∧ A s ≠ 0) ∨ ∀ s : ℂ, max M₀ M < s.re → C₁ s = 0 ∧ C₂ s = 0) :
    ser q u₁ M * B₁ M * C₂ M = ser q u₂ M * B₂ M * C₁ M := by
  have hopen : IsOpen {s : ℂ | max M₀ M < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have key : ∀ z₀ : ℂ, max M₀ M < z₀.re →
      (fun s => ser q u₁ s * B₁ s * C₂ s - ser q u₂ s * B₂ s * C₁ s) =ᶠ[𝓝 z₀] 0 →
      ser q u₁ M * B₁ M * C₂ M = ser q u₂ M * B₂ M * C₁ M := by
    intro z₀ hz hz0
    have hb : M₀ ≤ ((z₀.re + 1 : ℝ) : ℂ).re := by
      simp only [Complex.ofReal_re]; linarith [le_max_left M₀ M]
    exact zero_at_M hq hB₁ hB₂ hC₁ hC₂ hM₁ hM₂ (hs₁ _ hb) (hs₂ _ hb)
      ⟨by linarith [le_max_right M₀ M], by linarith⟩ hz0
  rcases hne with ⟨s₀, hs₀, hA0⟩ | hC
  · refine key s₀ hs₀ ?_
    filter_upwards [hA.continuousAt.eventually_ne hA0, hopen.mem_nhds hs₀] with s hs hre
    refine mul_left_cancel₀ hs ?_
    simp only [Pi.zero_apply, mul_zero]
    linear_combination C₂ s * hid₁ s hre - C₁ s * hid₂ s hre
  · have hsub : ((max M₀ M + 1 : ℝ) : ℂ) ∈ {s : ℂ | max M₀ M < s.re} := by
      show max M₀ M < ((max M₀ M + 1 : ℝ) : ℂ).re
      rw [Complex.ofReal_re]; linarith
    refine key ((max M₀ M + 1 : ℝ) : ℂ) hsub ?_
    filter_upwards [hopen.mem_nhds hsub] with s hre
    obtain ⟨h1, h2⟩ := hC s hre
    simp [h1, h2]

open Polynomial

theorem norm_cpow_neg_eq_rpow {q : ℝ} (hq : 0 < q) (s : ℂ) : ‖(q : ℂ) ^ (-s)‖ = q ^ (-s.re) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hq, Complex.neg_re]

theorem cpow_neg_ne_of_re_ne {q : ℝ} (hq : 1 < q) {s : ℂ} {M : ℝ} (h : s.re ≠ M) : (q : ℂ) ^ (-s) ≠ (q : ℂ) ^ (-(M : ℂ)) := by
  intro he
  have h2 := congrArg norm he
  rw [norm_cpow_neg_eq_rpow (by linarith) s, norm_cpow_neg_eq_rpow (by linarith) (M : ℂ), Complex.ofReal_re] at h2
  rcases lt_or_gt_of_ne h with h' | h'
  · have := (Real.rpow_lt_rpow_left_iff hq).mpr (show -M < -s.re by linarith); linarith
  · have := (Real.rpow_lt_rpow_left_iff hq).mpr (show -s.re < -M by linarith); linarith

theorem finite_zeros {q c : ℝ} (hq : 1 < q) (hc : c ≠ 0) {p : ℂ[X]} (hp : p ≠ 0) :
    Set.Finite {s : ℝ | p.eval ((q : ℂ) ^ (-((c * s : ℝ) : ℂ))) = 0} := by
  refine (finite_setOfPred_isRoot hp).preimage ?_
  intro s₁ _ s₂ _ he
  by_contra hne
  have hre : (((c * s₁ : ℝ) : ℂ)).re ≠ c * s₂ := by
    rw [Complex.ofReal_re]
    intro h; exact hne (mul_left_cancel₀ hc h)
  exact cpow_neg_ne_of_re_ne hq hre he

theorem reduce {q : ℝ} (hq : 1 < q) {M : ℝ} {I : ℂ → ℂ} {μ : ℂ}
    (hμ : ∀ ha hb : ℂ[X], hb ≠ 0 → (∃ C : ℝ, ∀ s : ℂ, s.re < C → I s * hb.eval ((q : ℂ) ^ (-s)) = ha.eval ((q : ℂ) ^ (-s))) →
      μ * hb.eval ((q : ℂ) ^ (-(M : ℂ))) = ha.eval ((q : ℂ) ^ (-(M : ℂ))))
    {ha hb : ℂ[X]} (hb0 : hb ≠ 0)
    (hv : ∃ C : ℝ, ∀ s : ℂ, s.re < C → I s * hb.eval ((q : ℂ) ^ (-s)) = ha.eval ((q : ℂ) ^ (-s))) :
    ∃ (ha' hb' : ℂ[X]) (d : ℕ), ha = (X - C ((q : ℂ) ^ (-(M : ℂ)))) ^ d * ha' ∧
      hb = (X - C ((q : ℂ) ^ (-(M : ℂ)))) ^ d * hb' ∧ hb'.eval ((q : ℂ) ^ (-(M : ℂ))) ≠ 0 ∧
      μ * hb'.eval ((q : ℂ) ^ (-(M : ℂ))) = ha'.eval ((q : ℂ) ^ (-(M : ℂ))) := by
  set x₀ : ℂ := (q : ℂ) ^ (-(M : ℂ)) with hx₀
  have hval : ∀ (d : ℕ) (ha' hb' : ℂ[X]), ha = (X - C x₀) ^ d * ha' → hb = (X - C x₀) ^ d * hb' →
      ∃ C : ℝ, ∀ s : ℂ, s.re < C → I s * hb'.eval ((q : ℂ) ^ (-s)) = ha'.eval ((q : ℂ) ^ (-s)) := by
    intro d ha' hb' hae hbe
    obtain ⟨C0, hC⟩ := hv
    refine ⟨min C0 M, fun s hs => ?_⟩
    have h1 := hC s (lt_of_lt_of_le hs (min_le_left _ _))
    rw [hae, hbe, eval_mul, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h1
    have hne : ((q : ℂ) ^ (-s) - x₀) ^ d ≠ 0 :=
      pow_ne_zero _ (sub_ne_zero.mpr (cpow_neg_ne_of_re_ne hq (ne_of_lt (lt_of_lt_of_le hs (min_le_right _ _)))))
    apply mul_left_cancel₀ hne
    linear_combination h1
  have hmul : ∀ (p p' : ℂ[X]) (d : ℕ), p ≠ 0 → p = (X - C x₀) ^ d * p' →
      p' ≠ 0 ∧ rootMultiplicity x₀ p = d + rootMultiplicity x₀ p' := by
    intro p p' d hp hpe
    have hp' : p' ≠ 0 := by rintro rfl; rw [mul_zero] at hpe; exact hp hpe
    refine ⟨hp', ?_⟩
    rw [hpe, rootMultiplicity_mul (by rw [← hpe]; exact hp), rootMultiplicity_X_sub_C_pow]
  by_cases hcase : ha = 0 ∨ rootMultiplicity x₀ hb ≤ rootMultiplicity x₀ ha
  · obtain ⟨hb', hbe⟩ := pow_rootMultiplicity_dvd hb x₀
    obtain ⟨ha', hae⟩ : (X - C x₀) ^ rootMultiplicity x₀ hb ∣ ha := by
      rcases hcase with h | h
      · rw [h]; exact dvd_zero _
      · exact (pow_dvd_pow _ h).trans (pow_rootMultiplicity_dvd ha x₀)
    obtain ⟨hb'0, hm⟩ := hmul hb hb' _ hb0 hbe
    have hroot : hb'.eval x₀ ≠ 0 := by
      have h0 : rootMultiplicity x₀ hb' = 0 := by omega
      rw [rootMultiplicity_eq_zero_iff] at h0
      intro h; exact hb'0 (h0 h)
    exact ⟨ha', hb', _, hae, hbe, hroot, hμ ha' hb' hb'0 (hval _ ha' hb' hae hbe)⟩
  · exfalso
    simp only [not_or, not_le] at hcase
    obtain ⟨ha0, hlt⟩ := hcase
    obtain ⟨ha', hae⟩ := pow_rootMultiplicity_dvd ha x₀
    obtain ⟨hb', hbe⟩ : (X - C x₀) ^ rootMultiplicity x₀ ha ∣ hb :=
      (pow_dvd_pow _ hlt.le).trans (pow_rootMultiplicity_dvd hb x₀)
    obtain ⟨hb'0, hmb⟩ := hmul hb hb' _ hb0 hbe
    obtain ⟨ha'0, hma⟩ := hmul ha ha' _ ha0 hae
    have ha'r : ha'.eval x₀ ≠ 0 := by
      have h0 : rootMultiplicity x₀ ha' = 0 := by omega
      rw [rootMultiplicity_eq_zero_iff] at h0
      intro h; exact ha'0 (h0 h)
    have hb'r : hb'.eval x₀ = 0 := (rootMultiplicity_pos hb'0).mp (by omega)
    have := hμ ha' hb' hb'0 (hval _ ha' hb' hae hbe)
    rw [hb'r, mul_zero] at this
    exact ha'r this.symm

theorem diff_q {q : ℝ} (hq : 0 < q) (c : ℂ) (p : ℂ[X]) : Differentiable ℂ fun s : ℂ => p.eval ((q : ℂ) ^ (-(c * s))) := by
  intro s
  refine (Polynomial.differentiable p).differentiableAt.comp s ?_
  exact ((differentiableAt_id.const_mul c).neg).const_cpow (Or.inl (by exact_mod_cast hq.ne'))

theorem exists_good {q q' c c' : ℝ} (hq : 1 < q) (hq' : 1 < q') (hc : c ≠ 0) (hc' : c' ≠ 0) {p p' : ℂ[X]} (hp : p ≠ 0)
    (hp' : p' ≠ 0) (a : ℝ) : ∃ s : ℝ, a < s ∧ p.eval ((q : ℂ) ^ (-((c * s : ℝ) : ℂ))) ≠ 0 ∧
      p'.eval ((q' : ℂ) ^ (-((c' * s : ℝ) : ℂ))) ≠ 0 := by
  obtain ⟨s, hs, hn⟩ := ((Set.Ioi_infinite a).diff ((finite_zeros hq hc hp).union (finite_zeros hq' hc' hp'))).nonempty
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hn
  exact ⟨s, hs, hn.1, hn.2⟩

theorem cross_abs {q y : ℝ} (hq : 1 < q) (hy : 1 < y) {M M₀ : ℝ} {f₁ f₂ : ℤ → ℂ → ℂ}
    (hf₁ : ∀ t s, f₁ t s = ((q ^ t : ℝ) : ℂ) ^ s * f₁ t 0) (hf₂ : ∀ t s, f₂ t s = ((q ^ t : ℝ) : ℂ) ^ s * f₂ t 0)
    {K : ℂ → ℂ} (hK : ∀ s, K s ≠ 0) {pa pb ha₁ hb₁ ha₂ hb₂ : ℂ[X]} (hpb : pb ≠ 0) (hb₁0 : hb₁ ≠ 0) (hb₂0 : hb₂ ≠ 0)
    {I₁ I₂ : ℂ → ℂ}
    (hv₁ : ∃ C : ℝ, ∀ s : ℂ, s.re < C → I₁ s * hb₁.eval ((q : ℂ) ^ (-s)) = ha₁.eval ((q : ℂ) ^ (-s)))
    (hv₂ : ∃ C : ℝ, ∀ s : ℂ, s.re < C → I₂ s * hb₂.eval ((q : ℂ) ^ (-s)) = ha₂.eval ((q : ℂ) ^ (-s)))
    (hJ₁ : ∀ s : ℂ, M₀ ≤ s.re → ∃ J, HasSum (fun t => f₁ t s) J ∧
      pa.eval ((y : ℂ) ^ (-(2 * s))) * J * hb₁.eval ((q : ℂ) ^ (-s)) =
        K s * ha₁.eval ((q : ℂ) ^ (-s)) * pb.eval ((y : ℂ) ^ (-(2 * s))))
    (hJ₂ : ∀ s : ℂ, M₀ ≤ s.re → ∃ J, HasSum (fun t => f₂ t s) J ∧
      pa.eval ((y : ℂ) ^ (-(2 * s))) * J * hb₂.eval ((q : ℂ) ^ (-s)) =
        K s * ha₂.eval ((q : ℂ) ^ (-s)) * pb.eval ((y : ℂ) ^ (-(2 * s))))
    (hs₁ : Summable fun t => f₁ t M) (hs₂ : Summable fun t => f₂ t M) {μ₁ μ₂ : ℂ}
    (hμ₁ : ∀ ha hb : ℂ[X], hb ≠ 0 → (∃ C : ℝ, ∀ s : ℂ, s.re < C → I₁ s * hb.eval ((q : ℂ) ^ (-s)) = ha.eval ((q : ℂ) ^ (-s))) →
      μ₁ * hb.eval ((q : ℂ) ^ (-(M : ℂ))) = ha.eval ((q : ℂ) ^ (-(M : ℂ))))
    (hμ₂ : ∀ ha hb : ℂ[X], hb ≠ 0 → (∃ C : ℝ, ∀ s : ℂ, s.re < C → I₂ s * hb.eval ((q : ℂ) ^ (-s)) = ha.eval ((q : ℂ) ^ (-s))) →
      μ₂ * hb.eval ((q : ℂ) ^ (-(M : ℂ))) = ha.eval ((q : ℂ) ^ (-(M : ℂ)))) :
    (∑' t, f₁ t M) * μ₂ = (∑' t, f₂ t M) * μ₁ := by
  have hq0 : 0 < q := by linarith
  have hy0 : 0 < y := by linarith
  obtain ⟨ha₁', hb₁', d₁, hae₁, hbe₁, hr₁, hm₁⟩ := reduce hq hμ₁ hb₁0 hv₁
  obtain ⟨ha₂', hb₂', d₂, hae₂, hbe₂, hr₂, hm₂⟩ := reduce hq hμ₂ hb₂0 hv₂
  set x₀ : ℂ := (q : ℂ) ^ (-(M : ℂ)) with hx₀
  have hser : ∀ (f : ℤ → ℂ → ℂ), (∀ t s, f t s = ((q ^ t : ℝ) : ℂ) ^ s * f t 0) →
      ∀ s, ser q (fun t => f t 0) s = ∑' t, f t s := by
    intro f hf s
    exact tsum_congr fun t => by rw [hf t s]; ring
  have hsumm : ∀ (f : ℤ → ℂ → ℂ), (∀ t s, f t s = ((q ^ t : ℝ) : ℂ) ^ s * f t 0) →
      ∀ s, Summable (fun t => f t s) → Summable fun t => (fun t => f t 0) t * ((q ^ t : ℝ) : ℂ) ^ s := by
    intro f hf s h
    refine h.congr fun t => ?_
    rw [hf t s]; ring
  have hid : ∀ (f : ℤ → ℂ → ℂ) (ha hb ha' hb' : ℂ[X]) (d : ℕ), (∀ t s, f t s = ((q ^ t : ℝ) : ℂ) ^ s * f t 0) →
      ha = (X - C x₀) ^ d * ha' → hb = (X - C x₀) ^ d * hb' →
      (∀ s : ℂ, M₀ ≤ s.re → ∃ J, HasSum (fun t => f t s) J ∧
        pa.eval ((y : ℂ) ^ (-(2 * s))) * J * hb.eval ((q : ℂ) ^ (-s)) =
          K s * ha.eval ((q : ℂ) ^ (-s)) * pb.eval ((y : ℂ) ^ (-(2 * s)))) →
      ∀ s : ℂ, max M₀ M < s.re → pa.eval ((y : ℂ) ^ (-(2 * s))) * ser q (fun t => f t 0) s * hb'.eval ((q : ℂ) ^ (-s)) =
        (K s * pb.eval ((y : ℂ) ^ (-(2 * s)))) * ha'.eval ((q : ℂ) ^ (-s)) := by
    intro f ha hb ha' hb' d hf hae hbe hJ s hs
    obtain ⟨J, hJs, heq⟩ := hJ s (le_trans (le_max_left M₀ M) hs.le)
    rw [hser f hf, hJs.tsum_eq]
    rw [hae, hbe, eval_mul, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at heq
    have hne : ((q : ℂ) ^ (-s) - x₀) ^ d ≠ 0 :=
      pow_ne_zero _ (sub_ne_zero.mpr (cpow_neg_ne_of_re_ne hq (ne_of_gt (lt_of_le_of_lt (le_max_right M₀ M) hs))))
    apply mul_left_cancel₀ hne
    linear_combination heq
  have hid₁ := hid f₁ ha₁ hb₁ ha₁' hb₁' d₁ hf₁ hae₁ hbe₁ hJ₁
  have hid₂ := hid f₂ ha₂ hb₂ ha₂' hb₂' d₂ hf₂ hae₂ hbe₂ hJ₂
  have hsM : ∀ (f : ℤ → ℂ → ℂ), (∀ t s, f t s = ((q ^ t : ℝ) : ℂ) ^ s * f t 0) →
      (∀ s : ℂ, M₀ ≤ s.re → ∃ J, HasSum (fun t => f t s) J ∧ True) →
      ∀ s : ℂ, M₀ ≤ s.re → Summable fun t => (fun t => f t 0) t * ((q ^ t : ℝ) : ℂ) ^ s := by
    intro f hf hJ s hs
    obtain ⟨J, hJs, -⟩ := hJ s hs
    exact hsumm f hf s hJs.summable
  have hsM₁ := hsM f₁ hf₁ fun s hs => by obtain ⟨J, h, -⟩ := hJ₁ s hs; exact ⟨J, h, trivial⟩
  have hsM₂ := hsM f₂ hf₂ fun s hs => by obtain ⟨J, h, -⟩ := hJ₂ s hs; exact ⟨J, h, trivial⟩
  have hA : Continuous fun s : ℂ => pa.eval ((y : ℂ) ^ (-(2 * s))) := (diff_q hy0 2 pa).continuous
  have hB₁ : Differentiable ℂ fun s : ℂ => hb₁'.eval ((q : ℂ) ^ (-s)) := by simpa using diff_q hq0 1 hb₁'
  have hB₂ : Differentiable ℂ fun s : ℂ => hb₂'.eval ((q : ℂ) ^ (-s)) := by simpa using diff_q hq0 1 hb₂'
  have hC₁ : Differentiable ℂ fun s : ℂ => ha₁'.eval ((q : ℂ) ^ (-s)) := by simpa using diff_q hq0 1 ha₁'
  have hC₂ : Differentiable ℂ fun s : ℂ => ha₂'.eval ((q : ℂ) ^ (-s)) := by simpa using diff_q hq0 1 ha₂'
  have hne : (∃ s : ℂ, max M₀ M < s.re ∧ pa.eval ((y : ℂ) ^ (-(2 * s))) ≠ 0) ∨
      ∀ s : ℂ, max M₀ M < s.re → ha₁'.eval ((q : ℂ) ^ (-s)) = 0 ∧ ha₂'.eval ((q : ℂ) ^ (-s)) = 0 := by
    by_cases hpa : pa = 0
    · right
      have hz : ∀ (ha' : ℂ[X]), (∀ s : ℂ, max M₀ M < s.re → pa.eval ((y : ℂ) ^ (-(2 * s))) * ser q (fun t => 0) s * 0 =
          (K s * pb.eval ((y : ℂ) ^ (-(2 * s)))) * ha'.eval ((q : ℂ) ^ (-s))) → ha' = 0 := by
        intro ha' h
        by_contra h0
        obtain ⟨s, hs, h1, h2⟩ := exists_good hq hy one_ne_zero two_ne_zero h0 hpb (max M₀ M)
        have h3 := h (s : ℂ) (by rw [Complex.ofReal_re]; exact hs)
        push_cast at h1 h2
        rw [one_mul] at h1
        rw [mul_zero, eq_comm] at h3
        rcases mul_eq_zero.mp h3 with h4 | h4
        · rcases mul_eq_zero.mp h4 with h5 | h5
          · exact hK _ h5
          · exact h2 h5
        · exact h1 h4
      have e₁ : ha₁' = 0 := hz ha₁' fun s hs => by
        have := hid₁ s hs; rw [hpa, eval_zero, zero_mul, zero_mul] at this; rw [hpa]; simpa using this
      have e₂ : ha₂' = 0 := hz ha₂' fun s hs => by
        have := hid₂ s hs; rw [hpa, eval_zero, zero_mul, zero_mul] at this; rw [hpa]; simpa using this
      intro s _
      simp [e₁, e₂]
    · left
      obtain ⟨s, hs, h1, -⟩ := exists_good hy hy two_ne_zero two_ne_zero hpa hpa (max M₀ M)
      refine ⟨(s : ℂ), by rw [Complex.ofReal_re]; exact hs, ?_⟩
      push_cast at h1
      exact h1
  have key := cross_core hq0 hA hB₁ hB₂ hC₁ hC₂ hsM₁ hsM₂ (hsumm f₁ hf₁ M hs₁) (hsumm f₂ hf₂ M hs₂) hid₁ hid₂ hne
  rw [hser f₁ hf₁, hser f₂ hf₂] at key
  rw [← hx₀, ← hm₁, ← hm₂] at key
  apply mul_right_cancel₀ (mul_ne_zero hr₁ hr₂)
  linear_combination key
end ArtinGaloisProofs.SliceClassKernel
