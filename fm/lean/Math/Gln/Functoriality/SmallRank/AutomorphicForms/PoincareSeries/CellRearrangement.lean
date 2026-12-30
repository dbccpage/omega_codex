import Mathlib
open MeasureTheory
noncomputable section
namespace AdelicSymplecticBasics

theorem weight_int (σ U : ℝ) (hU : 0 < U) {γ : ℝ → ℂ} (cγ : Continuous γ) {C m : ℝ}
    (hγ : ∀ τ, ‖γ τ‖ ≤ C * (1 + |τ|) ^ m) : Integrable fun τ : ℝ =>
      Complex.exp ((σ + τ * Complex.I) ^ 2) * (U : ℂ) ^ (σ + τ * Complex.I : ℂ) * γ τ := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hγ 0)
  refine Integrable.mono' ((integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul
      (U ^ σ * C * Real.exp (σ ^ 2 + m ^ 2 / 2)))
    (Continuous.aestronglyMeasurable ?_) (Filter.Eventually.of_forall fun τ => ?_)
  · exact ((by fun_prop : Continuous _).mul (Continuous.const_cpow (by fun_prop)
      (Or.inl (by exact_mod_cast hU.ne')))).mul cγ
  rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_pos hU]
  have e1 : ((σ + τ * Complex.I : ℂ) ^ 2).re = σ ^ 2 - τ ^ 2 := by simp [sq]
  have e2 : (σ + τ * Complex.I : ℂ).re = σ := by simp
  have h1 : (1 + |τ|) ^ m ≤ Real.exp (m ^ 2 / 2 + τ ^ 2 / 2) := by
    have hp : 0 < 1 + |τ| := by positivity
    rw [Real.rpow_def_of_pos hp]
    have l1 := Real.log_le_sub_one_of_pos hp
    have l0 : 0 ≤ Real.log (1 + |τ|) := Real.log_nonneg (by linarith [abs_nonneg τ])
    refine Real.exp_le_exp.2 ?_
    nlinarith [sq_nonneg (Real.log (1 + |τ|) - m), sq_abs τ, abs_nonneg τ]
  rw [e1, e2]
  calc _ ≤ Real.exp (σ ^ 2 - τ ^ 2) * U ^ σ * (C * Real.exp (m ^ 2 / 2 + τ ^ 2 / 2)) := by
        gcongr; exact (hγ τ).trans (by gcongr)
    _ = U ^ σ * C * (Real.exp (σ ^ 2 - τ ^ 2) * Real.exp (m ^ 2 / 2 + τ ^ 2 / 2)) := by ring
    _ = _ := by
        rw [mul_assoc (U ^ σ * C), ← Real.exp_add, ← Real.exp_add]; congr 2; ring

theorem tsum_three {I Y X : Type} {A : Y → Type} (p : (Σ _ : I, Σ y : Y, A y) → X)
    (hp : Function.Injective p) (f : X → ℂ) (hf : Summable f) (hs : ∀ x, f x ≠ 0 → x ∈ Set.range p) :
    ∑' x, f x = ∑' i, ∑' y, ∑' a, f (p ⟨i, y, a⟩) := by
  have hs1 : Summable fun j => f (p j) := hf.comp_injective hp
  rw [← hp.tsum_eq (f := f) hs, hs1.tsum_sigma]
  exact tsum_congr fun i => (hs1.sigma_factor i).tsum_sigma

theorem cell_expand {I Y X : Type} {A : Y → Type} [∀ y, Countable (A y)]
    (p : (Σ _ : I, Σ y : Y, A y) → X) (hp : Function.Injective p) (Φ : ℝ → X → ℂ)
    (hc : ∀ x, Continuous fun τ => Φ τ x) (hs : ∀ τ x, Φ τ x ≠ 0 → x ∈ Set.range p) {K : ℝ}
    (hK : ∀ τ (s : Finset X), ∑ x ∈ s, ‖Φ τ x‖ ≤ K) {H : ℝ → ℂ} (hH : Integrable H) (c : ℂ) :
    ∑' x, c * ∫ τ, H τ * Φ τ x = ∑' i, ∑' y, c * ∫ τ, H τ * ∑' a, Φ τ (p ⟨i, y, a⟩) := by
  have hint : ∀ x, Integrable fun τ => H τ * Φ τ x := fun x =>
    hH.mul_bdd (c := K) (hc x).aestronglyMeasurable
      (.of_forall fun τ => by simpa using hK τ {x})
  have hsum : Summable fun x => ∫ τ, ‖H τ * Φ τ x‖ := by
    refine summable_of_sum_le (c := ∫ τ, ‖H τ‖ * K) (fun x => integral_nonneg fun _ => norm_nonneg _)
      fun s => ?_
    rw [← integral_finsetSum _ fun x _ => (hint x).norm]
    refine integral_mono (integrable_finsetSum _ fun x _ => (hint x).norm) (hH.norm.mul_const K)
      fun τ => ?_
    simp only [norm_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hK τ s) (norm_nonneg _)
  have h0 : Summable fun x => ∫ τ, H τ * Φ τ x :=
    hsum.of_norm_bounded fun x => norm_integral_le_integral_norm _
  rw [tsum_three p hp _ (h0.mul_left c)]
  · refine tsum_congr fun i => tsum_congr fun y => ?_
    have hq : Function.Injective fun a : A y => p ⟨i, y, a⟩ := fun a a' h => by
      simpa using hp h
    have h1 : Summable fun a : A y => ∫ τ, ‖H τ * Φ τ (p ⟨i, y, a⟩)‖ := hsum.comp_injective hq
    rw [tsum_mul_left, integral_tsum_of_summable_integral_norm
      (F := fun a τ => H τ * Φ τ (p ⟨i, y, a⟩)) (fun a => hint _) h1]
    simp only [tsum_mul_left]
  · intro x hx
    by_contra h
    have : ∀ τ, Φ τ x = 0 := fun τ => by_contra fun h' => h (hs τ x h')
    exact hx (by simp [this])
end AdelicSymplecticBasics
