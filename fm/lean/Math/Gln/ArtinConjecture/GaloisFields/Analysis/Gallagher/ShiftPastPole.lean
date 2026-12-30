import Gln.ArtinConjecture.GaloisFields.Analysis.IntegralEstimates.RectangleResidue
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Set
noncomputable section
namespace ArtinGaloisProofs.GallagherWindowSum
open ArtinGaloisProofs.A6Shift

theorem bd_v {F : ℂ → ℂ} {a m b u v : ℝ} (h₁ : IntervalIntegrable (fun x : ℝ => F (x + u * I)) volume a m)
    (h₂ : IntervalIntegrable (fun x : ℝ => F (x + u * I)) volume m b)
    (h₃ : IntervalIntegrable (fun x : ℝ => F (x + v * I)) volume a m)
    (h₄ : IntervalIntegrable (fun x : ℝ => F (x + v * I)) volume m b) :
    bd F a b u v = bd F a m u v + bd F m b u v := by
  unfold bd
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,
    ← intervalIntegral.integral_add_adjacent_intervals h₃ h₄]
  ring

theorem bd_h {F : ℂ → ℂ} {a b u m v : ℝ} (h₁ : IntervalIntegrable (fun t : ℝ => F (a + t * I)) volume u m)
    (h₂ : IntervalIntegrable (fun t : ℝ => F (a + t * I)) volume m v)
    (h₃ : IntervalIntegrable (fun t : ℝ => F (b + t * I)) volume u m)
    (h₄ : IntervalIntegrable (fun t : ℝ => F (b + t * I)) volume m v) :
    bd F a b u v = bd F a b u m + bd F a b m v := by
  unfold bd
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,
    ← intervalIntegral.integral_add_adjacent_intervals h₃ h₄]
  ring

theorem bd_norm {F : ℂ → ℂ} {ρ M : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ z : ℂ, |z.re| ≤ ρ → |z.im| ≤ ρ → (|z.re| = ρ ∨ |z.im| = ρ) → ‖F z‖ ≤ M) :
    ‖bd F (-ρ) ρ (-ρ) ρ‖ ≤ 8 * ρ * M := by
  have hu : ∀ t : ℝ, t ∈ uIoc (-ρ) ρ → |t| ≤ ρ := by
    intro t ht
    rw [uIoc_of_le (by linarith)] at ht
    rw [abs_le]; exact ⟨ht.1.le, ht.2⟩
  have n1 : ∀ c : ℝ, |c| = ρ → ‖∫ t in (-ρ)..ρ, F (c + t * I)‖ ≤ 2 * ρ * M := by
    intro c hc
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht =>
      h _ (by simp [hc]) (by simpa using hu t ht) (Or.inl (by simp [hc]))).trans (le_of_eq ?_)
    rw [abs_of_nonneg (by linarith)]; ring
  have n2 : ∀ c : ℝ, |c| = ρ → ‖∫ x in (-ρ)..ρ, F (x + c * I)‖ ≤ 2 * ρ * M := by
    intro c hc
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht =>
      h _ (by simpa using hu t ht) (by simp [hc]) (Or.inr (by simp [hc]))).trans (le_of_eq ?_)
    rw [abs_of_nonneg (by linarith)]; ring
  have a1 := n1 ρ (abs_of_nonneg hρ)
  have a2 := n1 (-ρ) (by rw [abs_neg, abs_of_nonneg hρ])
  have a3 := n2 ρ (abs_of_nonneg hρ)
  have a4 := n2 (-ρ) (by rw [abs_neg, abs_of_nonneg hρ])
  unfold bd
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl).trans ?_
  simp only [norm_mul, norm_I, one_mul]
  linarith

theorem shift_sq' {F : ℂ → ℂ} {a ρ : ℝ} {w v : ℝ → ℝ} {M : ℝ} (ha : a < -ρ) (hρ : 0 < ρ)
    (hF : DifferentiableOn ℂ F {z | a ≤ z.re ∧ z ≠ 0})
    (hw : ∀ z : ℂ, a ≤ z.re → z.re ≤ ρ → (z.re = a ∨ z.re = ρ ∨ 1 ≤ |z.im|) → ‖F z‖ ≤ w z.im)
    (hwi : Integrable w) (hw0 : Tendsto w (cocompact ℝ) (nhds 0))
    (hM : ∀ z : ℂ, |z.re| ≤ ρ → |z.im| ≤ ρ → (|z.re| = ρ ∨ |z.im| = ρ) → ‖F z‖ ≤ M)
    (hvi : Integrable v) (hv : ∀ t : ℝ, ‖F (a + t * I)‖ ≤ v t) :
    ‖∫ t : ℝ, F (ρ + t * I)‖ ≤ (∫ t : ℝ, v t) + 8 * ρ * M := by
  have hc : ∀ c : ℝ, a ≤ c → c ≠ 0 → Continuous fun t : ℝ => F (c + t * I) := fun c h1 h2 =>
    hF.continuousOn.comp_continuous (by fun_prop) fun t =>
      ⟨by simpa using h1, fun h => h2 (by simpa using congrArg Complex.re h)⟩
  have hh : ∀ u c d : ℝ, u ≠ 0 → a ≤ c → a ≤ d → IntervalIntegrable (fun x : ℝ => F (x + u * I)) volume c d :=
    fun u c d hu h1 h2 => (hF.continuousOn.comp (by fun_prop) fun x hx =>
      ⟨by simpa using (le_min h1 h2).trans hx.1, fun h => hu (by simpa using congrArg Complex.im h)⟩).intervalIntegrable
  have hi : ∀ c : ℝ, a ≤ c → c ≤ ρ → c ≠ 0 → (c = a ∨ c = ρ) → Integrable fun t : ℝ => F (c + t * I) := by
    intro c h1 h2 h3 h4
    refine hwi.mono' (hc c h1 h3).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    have := hw (c + t * I) (by simpa using h1) (by simpa using h2)
      (by rcases h4 with h | h; exacts [Or.inl (by simp [h]), Or.inr (Or.inl (by simp [h]))])
    simpa using this
  have iρ := hi ρ (by linarith) le_rfl hρ.ne' (Or.inr rfl)
  have ia := hi a le_rfl (by linarith) (by linarith) (Or.inl rfl)
  set q := bd F (-ρ) ρ (-ρ) ρ
  have key : ∀ U : ℝ, ρ < U → bd F a ρ (-U) U = q := by
    intro U hU
    have v : ∀ c u v : ℝ, a ≤ c → c ≠ 0 → IntervalIntegrable (fun t : ℝ => F (c + t * I)) volume u v :=
      fun c u v h1 h2 => (hc c h1 h2).intervalIntegrable _ _
    rw [bd_v (m := -ρ) (hh _ _ _ (by linarith) le_rfl (by linarith)) (hh _ _ _ (by linarith) (by linarith) (by linarith))
      (hh _ _ _ (by linarith) le_rfl (by linarith)) (hh _ _ _ (by linarith) (by linarith) (by linarith)),
      bd_zero (by linarith) (by linarith) (hF.mono ?_),
      bd_h (m := -ρ) (v _ _ _ (by linarith) (by linarith)) (v _ _ _ (by linarith) (by linarith))
        (v _ _ _ (by linarith) (by linarith)) (v _ _ _ (by linarith) (by linarith)),
      bd_zero (by linarith) (by linarith) (hF.mono ?_),
      bd_h (m := ρ) (v _ _ _ (by linarith) (by linarith)) (v _ _ _ (by linarith) (by linarith))
        (v _ _ _ (by linarith) (by linarith)) (v _ _ _ (by linarith) (by linarith)),
      bd_zero (u := ρ) (by linarith) (by linarith) (hF.mono ?_), zero_add, zero_add, add_zero]
    · rintro z ⟨h1, -, h3, -⟩
      exact ⟨by linarith, fun h => by simp [h] at h3; linarith⟩
    · rintro z ⟨h1, -, -, h4⟩
      exact ⟨by linarith, fun h => by simp [h] at h4; linarith⟩
    · rintro z ⟨h1, h2, -, -⟩
      exact ⟨by linarith, fun h => by simp [h] at h2; linarith⟩
  have hwv : ∀ u : ℝ, 1 ≤ |u| → ‖∫ x in a..ρ, F (x + u * I)‖ ≤ w u * (ρ - a) := by
    intro u hu
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_).trans (le_of_eq
      (by rw [abs_of_nonneg (by linarith : 0 ≤ ρ - a)]))
    rw [uIoc_of_le (by linarith)] at hx
    simpa using hw (x + u * I) (by simpa using hx.1.le) (by simpa using hx.2) (Or.inr (Or.inr (by simpa using hu)))
  have t0 : ∀ f : ℝ → ℝ, Tendsto f atTop (cocompact ℝ) → (∀ U ≥ (1 : ℝ), 1 ≤ |f U|) →
      Tendsto (fun U : ℝ => ∫ x in a..ρ, F (x + f U * I)) atTop (nhds 0) := by
    intro f hf hf1
    refine squeeze_zero_norm' ?_ (by simpa using ((hw0.comp hf).mul_const (ρ - a)))
    filter_upwards [eventually_ge_atTop 1] with U hU using hwv _ (hf1 U hU)
  have hlim : Tendsto (fun U : ℝ => bd F a ρ (-U) U) atTop
      (nhds (I * (∫ t : ℝ, F (ρ + t * I)) - I * (∫ t : ℝ, F (a + t * I)) + 0 - 0)) := by
    have L1 := intervalIntegral_tendsto_integral iρ tendsto_neg_atTop_atBot tendsto_id
    have L2 := intervalIntegral_tendsto_integral ia tendsto_neg_atTop_atBot tendsto_id
    have L3 := t0 (fun U => -U) (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)
      fun U hU => by rw [abs_neg]; exact hU.trans (le_abs_self U)
    have L4 := t0 id (tendsto_id.mono_right atTop_le_cocompact) fun U hU => hU.trans (le_abs_self U)
    exact (((L1.const_mul I).sub (L2.const_mul I)).add L3).sub L4
  have eq : I * (∫ t : ℝ, F (ρ + t * I)) - I * (∫ t : ℝ, F (a + t * I)) + 0 - 0 = q :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop ρ] with U hU using (key U hU).symm))
  have e : I * (∫ t : ℝ, F (ρ + t * I)) = q + I * (∫ t : ℝ, F (a + t * I)) := by linear_combination eq
  have n := congrArg norm e
  rw [norm_mul, norm_I, one_mul] at n
  rw [n, add_comm]
  refine (norm_add_le _ _).trans (add_le_add ?_ (bd_norm hρ.le hM))
  rw [norm_mul, norm_I, one_mul]
  exact norm_integral_le_of_norm_le hvi (Eventually.of_forall hv)

end ArtinGaloisProofs.GallagherWindowSum
