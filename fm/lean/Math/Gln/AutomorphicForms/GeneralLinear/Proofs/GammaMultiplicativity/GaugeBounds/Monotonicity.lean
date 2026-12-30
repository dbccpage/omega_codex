import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.GlobalIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.GaugeComparison

open NumberField IsDedekindDomain RamanujanSelberg
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.Monotonicity₂

variable {k : Type} [Field k] [NumberField k]

theorem integral_adele_mul {x y : Ad k} (hx : IsIntegralAdele₂ x) (hy : IsIntegralAdele₂ y) : IsIntegralAdele₂ (x * y) := fun v => by
  rw [map_mul, norm_mul]; exact mul_le_one₀ (hx v) (norm_nonneg _) (hy v)

theorem fac (hln : IdeleLogNormProperties k) (M : (Ad k)ˣ) (s : ℝ) (hs : 0 ≤ s) (D : ℕ) (hD : s * Module.finrank ℚ k ≤ D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ β : (Ad k)ˣ, IsIntegralAdele₂ (M.val * β.val) → Real.exp (s * ln β) ≤ K * (1 + ‖pinf β.val‖) ^ D := by
  set d : ℝ := ((Module.finrank ℚ k : ℕ) : ℝ) with hd
  have hd0 : 0 ≤ d := by positivity
  set cM : ℝ := ‖pinf M.val‖ + 1 with hcM
  have hc1 : 1 ≤ cM := by have := norm_nonneg (pinf M.val); linarith
  refine ⟨Real.exp (-s * ln M) * cM ^ (s * d), by positivity, fun β hβ => ?_⟩
  set b : ℝ := ‖pinf β.val‖ with hb
  have hb0 : 0 ≤ b := norm_nonneg _
  have hy1 : 1 ≤ cM * (1 + b) := by nlinarith
  have hy0 : 0 < cM * (1 + b) := by linarith
  have h1 : ln (M * β) ≤ d * Real.log ‖pinf (M * β).val‖ := hln.le (M * β) _ ⟨le_rfl, by rw [Units.val_mul]; exact hβ⟩
  have hx : ‖pinf (M * β).val‖ ≤ cM * (1 + b) := by
    rw [Units.val_mul, map_mul]
    refine le_trans (norm_mul_le _ _) ?_
    nlinarith [norm_nonneg (pinf M.val)]
  have h2 : Real.log ‖pinf (M * β).val‖ ≤ Real.log (cM * (1 + b)) := by
    rcases (norm_nonneg (pinf (M * β).val)).eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero]; exact Real.log_nonneg hy1
    · exact Real.log_le_log h0 hx
  have h3 : ln β = ln (M * β) - ln M := by rw [hln.mul]; ring
  have h4 : s * ln β ≤ -s * ln M + Real.log (cM * (1 + b)) * (s * d) := by
    rw [h3]
    have : s * ln (M * β) ≤ s * (d * Real.log (cM * (1 + b))) := mul_le_mul_of_nonneg_left (le_trans h1 (mul_le_mul_of_nonneg_left h2 hd0)) hs
    nlinarith
  calc Real.exp (s * ln β) ≤ Real.exp (-s * ln M + Real.log (cM * (1 + b)) * (s * d)) := Real.exp_le_exp.mpr h4
    _ = Real.exp (-s * ln M) * (cM * (1 + b)) ^ (s * d) := by rw [Real.exp_add, Real.rpow_def_of_pos hy0]
    _ = Real.exp (-s * ln M) * cM ^ (s * d) * (1 + b) ^ (s * d) := by rw [Real.mul_rpow (by linarith) (by linarith)]; ring
    _ ≤ Real.exp (-s * ln M) * cM ^ (s * d) * (1 + b) ^ D := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hD

theorem step (K : ℝ) (hK : 0 ≤ K) (M₁ M : (Ad k)ˣ) (r₁ r : ℝ) (N D : ℕ) (hM : ∀ x : Ad k, IsIntegralAdele₂ (M₁.val * x) → IsIntegralAdele₂ (M.val * x))
    (hf : ∀ β : (Ad k)ˣ, IsIntegralAdele₂ (M₁.val * β.val) → Real.exp ((r - r₁) * ln β) ≤ K * (1 + ‖pinf β.val‖) ^ D) (β : (Ad k)ˣ) :
    gz (N + D) M₁ β.val * Real.exp (-r₁ * ln β) ≤ K * (gz N M β.val * Real.exp (-r * ln β)) := by
  unfold gz
  by_cases h : IsIntegralAdele₂ (M₁.val * β.val)
  · rw [if_pos h, if_pos (hM _ h)]
    have hb : 0 < 1 + ‖pinf β.val‖ := by have := norm_nonneg (pinf β.val); linarith
    have h1 := hf β h
    have e : Real.exp (-r₁ * ln β) = Real.exp ((r - r₁) * ln β) * Real.exp (-r * ln β) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e, pow_add, mul_inv]
    have hp : 0 < (1 + ‖pinf β.val‖) ^ D := pow_pos hb _
    have h2 : ((1 + ‖pinf β.val‖) ^ D)⁻¹ * Real.exp ((r - r₁) * ln β) ≤ K := by
      rw [inv_mul_le_iff₀ hp]; linarith [mul_comm K ((1 + ‖pinf β.val‖) ^ D)]
    have hn : 0 ≤ ((1 + ‖pinf β.val‖) ^ N)⁻¹ * Real.exp (-r * ln β) := by positivity
    calc _ = (((1 + ‖pinf β.val‖) ^ D)⁻¹ * Real.exp ((r - r₁) * ln β)) * (((1 + ‖pinf β.val‖) ^ N)⁻¹ * Real.exp (-r * ln β)) := by ring
      _ ≤ K * (((1 + ‖pinf β.val‖) ^ N)⁻¹ * Real.exp (-r * ln β)) := mul_le_mul_of_nonneg_right h2 hn
  · rw [if_neg h, zero_mul]
    apply mul_nonneg hK
    apply mul_nonneg _ (Real.exp_pos _).le
    split_ifs
    · have := norm_nonneg (pinf β.val); positivity
    · exact le_rfl

theorem up1 (hln : IdeleLogNormProperties k) {m : ℕ} (A : G k m → ℂ) (r₁ r : ℝ) (hr : r₁ ≤ r)
    (hA : ∀ (C : ℝ) (N : ℕ), ∃ (M : (Ad k)ˣ) (B : ℝ), ∀ y t o, Uni y → o ∈ BoundedEntriesSet₂ C → ‖A (y * dg t * o)‖ ≤ B * ∏ i, gz N M (rt t i).val * Real.exp (-r₁ * ln (rt t i))) (C : ℝ) (N : ℕ) :
    ∃ (M₁ : (Ad k)ˣ) (B : ℝ), 0 ≤ B ∧ ∀ M : (Ad k)ˣ, (∀ x : Ad k, IsIntegralAdele₂ (M₁.val * x) → IsIntegralAdele₂ (M.val * x)) → ∀ y t o, Uni y → o ∈ BoundedEntriesSet₂ C →
      ‖A (y * dg t * o)‖ ≤ B * ∏ i, gz N M (rt t i).val * Real.exp (-r * ln (rt t i)) := by
  obtain ⟨D, hD⟩ := exists_nat_ge ((r - r₁) * Module.finrank ℚ k)
  obtain ⟨M₁, B, hB⟩ := hA C (N + D)
  obtain ⟨K, hK, hf⟩ := fac hln M₁ (r - r₁) (by linarith) D hD
  refine ⟨M₁, |B| * K ^ m, by positivity, fun M hM y t o hy ho => ?_⟩
  have h1 := hB y t o hy ho
  have hnn : ∀ i : Fin m, 0 ≤ gz (N + D) M₁ (rt t i).val * Real.exp (-r₁ * ln (rt t i)) := fun i => by
    apply mul_nonneg _ (Real.exp_pos _).le
    unfold gz
    split_ifs
    · have := norm_nonneg (pinf (rt t i).val); positivity
    · exact le_rfl
  have h2 : ∏ i, gz (N + D) M₁ (rt t i).val * Real.exp (-r₁ * ln (rt t i)) ≤ ∏ i : Fin m, K * (gz N M (rt t i).val * Real.exp (-r * ln (rt t i))) :=
    Finset.prod_le_prod₀ (fun i _ => hnn i) fun i _ => step K hK M₁ M r₁ r N D hM hf _
  have h3 : ∏ i : Fin m, K * (gz N M (rt t i).val * Real.exp (-r * ln (rt t i))) = K ^ m * ∏ i, gz N M (rt t i).val * Real.exp (-r * ln (rt t i)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [h3] at h2
  calc ‖A (y * dg t * o)‖ ≤ B * ∏ i, gz (N + D) M₁ (rt t i).val * Real.exp (-r₁ * ln (rt t i)) := h1
    _ ≤ |B| * ∏ i, gz (N + D) M₁ (rt t i).val * Real.exp (-r₁ * ln (rt t i)) := mul_le_mul_of_nonneg_right (le_abs_self B) (Finset.prod_nonneg fun i _ => hnn i)
    _ ≤ |B| * (K ^ m * ∏ i, gz N M (rt t i).val * Real.exp (-r * ln (rt t i))) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ = _ := by ring

theorem main : AdelicAnalysis.St_cmp → ReductionTheory.St_mat → AdelicAnalysis.St_box → AdelicAnalysis.St_bas → AdelicAnalysis.AllIdeleLogNormProperties → GaugeLinearCombination := by
  intro _ _ _ hbas hln k _ _ m A B a b hA hB
  obtain ⟨hAc, r₁, hA'⟩ := hA
  obtain ⟨hBc, r₂, hB'⟩ := hB
  refine ⟨(continuous_const.mul hAc).add (continuous_const.mul hBc), max r₁ r₂, fun C N => ?_⟩
  obtain ⟨M₁, B₁, hB₁, h1⟩ := up1 (hln k) A r₁ (max r₁ r₂) (le_max_left _ _) hA' C N
  obtain ⟨M₂, B₂, hB₂, h2⟩ := up1 (hln k) B r₂ (max r₁ r₂) (le_max_right _ _) hB' C N
  obtain ⟨n₁, hn₁, hi₁⟩ := (hbas k).den M₁.val
  obtain ⟨n₂, hn₂, hi₂⟩ := (hbas k).den M₂.val
  set U₁ := GeneralLinearForms.Proofs₂.TestFunctionGauge.natCastIdele k n₁ hn₁ with hU₁
  set U₂ := GeneralLinearForms.Proofs₂.TestFunctionGauge.natCastIdele k n₂ hn₂ with hU₂
  have v₁ : U₁.val = (n₁ : Ad k) := GeneralLinearForms.Proofs₂.TestFunctionGauge.natCastIdele_val n₁ hn₁
  have v₂ : U₂.val = (n₂ : Ad k) := GeneralLinearForms.Proofs₂.TestFunctionGauge.natCastIdele_val n₂ hn₂
  have hN1 : IsIntegralAdele₂ (n₁ : Ad k) := fun v => by
    have := (hbas k).nrm v ((n₁ : ℕ) : v.adicCompletion k)
    rw [map_natCast]
    exact (this.1).mpr (natCast_mem _ n₁)
  have hN2 : IsIntegralAdele₂ (n₂ : Ad k) := fun v => by
    have := (hbas k).nrm v ((n₂ : ℕ) : v.adicCompletion k)
    rw [map_natCast]
    exact (this.1).mpr (natCast_mem _ n₂)
  refine ⟨U₁ * M₁ * (U₂ * M₂), ‖a‖ * B₁ + ‖b‖ * B₂, fun y t o hy ho => ?_⟩
  have g1 := h1 (U₁ * M₁ * (U₂ * M₂)) (fun x hx => by
    have : (U₁ * M₁ * (U₂ * M₂)).val * x = (n₁ : Ad k) * ((n₂ : Ad k) * M₂.val) * (M₁.val * x) := by
      simp only [Units.val_mul, v₁, v₂]; ring
    rw [this]; exact integral_adele_mul (integral_adele_mul hN1 hi₂) hx) y t o hy ho
  have g2 := h2 (U₁ * M₁ * (U₂ * M₂)) (fun x hx => by
    have : (U₁ * M₁ * (U₂ * M₂)).val * x = (n₂ : Ad k) * ((n₁ : Ad k) * M₁.val) * (M₂.val * x) := by
      simp only [Units.val_mul, v₁, v₂]; ring
    rw [this]; exact integral_adele_mul (integral_adele_mul hN2 hi₁) hx) y t o hy ho
  calc ‖a * A (y * dg t * o) + b * B (y * dg t * o)‖ ≤ ‖a‖ * ‖A (y * dg t * o)‖ + ‖b‖ * ‖B (y * dg t * o)‖ := by
        refine le_trans (norm_add_le _ _) ?_
        rw [norm_mul, norm_mul]
    _ ≤ ‖a‖ * (B₁ * _) + ‖b‖ * (B₂ * _) := add_le_add (mul_le_mul_of_nonneg_left g1 (norm_nonneg _)) (mul_le_mul_of_nonneg_left g2 (norm_nonneg _))
    _ = _ := by ring

end GeneralLinearForms.Proofs₂.Monotonicity₂
