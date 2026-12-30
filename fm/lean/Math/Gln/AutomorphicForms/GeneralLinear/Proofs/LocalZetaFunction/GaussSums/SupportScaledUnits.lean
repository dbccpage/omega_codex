import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GaussSums.SupportBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalGaussSumMatrix
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction

variable {K : Type} [NormedField K] {n : ℕ}

theorem d1 (ϖ : K) (h0 : ϖ ≠ 0) (h1 : ‖ϖ‖ < 1) (hdisc : ∀ x : K, x ≠ 0 → ∃ j : ℤ, ‖x‖ = ‖ϖ‖ ^ j) (s : K) (hs : ‖s‖ < 1) : ‖s‖ ≤ ‖ϖ‖ := by
  have hp : 0 < ‖ϖ‖ := norm_pos_iff.2 h0
  by_cases h : s = 0
  · rw [h, norm_zero]; exact hp.le
  · obtain ⟨l, hl⟩ := hdisc s h
    rw [hl] at hs ⊢
    have : (0 : ℤ) < l := by
      rw [← zpow_zero ‖ϖ‖] at hs
      exact (zpow_lt_zpow_iff_right_of_lt_one₀ hp h1).1 hs
    calc ‖ϖ‖ ^ l ≤ ‖ϖ‖ ^ (1 : ℤ) := zpow_le_zpow_right_of_le_one₀ hp h1.le (by omega)
      _ = ‖ϖ‖ := zpow_one _

theorem cond (hU : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) (ϖ : K) (h0 : ϖ ≠ 0) (h1 : ‖ϖ‖ < 1) (hdisc : ∀ x : K, x ≠ 0 → ∃ j : ℤ, ‖x‖ = ‖ϖ‖ ^ j) (Ξ : K →* ℂ)
    (hram : ∃ x : K, ‖x‖ = 1 ∧ Ξ x ≠ 1) (t : K) (ht0 : t ≠ 0) (ht : ∀ x : K, x ≠ 0 → ‖x - 1‖ ≤ ‖t‖ → Ξ x = 1) :
    ∃ c : ℕ, (∀ a : K, ‖a‖ = 1 → ‖a - 1‖ ≤ ‖ϖ‖ ^ (c + 1) → Ξ a = 1) ∧ ∃ u : K, ‖u‖ = 1 ∧ ‖u - 1‖ ≤ ‖ϖ‖ ^ c ∧ Ξ u ≠ 1 := by
  have hp : 0 < ‖ϖ‖ := norm_pos_iff.2 h0
  have hex : ∃ c : ℕ, ∀ a : K, ‖a‖ = 1 → ‖a - 1‖ ≤ ‖ϖ‖ ^ c → Ξ a = 1 := by
    obtain ⟨j, hj⟩ := hdisc t ht0
    refine ⟨j.toNat, fun a ha ha1 => ht a (fun h => by rw [h, norm_zero] at ha; exact zero_ne_one ha) (ha1.trans ?_)⟩
    rw [hj, ← zpow_natCast]
    exact zpow_le_zpow_right_of_le_one₀ hp h1.le (Int.self_le_toNat j)
  have hne : Nat.find hex ≠ 0 := by
    intro h
    have h2 := Nat.find_spec hex
    rw [h] at h2
    obtain ⟨x, hx, hx1⟩ := hram
    refine hx1 (h2 x hx ?_)
    have := hU x (-1)
    rwa [norm_neg, norm_one, hx, max_self, ← sub_eq_add_neg, ← pow_zero ‖ϖ‖] at this
  obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero hne
  refine ⟨c, ?_, ?_⟩
  · have := Nat.find_spec hex
    rwa [hc] at this
  · have := Nat.find_min hex (m := c) (by omega)
    push Not at this
    obtain ⟨u, a1, a2, a3⟩ := this
    exact ⟨u, a1, a2, a3⟩

variable [MeasurableSpace K] (μ : Measure K)

theorem fin (hU : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) (ϖ : K) (h0 : ϖ ≠ 0) (h1 : ‖ϖ‖ < 1) (hdisc : ∀ x : K, x ≠ 0 → ∃ j : ℤ, ‖x‖ = ‖ϖ‖ ^ j) (Ξ : K →* ℂ)
    (ψ : K → ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hadd : ∀ x y, ψ (x + y) = ψ x * ψ y) (hone : ∀ x, ‖x‖ ≤ ρ → ψ x = 1) (hnon : ∀ x, ρ < ‖x‖ → ∃ y, ‖y‖ ≤ 1 ∧ ψ (x * y) ≠ 1)
    (hIT : ∀ (m : Mx n K) (H : Mx n K → ℂ), ∫ x, H (x + m) ∂muM μ n n = ∫ x, H x ∂muM μ n n)
    (hIL : ∀ g : Matrix (Fin n) (Fin n) K, ‖g.det‖ = 1 → ∀ H : Mx n K → ℂ, ∫ x, H (of.symm (g * of x)) ∂muM μ n n = ∫ x, H x ∂muM μ n n)
    (c : ℕ) (hA : ∀ a : K, ‖a‖ = 1 → ‖a - 1‖ ≤ ‖ϖ‖ ^ (c + 1) → Ξ a = 1) (u : K) (hu : ‖u‖ = 1) (hu1 : ‖u - 1‖ ≤ ‖ϖ‖ ^ c) (hΞ : Ξ u ≠ 1) :
    ∃ ζ : K, ζ ≠ 0 ∧ ∀ y : Mx n K, F μ Ξ ψ y ≠ 0 → IsIntegralUnimodular (of fun a b => ζ * y a b) := by
  have hp : 0 < ‖ϖ‖ := norm_pos_iff.2 h0
  obtain ⟨i, hi1, hi2⟩ := exists_mem_Ico_zpow hρ ((one_lt_inv₀ hp).2 h1)
  rw [_root_.inv_zpow] at hi1
  rw [zpow_add_one₀ (inv_ne_zero hp.ne'), _root_.inv_zpow] at hi2
  have hP : 0 < ‖ϖ‖ ^ i := zpow_pos hp i
  have hr : ‖ϖ‖ ^ (c + 1) < 1 := pow_lt_one₀ hp.le h1 (by omega)
  have hζn : ∀ s : K, ‖ϖ ^ i * ϖ ^ (c + 1) * s‖ = ‖ϖ‖ ^ i * (‖ϖ‖ ^ (c + 1) * ‖s‖) := fun s => by
    rw [norm_mul, norm_mul, norm_zpow, norm_pow, mul_assoc]
  refine ⟨ϖ ^ i * ϖ ^ (c + 1), mul_ne_zero (zpow_ne_zero _ h0) (pow_ne_zero _ h0), fun y hF => ?_⟩
  have hint : ∀ a b, ‖ϖ ^ i * ϖ ^ (c + 1) * y a b‖ ≤ 1 := fun a b => by
    have hb := F_bd μ hU Ξ (pow_nonneg hp.le _) hr hA ψ hadd hIT ρ hnon (ϖ ^ (c + 1)) (by rw [norm_pow]) y hF a b
    have hlt : ‖ϖ ^ i * ϖ * (ϖ ^ (c + 1) * y a b)‖ < 1 := by
      rw [norm_mul, norm_mul, norm_zpow]
      calc ‖ϖ‖ ^ i * ‖ϖ‖ * ‖ϖ ^ (c + 1) * y a b‖ < ‖ϖ‖ ^ i * ‖ϖ‖ * ((‖ϖ‖ ^ i)⁻¹ * ‖ϖ‖⁻¹) := mul_lt_mul_of_pos_left (hb.trans_lt hi2) (mul_pos hP hp)
        _ = 1 := by field_simp
    have hle := d1 ϖ h0 h1 hdisc _ hlt
    rw [norm_mul, norm_mul, norm_zpow] at hle
    rw [mul_assoc, norm_mul, norm_zpow]
    have : ‖ϖ‖ * (‖ϖ‖ ^ i * ‖ϖ ^ (c + 1) * y a b‖) ≤ ‖ϖ‖ * 1 := by linarith
    exact le_of_mul_le_mul_left this hp
  refine ⟨hint, ?_⟩
  by_contra hd
  obtain ⟨f, j, hfj, hf, hk⟩ := ker hU (of fun a b => ϖ ^ i * ϖ ^ (c + 1) * y a b)ᵀ (fun a b => hint b a) (by rw [det_transpose]; exact hd)
  refine hF (F_zero μ hU Ξ ψ hadd ρ hρ.le hone hIL u hu hΞ f j hfj hf y fun b => ?_)
  have e : ((of fun a b => ϖ ^ i * ϖ ^ (c + 1) * y a b)ᵀ *ᵥ f) b = ϖ ^ i * ϖ ^ (c + 1) * ∑ a, f a * y a b := by
    simp only [Matrix.mulVec, dotProduct, transpose_apply, of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hk' := d1 ϖ h0 h1 hdisc _ (hk b)
  rw [e, hζn] at hk'
  refine le_trans ?_ hi1
  have key : ∀ P p C S U : ℝ, 0 < P → 0 < p → 0 ≤ S → U ≤ C → P * (C * p * S) ≤ p → U * S ≤ P⁻¹ := by
    intro P p C S U hP hp hS hU h
    have h1 : p * (P * (C * S)) ≤ p * 1 := by
      have : p * (P * (C * S)) = P * (C * p * S) := by ring
      rw [this, mul_one]; exact h
    have h2 := le_of_mul_le_mul_left h1 hp
    rw [← one_div, le_div_iff₀ hP]
    calc U * S * P ≤ C * S * P := by gcongr
      _ = P * (C * S) := by ring
      _ ≤ 1 := h2
  rw [norm_mul]
  rw [pow_succ] at hk'
  exact key _ _ _ _ _ hP hp (norm_nonneg _) hu1 hk'

end GeneralLinearForms.Proofs₂.LocalGaussSumMatrix
