import Gln.AnabelianGeometry.Foundations.Valuations.PsiAtPlaces.Lemmas
import Gln.AnabelianGeometry.Foundations.Valuations.PsiAtPlaces.CeilingFixedPoint

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open WithZero

theorem valuation_div_le_one_of_le₃ {K : Type} [Field K] (w : Valuation K ℤᵐ⁰) {u z : K} (hz : z ≠ 0)
    (h : w u ≤ w z) : w (u / z) ≤ 1 := by
  by_cases hu : u = 0
  · rw [hu, zero_div, map_zero]; exact zero_le
  have hwu := eq_exp_log_of_ne_zero ((Valuation.ne_zero_iff w).2 hu)
  have hwz := eq_exp_log_of_ne_zero ((Valuation.ne_zero_iff w).2 hz)
  rw [map_div₀, hwu, hwz, ← exp_sub, ← exp_zero, exp_le_exp]
  rw [hwu, hwz, exp_le_exp] at h
  linarith

theorem exists_unit_mul_theta_iterate_mem {K : Type} [Field K] (w : Valuation K ℤᵐ⁰) {t : K} (ht : w t = exp (-1))
    (Th : K → K) (R : ℕ) (hR : 2 ≤ R) (O : ℤ) (hO : ¬ ((R : ℤ) - 1 ∣ O))
    (hTh : ∀ N, Th '' UniformizerPowBall w N = UniformizerPowBall w (CeilSubDiv R O N))
    (hThm : ∀ a x : K, Th (a ^ R * x) = a * Th x)
    (OO : Set K) (h1 : (1 : K) ∈ OO) (hOOm : ∀ a ∈ OO, ∀ b ∈ OO, a * b ∈ OO)
    (hloc : ∀ x : K, w x ≤ 1 → ∃ a ∈ OO, ∃ s ∈ OO, w s = 1 ∧ x = a / s)
    (M1 : Set K) (h0 : (0 : K) ∈ M1) (hmul : ∀ a ∈ OO, ∀ z ∈ M1, a * z ∈ M1)
    (hTh1 : ∀ z ∈ M1, Th z ∈ M1) (b : K) (hb : ∃ r : K, r ≠ 0 ∧ r * b ∈ M1) :
    ∃ J0 : ℕ, ∀ J, J0 ≤ J → ∃ s ∈ OO, w s = 1 ∧ s * Th^[J] b ∈ M1 := by
  classical
  have hTh0 : Th 0 = 0 := by
    have := hThm 0 0
    rwa [mul_zero, zero_mul] at this
  have hiter0 : ∀ J, Th^[J] 0 = 0 := fun J => Function.iterate_fixed hTh0 J
  have hpowOO : ∀ s ∈ OO, ∀ n : ℕ, s ^ n ∈ OO := by
    intro s hs n; induction n with
    | zero => rw [pow_zero]; exact h1
    | succ n ih => rw [pow_succ]; exact hOOm _ ih _ hs
  have hs0 : ∀ s : K, w s = 1 → s ≠ 0 := fun s hs h => by rw [h, map_zero] at hs; exact zero_ne_one hs
  have habs : ∀ z ∈ M1, z ≠ 0 → ∀ u, w u ≤ w z → ∃ s ∈ OO, w s = 1 ∧ s * u ∈ M1 := by
    intro z hz hz0 u hu
    obtain ⟨a, ha, s, hs, hs1, he⟩ := hloc (u / z) (valuation_div_le_one_of_le₃ w hz0 hu)
    refine ⟨s, hs, hs1, ?_⟩
    have : s * u = a * z := by
      have hs' := hs0 s hs1
      field_simp at he
      linear_combination he
    rw [this]; exact hmul a ha z hz
  have hzero : ∀ J0 : ℕ, b = 0 → ∀ J, J0 ≤ J → ∃ s ∈ OO, w s = 1 ∧ s * Th^[J] b ∈ M1 := by
    intro J0 hb0 J _
    refine ⟨1, h1, map_one w, ?_⟩
    rw [hb0, hiter0, mul_zero]; exact h0
  by_cases hbd : ∃ M : ℤ, ∀ z ∈ M1, w z ≤ exp (-M)
  swap
  ·
    push Not at hbd
    refine ⟨0, fun J _ => ?_⟩
    set u := Th^[J] b
    by_cases hu : u = 0
    · exact ⟨1, h1, map_one w, by rw [hu, mul_zero]; exact h0⟩
    obtain ⟨z, hz, hlt⟩ := hbd (-(log (w u)))
    have hz0 : z ≠ 0 := fun h => by rw [h, map_zero] at hlt; exact not_lt.2 zero_le hlt
    refine habs z hz hz0 u ?_
    rw [neg_neg, ← eq_exp_log_of_ne_zero ((Valuation.ne_zero_iff w).2 hu)] at hlt
    exact hlt.le
  obtain ⟨M, hM⟩ := hbd
  by_cases hz : ∃ z ∈ M1, z ≠ 0
  swap
  · push Not at hz
    obtain ⟨r, hr, hrb⟩ := hb
    have : r * b = 0 := hz _ hrb
    exact ⟨0, hzero 0 ((mul_eq_zero.1 this).resolve_left hr)⟩
  obtain ⟨z1, hz1, huntiltNeOne⟩ := hz
  obtain ⟨M0, hM0, hM0g⟩ := Int.exists_greatest_of_bdd (P := fun M => ∀ z ∈ M1, w z ≤ exp (-M))
    ⟨-(log (w z1)), fun M' hM' => by
      have := hM' z1 hz1
      rw [eq_exp_log_of_ne_zero ((Valuation.ne_zero_iff w).2 huntiltNeOne), exp_le_exp] at this
      omega⟩ ⟨M, hM⟩
  have hn : ¬ (∀ z ∈ M1, w z ≤ exp (-(M0 + 1))) := fun h => by have := hM0g _ h; omega
  push Not at hn
  obtain ⟨z0, hz0, hlt⟩ := hn
  have hle := hM0 z0 hz0
  have hne : w z0 ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hlt)
  have hzZeroNe : z0 ≠ 0 := (Valuation.ne_zero_iff w).1 hne
  have heq : w z0 = exp (-M0) := by
    rw [eq_exp_log_of_ne_zero hne, exp_lt_exp] at hlt
    rw [eq_exp_log_of_ne_zero hne, exp_le_exp] at hle
    rw [eq_exp_log_of_ne_zero hne, exp_inj]; omega
  set F := CeilSubDiv R O with hFdef
  have hR0 : 0 < R := by omega
  have hFM : M0 ≤ F M0 := by
    have hmem : t ^ (F M0) ∈ Th '' UniformizerPowBall w M0 := by rw [hTh]; exact zpow_mem_uniformizerPowBall w ht _
    obtain ⟨u, hu, hue⟩ := hmem
    obtain ⟨a, ha, s, hs, hs1, he⟩ := hloc (u / z0) (valuation_div_le_one_of_le₃ w hzZeroNe (by rw [heq]; exact hu))
    have hs' := hs0 s hs1
    have hu' : u = (s⁻¹) ^ R * (a * (s ^ (R - 1) * z0)) := by
      have e1 : u = a * z0 / s := by field_simp at he ⊢; linear_combination he
      rw [e1, inv_pow]
      have : s ^ R = s ^ (R - 1) * s := by rw [← pow_succ]; congr 1; omega
      rw [this]; field_simp
    have hin : Th (a * (s ^ (R - 1) * z0)) ∈ M1 :=
      hTh1 _ (hmul a ha _ (hmul _ (hpowOO s hs _) z0 hz0))
    have hw := hM0 _ hin
    have : w (Th u) = w (Th (a * (s ^ (R - 1) * z0))) := by
      rw [hu', hThm, map_mul, map_inv₀, hs1, inv_one, one_mul]
    rw [← this, hue, valuation_uniformizer_zpow w ht, exp_le_exp] at hw
    omega
  obtain ⟨b0, hfix, -, horb⟩ := D3_holds R O hR hO
  have hfix' : F b0 = b0 := hfix
  have horb' : ∀ be : ℤ, ∃ N : ℕ, F^[N] be = b0 := horb
  have hFmono : Monotone F := ceilSubDiv_monotone R hR0 O
  have hup : ∀ J : ℕ, M0 ≤ F^[J] M0 := by
    intro J; induction J with
    | zero => exact le_rfl
    | succ J ih => rw [Function.iterate_succ_apply']; exact le_trans hFM (hFmono ih)
  have hb0 : M0 ≤ b0 := by obtain ⟨N0, hN0⟩ := horb' M0; rw [← hN0]; exact hup N0
  by_cases hbz : b = 0
  · exact ⟨0, hzero 0 hbz⟩
  set Nb := -(log (w b))
  have hbS : b ∈ UniformizerPowBall w Nb := by
    show w b ≤ _
    rw [neg_neg, ← eq_exp_log_of_ne_zero ((Valuation.ne_zero_iff w).2 hbz)]
  have hThS : ∀ N, ∀ x ∈ UniformizerPowBall w N, Th x ∈ UniformizerPowBall w (F N) := by
    intro N x hx; rw [hFdef, ← hTh]; exact ⟨x, hx, rfl⟩
  have hiterS : ∀ J : ℕ, Th^[J] b ∈ UniformizerPowBall w (F^[J] Nb) := by
    intro J; induction J with
    | zero => exact hbS
    | succ J ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact hThS _ _ ih
  obtain ⟨J0, hJ0⟩ := horb' Nb
  refine ⟨J0, fun J hJ => ?_⟩
  have hFJ : F^[J] Nb = b0 := by
    rw [show J = (J - J0) + J0 by omega, Function.iterate_add_apply, hJ0]
    exact Function.iterate_fixed hfix' _
  have hmemS := hiterS J
  rw [hFJ] at hmemS
  refine habs z0 hz0 hzZeroNe _ ?_
  rw [heq]
  exact le_trans hmemS (exp_le_exp.2 (by omega))

end Hzk
end G
end PadicSections
