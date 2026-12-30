import Gln.AutomorphicForms.GeneralLinear.Proofs.EulerProductPoles.LogarithmTermBounds

open Complex Filter Topology RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.EulerProductExponential
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis

variable {k : Type} [Field k] [NumberField k]

theorem half_summable : Summable fun j : ℕ+ => ((1 : ℝ) / 2) ^ (j : ℕ) :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective PNat.coe_injective

theorem U_summable (hq : ∀ v : Pl k, 2 ≤ q v) (hsum : ∀ s : ℝ, 1 < s → Summable fun v : Pl k => q v ^ (-s))
    (n : ℕ) {σ : ℝ} (hσ : 2 < σ) : Summable (U (k := k) n σ) := by
  have h1 : Summable fun v : Pl k => 2 * (n : ℝ) * q v ^ (1 - σ) :=
    ((hsum (σ - 1) (by linarith)).mul_left (2 * (n : ℝ))).congr (fun v => by simp only [neg_sub])
  exact h1.mul_of_nonneg half_summable
    (fun v => mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith [hq v]) _)) (fun j => by positivity)

theorem B_summable (hq : ∀ v : Pl k, 2 ≤ q v) (hsum : ∀ s : ℝ, 1 < s → Summable fun v : Pl k => q v ^ (-s))
    (n : ℕ) : Summable (B (k := k) n) := by
  have h1 : Summable fun v : Pl k => 8 * (n : ℝ) * q v ^ (-(5 / 4) : ℝ) :=
    (hsum (5 / 4) (by norm_num)).mul_left (8 * (n : ℝ))
  exact h1.mul_of_nonneg half_summable
    (fun v => mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith [hq v]) _)) (fun j => by positivity)

theorem U_le_B (hq : ∀ v : Pl k, 2 ≤ q v) (n : ℕ) (p : PlaceExponentPair k) : U n (5 / 2) p ≤ B n p := by
  have h1 : q p.1 ^ (1 - 5 / 2 : ℝ) ≤ q p.1 ^ (-(5 / 4) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [hq p.1]) (by norm_num)
  have h0 := Real.rpow_nonneg (by linarith [hq p.1] : (0 : ℝ) ≤ q p.1) (1 - 5 / 2 : ℝ)
  have hh : (0 : ℝ) ≤ (1 / 2) ^ (p.2 : ℕ) := by positivity
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold U B
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hh) hn
  nlinarith [mul_nonneg (mul_nonneg hn h0) hh]

theorem norm_lw_mul_cpow_neg_le (hq : ∀ v : Pl k, 2 ≤ q v) {S : Finset (Pl k)} {n : ℕ} {γ : Sys k} (hγ : Small S n γ)
    (p : PlaceExponentPair k) {s : ℂ} (hs : 5 / 2 ≤ s.re) : ‖lw S (ps 1 γ) p * (Qp p : ℂ) ^ (-s)‖ ≤ B n p := by
  have hB := B_nonneg hq n p
  obtain ⟨v, j⟩ := p
  have hq0 : 0 < q v := by linarith [hq v]
  unfold lw; split_ifs with hv
  · simpa using hB
  · rw [E_eq' hq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by linarith [hq v]))]
    have hc := core hq hγ hv j (σ := 5 / 2) (by norm_num) hs
    have hlog : Real.log (q v) ≤ 4 * q v ^ (1 / 4 : ℝ) := by
      have := Real.log_le_rpow_div hq0.le (by norm_num : (0 : ℝ) < 1 / 4); linarith
    have hpow : q v ^ (1 / 4 : ℝ) * q v ^ (1 - 5 / 2 : ℝ) = q v ^ (-(5 / 4) : ℝ) := by
      rw [← Real.rpow_add hq0]; norm_num
    have h4 : 0 ≤ 4 * q v ^ (1 / 4 : ℝ) := mul_nonneg (by norm_num) (Real.rpow_nonneg hq0.le _)
    calc ‖ps 1 γ (v, j)‖ * Real.log (q v) * ‖E v j s‖
        = Real.log (q v) * (‖ps 1 γ (v, j)‖ * ‖E v j s‖) := by ring
      _ ≤ (4 * q v ^ (1 / 4 : ℝ)) * (2 * n * q v ^ (1 - 5 / 2 : ℝ) * (1 / 2) ^ (j : ℕ)) :=
          mul_le_mul hlog hc (by positivity) h4
      _ = B n (v, j) := by unfold B; rw [← hpow]; ring

theorem T_deriv (hq : ∀ v : Pl k, 2 ≤ q v) (S : Finset (Pl k)) (γ : Sys k) (p : PlaceExponentPair k) (s : ℂ) :
    HasDerivAt (fun s => T S γ p s) (-(lw S (ps 1 γ) p * (Qp p : ℂ) ^ (-s))) s := by
  obtain ⟨v, j⟩ := p
  rw [E_eq' hq]
  by_cases hv : v ∈ S
  · have : (fun s => T S γ (v, j) s) = fun _ => 0 := by funext s; simp [T, hv]
    rw [this]; simpa [lw, hv] using hasDerivAt_const s (0 : ℂ)
  · have hf : (fun s => T S γ (v, j) s) = fun s => (ps 1 γ (v, j) / ((j : ℕ) : ℂ)) *
        Complex.exp (-(((j : ℕ) : ℂ) * (Real.log (q v) : ℂ)) * s) := by
      funext s; simp only [T, hv, if_false, E]; ring
    rw [hf]
    have hj : ((j : ℕ) : ℂ) ≠ 0 := by exact_mod_cast j.pos.ne'
    refine (hasDerivAt_term _ _ s).congr_deriv ?_
    simp only [lw, hv, if_false, E]
    field_simp

end GeneralLinearForms.Proofs₂.EulerProductExponential
