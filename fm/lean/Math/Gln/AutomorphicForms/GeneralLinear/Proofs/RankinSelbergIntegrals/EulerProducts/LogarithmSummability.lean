import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.PartialLFunctions
import Gln.AutomorphicForms.GeneralLinear.Proofs.EulerProductPoles.LogarithmicDerivativeBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EulerProductLogarithm
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.Proofs₂.EulerProductExponential

variable {k : Type} [Field k] [NumberField k]

theorem primePowerNorm_cpow_neg (hq : ∀ v : Pl k, 2 ≤ q v) (p : PlaceExponentPair k) (s : ℂ) : ((Qp p : ℝ) : ℂ) ^ (-s) = (qs p.1 s) ^ (p.2 : ℕ) := by
  have h0 : 0 < q p.1 := by linarith [hq p.1]
  rw [Qp, qpow' h0, qs, cpow_neg_pow_eq_exp h0]

theorem ps_norm (a : Multiset ℂ) (j n : ℕ) (R : ℝ) (hc : a.card ≤ n) (hR : ∀ z ∈ a, ‖z‖ ≤ R) (hR0 : 0 ≤ R) :
    ‖(a.map (· ^ j)).sum‖ ≤ n * R ^ j := by
  have h0 : ∀ z ∈ a, ‖z ^ j‖ ≤ R ^ j := fun z hz => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hR z hz) j
  calc ‖(a.map (· ^ j)).sum‖ ≤ (a.map fun z => ‖z ^ j‖).sum := by
        simpa [Multiset.map_map] using norm_multiset_sum_le (a.map (· ^ j))
    _ ≤ (a.map fun _ => R ^ j).sum := Multiset.sum_map_le_sum_map _ _ h0
    _ = a.card * R ^ j := by simp [Multiset.map_const', Multiset.sum_replicate]
    _ ≤ n * R ^ j := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (pow_nonneg hR0 j)

theorem ls_eq_zero_of_mem (S : Finset (Pl k)) (γ : Sys k) (s : ℂ) (p : PlaceExponentPair k) (h : p.1 ∈ S) : ls S γ s p = 0 := by
  simp [ls, h]

theorem logTerm_of_notMem (hq : ∀ v : Pl k, 2 ≤ q v) (S : Finset (Pl k)) (γ : Sys k) (s : ℂ) (v : Pl k) (j : ℕ+) (h : v ∉ S) :
    ls S γ s (v, j) = ((γ v).map (· ^ (j : ℕ))).sum * (qs v s) ^ (j : ℕ) / ((j : ℕ) : ℂ) := by
  simp only [ls, if_neg h, ps, one_mul]
  rw [primePowerNorm_cpow_neg hq]; ring

theorem norm_logTerm_of_notMem (hq : ∀ v : Pl k, 2 ≤ q v) (S : Finset (Pl k)) (γ : Sys k) (s : ℂ) (v : Pl k) (j : ℕ+) (h : v ∉ S) :
    ‖ls S γ s (v, j)‖ = ‖((γ v).map (· ^ (j : ℕ))).sum‖ / (j : ℕ) * (q v ^ (-s.re)) ^ (j : ℕ) := by
  rw [logTerm_of_notMem hq S γ s v j h, norm_div, norm_mul, norm_pow, qs, norm_ofReal_cpow_neg (by linarith [hq v])]
  simp only [Complex.norm_natCast]; ring

theorem half_le (hq : ∀ v : Pl k, 2 ≤ q v) (v : Pl k) (t : ℝ) (ht : 1 ≤ t) : q v ^ (-t) ≤ 1 / 2 := by
  have h1 : (1 : ℝ) ≤ q v := by linarith [hq v]
  calc q v ^ (-t) ≤ q v ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    _ = (q v)⁻¹ := Real.rpow_neg_one _
    _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) (hq v)

theorem part1 (hq : ∀ v : Pl k, 2 ≤ q v) (hs : ∀ s : ℝ, 1 < s → Summable fun v : Pl k => q v ^ (-s))
    (S : Finset (Pl k)) (γ : Sys k) (n : ℕ) (c x : ℝ)
    (h : ∀ v ∉ S, (γ v).card ≤ n ∧ ∀ z ∈ γ v, ‖z‖ ≤ q v ^ c) (hx : c + 1 < x) :
    Summable fun p => ‖ls S γ x p‖ := by
  have hg : Summable fun p : PlaceExponentPair k => (2 * n * q p.1 ^ (-(x - c))) * ((1 : ℝ) / 2) ^ (p.2 : ℕ) := by
    have h1 : Summable fun v : Pl k => 2 * (n : ℝ) * q v ^ (-(x - c)) := (hs (x - c) (by linarith)).mul_left _
    refine h1.mul_of_nonneg half_summable ?_ ?_
    · intro v; simp only [Pi.zero_apply]; exact mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith [hq v]) _)
    · intro j; simp only [Pi.zero_apply]; positivity
  refine Summable.of_nonneg_of_le (fun p => norm_nonneg _) (fun p => ?_) hg
  obtain ⟨v, j⟩ := p
  have hq0 : 0 < q v := by linarith [hq v]
  by_cases hv : v ∈ S
  · rw [ls_eq_zero_of_mem S γ _ _ hv, norm_zero]; positivity
  · rw [norm_logTerm_of_notMem hq S γ _ v j hv]
    simp only [Complex.ofReal_re]
    obtain ⟨hc, hz⟩ := h v hv
    have e1 := ps_norm (γ v) j n (q v ^ c) hc hz (Real.rpow_nonneg hq0.le c)
    have hj : (1 : ℝ) ≤ (j : ℕ) := by exact_mod_cast j.pos
    have e2 : (q v ^ c) ^ (j : ℕ) * (q v ^ (-x)) ^ (j : ℕ) = (q v ^ (-(x - c))) ^ (j : ℕ) := by
      rw [← mul_pow, ← Real.rpow_add hq0]; ring_nf
    have e3 := geo (Real.rpow_nonneg hq0.le (-(x - c))) (half_le hq v (x - c) (by linarith)) j
    calc ‖((γ v).map (· ^ (j : ℕ))).sum‖ / (j : ℕ) * (q v ^ (-x)) ^ (j : ℕ)
        ≤ ‖((γ v).map (· ^ (j : ℕ))).sum‖ * (q v ^ (-x)) ^ (j : ℕ) := by
          gcongr; exact div_le_self (norm_nonneg _) hj
      _ ≤ n * (q v ^ c) ^ (j : ℕ) * (q v ^ (-x)) ^ (j : ℕ) := by gcongr
      _ = n * (q v ^ (-(x - c))) ^ (j : ℕ) := by rw [mul_assoc, e2]
      _ ≤ n * (2 * q v ^ (-(x - c)) * (1 / 2) ^ (j : ℕ)) := by gcongr
      _ = _ := by ring

end GeneralLinearForms.Proofs₂.EulerProductLogarithm
