import Mathlib

namespace PadicSections
namespace G

open Polynomial

theorem sum_coeff_mul_powerSum_shift (p : ℂ[X]) (s : Multiset ℂ) (j : ℕ) :
    ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (s.map (· ^ (j + i))).sum
      = (s.map (fun u => u ^ j * p.eval u)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, mul_add, Finset.sum_add_distrib]
    rw [ih]
    congr 1
    rw [eval_eq_sum_range, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem norm_le_one_of_powerSum_bounded (ws : Multiset ℂ) (C : ℝ)
    (h : ∀ j : ℕ, 1 ≤ j → ‖(ws.map (· ^ j)).sum‖ ≤ C) : ∀ w ∈ ws, ‖w‖ ≤ 1 := by
  intro v hv
  by_contra hlt
  rw [not_le] at hlt
  classical
  set D := ws.toFinset with hD
  set p : ℂ[X] := ∏ u ∈ D.erase v, (X - Polynomial.C u) with hp
  set N := p.natDegree + 1 with hN
  have hpv : p.eval v ≠ 0 := by
    rw [hp, Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro u hu
    simp only [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hu).symm
  have key : ∀ j : ℕ, ∑ i ∈ Finset.range N, p.coeff i * (ws.map (· ^ (j + i))).sum
      = (ws.count v : ℂ) * (v ^ j * p.eval v) := by
    intro j
    have h1 : ∑ i ∈ Finset.range N, p.coeff i * (ws.map (· ^ (j + i))).sum
        = (ws.map (fun u => u ^ j * p.eval u)).sum := sum_coeff_mul_powerSum_shift p ws j
    rw [h1, Finset.sum_multiset_map_count, ← hD]
    rw [Finset.sum_eq_single v]
    · rw [nsmul_eq_mul]
    · intro u hu huv
      have : p.eval u = 0 := by
        rw [hp, Polynomial.eval_prod]
        apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨huv, hu⟩)
        simp
      simp [this]
    · intro hvD
      exact absurd (Multiset.mem_toFinset.mpr hv) hvD
  set K := ∑ i ∈ Finset.range N, ‖p.coeff i‖ * C with hK
  have bound : ∀ j : ℕ, 1 ≤ j → ‖v‖ ^ j * ‖p.eval v‖ ≤ K := by
    intro j hj
    have hc : (1 : ℝ) ≤ (ws.count v : ℝ) := by
      exact_mod_cast Multiset.count_pos.mpr hv
    have e := congrArg norm (key j)
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast] at e
    calc ‖v‖ ^ j * ‖p.eval v‖ ≤ (ws.count v : ℝ) * (‖v‖ ^ j * ‖p.eval v‖) := by
          have : 0 ≤ ‖v‖ ^ j * ‖p.eval v‖ := by positivity
          nlinarith
      _ = ‖∑ i ∈ Finset.range N, p.coeff i * (ws.map (· ^ (j + i))).sum‖ := e.symm
      _ ≤ ∑ i ∈ Finset.range N, ‖p.coeff i * (ws.map (· ^ (j + i))).sum‖ := norm_sum_le _ _
      _ ≤ K := by
          rw [hK]
          apply Finset.sum_le_sum
          intro i _
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (h (j + i) (by omega)) (norm_nonneg _)
  have hpos : 0 < ‖p.eval v‖ := norm_pos_iff.mpr hpv
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (K / ‖p.eval v‖) hlt
  have hb := bound (n + 1) (by omega)
  have h2 : ‖v‖ ^ n ≤ ‖v‖ ^ (n + 1) := pow_le_pow_right₀ hlt.le (by omega)
  have h3 : K / ‖p.eval v‖ * ‖p.eval v‖ = K := div_mul_cancel₀ K hpos.ne'
  nlinarith

end G
end PadicSections
