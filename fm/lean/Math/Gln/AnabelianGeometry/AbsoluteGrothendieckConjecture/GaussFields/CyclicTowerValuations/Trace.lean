import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.CyclicTowerValuations.Main

namespace AbsoluteGrothendieck.GaussFields.CyclicTowerValuations

open Finset IsUltrametricDist

universe u

theorem ringEquiv_pow_succ_apply_right {Ω : Type u} [NormedField Ω] (g : Ω ≃+* Ω) (k : ℕ) (x : Ω) :
    (g ^ (k + 1)) x = (g ^ k) (g x) := by
  rw [pow_succ, RingAut.mul_apply]

theorem sum_range_mul_eq_sum_sum₃ {Ω : Type u} [AddCommMonoid Ω] (f : ℕ → Ω) (M q : ℕ) :
    ∑ k ∈ range (M * q), f k = ∑ j ∈ range M, ∑ i ∈ range q, f (j + M * i) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp_rw [sum_range_succ (fun i => f (_ + M * i)) q]
    rw [sum_add_distrib]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [add_comm]

theorem cyclicTowerTraceEstimate_thm : cyclicTowerTraceEstimate.{u} := by
  intro Ω _ _ p hp hpΩ E γ hT hSt hIn
  obtain ⟨s, hs1, hslt, -, hj⟩ := cyclicTowerRamificationEstimate_thm Ω p hp hpΩ E γ hT hSt hIn
  have hT' := hT
  obtain ⟨hiso, hmono, hstab, hper, hfix⟩ := hT'
  have hp0 : (0 : ℝ) < (p : ℝ)⁻¹ := by have := hp.pos; positivity
  have hs0 : 0 ≤ s := hp0.le.trans hs1
  refine ⟨s, hs1, hslt, ?_⟩
  have hall : ∀ n, isNormBoundOn (E n : Set Ω) (fun x => ∑ k ∈ range (p ^ n), (γ ^ k) x) 1 := by
    intro n x _
    rw [one_mul]
    refine norm_sum_le_of_forall_le_of_nonneg (norm_nonneg x) fun k _ => ?_
    rw [norm_ringEquiv_pow_apply γ hiso]
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simpa using hall 2
  | succ m hm ih =>
    intro x hx
    set g := γ ^ (p ^ m) with hgdef
    have hgS : ∀ y ∈ E (m + 1), g y ∈ E (m + 1) := ringEquiv_pow_apply_mem_subfield _ γ (hstab _) _
    have hgp : ∀ y ∈ E (m + 1), (g ^ p) y = y := by
      intro y hy; rw [hgdef, ← pow_mul, ← pow_succ]; exact hper (m + 1) y hy
    set u := ∑ i ∈ range p, (g ^ i) x with hu
    have humem : u ∈ E (m + 1) := sum_mem (fun i _ => ringEquiv_pow_apply_mem_subfield _ g hgS i x hx)
    have hgu : g u = u := by
      rw [hu, map_sum]
      simp_rw [← ringEquiv_pow_succ_apply]
      have e1 := sum_range_succ' (fun i => (g ^ i) x) p
      have e2 := sum_range_succ (fun i => (g ^ i) x) p
      rw [e1, hgp x hx, ringEquiv_pow_zero_apply] at e2
      exact add_right_cancel e2
    have huE : u ∈ E m := hfix m u humem (by rw [← hgdef]; exact hgu)
    have hsplit : ∑ k ∈ range (p ^ (m + 1)), (γ ^ k) x = ∑ j ∈ range (p ^ m), (γ ^ j) u := by
      rw [pow_succ, sum_range_mul_eq_sum_sum₃ (fun k => (γ ^ k) x) (p ^ m) p]
      refine sum_congr rfl fun j _ => ?_
      rw [hu, map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [pow_add, RingAut.mul_apply, hgdef, ← pow_mul]
    have hgb := hj (m + 1) (by omega)
    rw [show m + 1 - 1 = m by omega] at hgb
    have hub := norm_sum_range_pow_apply_le p hp hpΩ (E (m + 1)) g hgS s hs0 hslt.le hgb x hx
    rw [max_eq_left hs1] at hub
    show ‖∑ k ∈ range (p ^ (m + 1)), (γ ^ k) x‖ ≤ _
    rw [hsplit]
    calc ‖∑ j ∈ range (p ^ m), (γ ^ j) u‖ ≤ s ^ (m - 2) * ‖u‖ := ih u huE
      _ ≤ s ^ (m - 2) * (s * ‖x‖) := by gcongr
      _ = s ^ (m + 1 - 2) * ‖x‖ := by
          rw [show m + 1 - 2 = m - 2 + 1 by omega, pow_succ]; ring

theorem stableInertCyclicTowerContradiction_holds : stableInertCyclicTowerContradiction.{u} := by
  intro Ω _ _ p hp hpΩ E γ hT hSt hIn a hall
  obtain ⟨s, hs1, hslt, htr⟩ := cyclicTowerTraceEstimate_thm Ω p hp hpΩ E γ hT hSt hIn
  have hT' := hT
  obtain ⟨hiso, hmono, hstab, hper, hfix⟩ := hT'
  have hp0r : (0 : ℝ) < (p : ℝ)⁻¹ := by have := hp.pos; positivity
  have hp0 : (p : Ω) ≠ 0 := by
    intro h; rw [h, norm_zero] at hpΩ; linarith
  have key : ∀ m, ((p : ℝ)⁻¹) ^ 2 ≤ s ^ m := by
    intro m
    obtain ⟨x, hx, w, hw1, hxw⟩ := hall (m + 2) (by omega)
    rw [show a + (m + 2) - 2 = a + m by omega] at hxw
    have hpa : (p : Ω) ^ (a + m) ≠ 0 := pow_ne_zero _ hp0
    have hwmem : w ∈ E (m + 2) := by
      have : w = (γ x - x - (p : Ω) ^ a) / (p : Ω) ^ (a + m) := by
        rw [hxw]; field_simp; ring
      rw [this]
      exact div_mem (sub_mem (sub_mem (hstab _ x hx) hx) (pow_mem (natCast_mem _ p) a))
        (pow_mem (natCast_mem _ p) _)
    have h0 : ∑ k ∈ range (p ^ (m + 2)), (γ ^ k) (γ x - x) = 0 := by
      simp_rw [map_sub, ← ringEquiv_pow_succ_apply_right]
      rw [sum_range_sub (fun k => (γ ^ k) x), hper _ x hx, ringEquiv_pow_zero_apply, sub_self]
    rw [hxw] at h0
    simp_rw [map_add, map_mul, map_pow, map_natCast] at h0
    rw [sum_add_distrib, sum_const, card_range, ← mul_sum, nsmul_eq_mul, Nat.cast_pow] at h0
    have h1 : (p : Ω) ^ (a + m) * ((p : Ω) ^ 2 + ∑ k ∈ range (p ^ (m + 2)), (γ ^ k) w) = 0 := by
      rw [← h0]; ring
    have h2 : ∑ k ∈ range (p ^ (m + 2)), (γ ^ k) w = -((p : Ω) ^ 2) := by
      have := (mul_eq_zero.mp h1).resolve_left hpa
      exact eq_neg_of_add_eq_zero_right this
    have h3 := htr (m + 2) (by omega) w hwmem
    simp only [h2, norm_neg, norm_pow, hpΩ, show m + 2 - 2 = m by omega] at h3
    have hsm : 0 ≤ s ^ m := pow_nonneg (hp0r.le.trans hs1) _
    calc ((p : ℝ)⁻¹) ^ 2 ≤ s ^ m * ‖w‖ := h3
      _ ≤ s ^ m * 1 := by gcongr
      _ = s ^ m := mul_one _
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (pow_pos hp0r 2) hslt
  linarith [key N]

end AbsoluteGrothendieck.GaussFields.CyclicTowerValuations
