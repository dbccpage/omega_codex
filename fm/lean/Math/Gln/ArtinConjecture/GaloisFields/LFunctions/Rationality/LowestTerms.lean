import Gln.ArtinConjecture.GaloisFields.LFunctions.Rationality.RootBound
set_option autoImplicit false
noncomputable section
open Polynomial Filter Topology
namespace ArtinGaloisProofs.a5_x3

variable {q : ℕ}

theorem zpow_key (x : ℂ) (hx : x ≠ 0) (e : ℤ) : x ^ e * x ^ (-e).toNat = x ^ e.toNat := by
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hx]
  congr 1; omega

set_option maxHeartbeats 800000 in
theorem final_shape (hq : 1 < q) (V F Dt : ℂ → ℂ) (pa pb A0 P0 : ℂ[X]) (hP0 : P0 ≠ 0) (C0 C' Cb : ℝ) (K : ℂ) (e : ℤ)
    (d0 : ℕ) (cf : ℕ → ℂ)
    (h1 : ∀ s : ℂ, s.re < C0 → V s * P0.eval ((q : ℂ) ^ (-s)) = A0.eval ((q : ℂ) ^ (-s)))
    (h2 : ∀ s : ℂ, C' < s.re → HasSum (fun n => cf n * ((q : ℂ) ^ (-s)) ^ n) (F s * ((q : ℂ) ^ (-s)) ^ d0))
    (h3 : ∀ s : ℂ, Cb < s.re → pa.eval ((q : ℂ) ^ (-s)) * F s * P0.eval ((q : ℂ) ^ (-s)) =
      Dt s * A0.eval ((q : ℂ) ^ (-s)) * pb.eval ((q : ℂ) ^ (-s)))
    (h4 : ∀ s, Dt s = K * ((q : ℂ) ^ (-s)) ^ e) :
    ∃ (A B : ℂ[X]) (d : ℕ), B ≠ 0 ∧ IsCoprime A (B * Polynomial.X ^ d) ∧
      (∃ C : ℝ, ∀ s : ℂ, s.re < C → V s * B.eval ((q : ℂ) ^ (-s)) * ((q : ℂ) ^ (-s)) ^ d = A.eval ((q : ℂ) ^ (-s))) ∧
      ∀ s : ℂ, C' < s.re → pa.eval ((q : ℂ) ^ (-s)) * F s * B.eval ((q : ℂ) ^ (-s)) * ((q : ℂ) ^ (-s)) ^ d =
        Dt s * A.eval ((q : ℂ) ^ (-s)) * pb.eval ((q : ℂ) ^ (-s)) := by
  classical
  set g := GCDMonoid.gcd A0 P0 with hgdef
  have hg : g ≠ 0 := fun h => hP0 ((gcd_eq_zero_iff A0 P0).1 h).2
  have hA0 : A0 = g * (A0 / g) := (EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left A0 P0)).symm
  have hP0' : P0 = g * (P0 / g) := (EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right A0 P0)).symm
  refine ⟨A0 / g, P0 / g, 0, ?_, ?_, ?_, ?_⟩
  · intro h; apply hP0; rw [hP0', h, mul_zero]
  · rw [pow_zero, mul_one]; exact isCoprime_div_gcd_div_gcd hP0
  · set Rg := (g.roots.map fun w => ‖w‖).sum with hRgdef
    refine ⟨min C0 (-Real.logb q (Rg + 1)), fun s hs => ?_⟩
    have hs1 : s.re < C0 := lt_of_lt_of_le hs (min_le_left _ _)
    have hs2 : s.re < -Real.logb q (Rg + 1) := lt_of_lt_of_le hs (min_le_right _ _)
    have hRg : 0 ≤ Rg := Multiset.sum_nonneg fun _ h => by
      obtain ⟨w, -, rfl⟩ := Multiset.mem_map.1 h; exact norm_nonneg _
    have hnorm : Rg + 1 < ‖(q : ℂ) ^ (-s)‖ := by
      have := (re_lt_iff hq s _).1 hs2
      rwa [neg_neg, Real.rpow_logb (by exact_mod_cast (by omega : 0 < q)) (by exact_mod_cast (by omega : q ≠ 1))
        (by linarith)] at this
    have hgX : g.eval ((q : ℂ) ^ (-s)) ≠ 0 := fun h0 => by
      have := root_le g hg _ h0; linarith
    have := h1 s hs1
    rw [hA0, hP0', eval_mul, eval_mul] at this
    rw [pow_zero, mul_one]
    apply mul_left_cancel₀ hgX
    linear_combination this
  · intro s hs
    set E1 := e.toNat
    set E2 := (-e).toNat
    have hR : (0 : ℝ) < (q : ℝ) ^ (-C') := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < q)) _
    have hRb : (0 : ℝ) < (q : ℝ) ^ (-(max C' Cb)) := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < q)) _
    have hps := ps_ident cf _ hR (pa * (P0 / g) * Polynomial.X ^ E2) (C K * Polynomial.X ^ (E1 + d0) * (A0 / g) * pb)
      (fun z hz0 hzR => by
        obtain ⟨t, rfl⟩ := surj' hq z (norm_pos_iff.1 hz0)
        exact (h2 t ((re_gt_iff hq t C').2 hzR)).summable)
      (by
        filter_upwards [poly_ev_ne g hg, self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hRb)] with z hgz hz0 hzb
        obtain ⟨t, rfl⟩ := surj' hq z hz0
        have hre : max C' Cb < t.re := (re_gt_iff hq t _).2 (by simpa using hzb)
        rw [(h2 t (lt_of_le_of_lt (le_max_left _ _) hre)).tsum_eq]
        have e3 := h3 t (lt_of_le_of_lt (le_max_right _ _) hre)
        rw [hA0, hP0', h4, eval_mul, eval_mul] at e3
        set x := (q : ℂ) ^ (-t)
        have hx : x ≠ 0 := q_cpow_ne hq t
        have e3' : pa.eval x * F t * (P0 / g).eval x = K * x ^ e * (A0 / g).eval x * pb.eval x :=
          mul_left_cancel₀ hgz (by linear_combination e3)
        have key := zpow_key x hx e
        simp only [eval_mul, eval_pow, eval_X, eval_C]
        rw [pow_add]
        linear_combination (x ^ d0 * x ^ E2) * e3' + (K * (A0 / g).eval x * pb.eval x * x ^ d0) * key)
      ((q : ℂ) ^ (-s)) ((re_gt_iff hq s C').1 hs)
    rw [(h2 s hs).tsum_eq] at hps
    set x := (q : ℂ) ^ (-s)
    have hx : x ≠ 0 := q_cpow_ne hq s
    have key := zpow_key x hx e
    simp only [eval_mul, eval_pow, eval_X, eval_C] at hps
    rw [pow_add] at hps
    rw [h4, pow_zero, mul_one]
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero d0 hx) (pow_ne_zero E2 hx))
    linear_combination hps - (K * (A0 / g).eval x * pb.eval x * x ^ d0) * key

end ArtinGaloisProofs.a5_x3
