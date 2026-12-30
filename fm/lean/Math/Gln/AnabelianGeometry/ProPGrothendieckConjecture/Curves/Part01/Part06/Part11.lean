import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part01

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative
open ProPGrothendieck.CurveTowers.C (c2_tr)
open AbsoluteGrothendieck.L0 (Qb)
theorem d2_of : ProPGrothendieck.CurveTowers.A.P.LayersAreSmooth → ProPGrothendieck.CurveTowers.A.P.OrdinaryKummerFormExists → ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscs → ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscPointsLemma → ProPGrothendieck.CurveTowers.A.P.SheetsOfOneRadius → ProPGrothendieck.CurveTowers.A.P.RemovalOfPoles → ProPGrothendieck.CurveTowers.A.P.OrdinaryKummerRootsExist → ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscEquivariance → ProPGrothendieck.CurveTowers.A.P.C2 → ProPGrothendieck.CurveTowers.A.P.D2 := by
  intro _ _ _ _ _ _ ky _ _ p hp Y T v D x fu hv hc xL dx ζ _ gd iv hz τ T₀ m oy lg ld t0 t1 u b U m' e φ n b0 hu ⟨iu, m1, m2, m3, m4⟩ hφ
  have H : c2H T v D x ζ τ T₀ m u U := ⟨hv, hc, hz, iv, gd.1, dx, lg, ld, t1, hu, U.isOpen, iu t0, (oy.2.2.1 U iu).1⟩
  have nc : hasCompatibleNorms T₀ e := fun k => (m4 k).2
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero b0
  have ky' : ∀ k M (l : ↥(OrdinaryCyclicTowerLevel τ k ⊓ U.toSubgroup) →* Multiplicative ℤ_[p]), Continuous l → ∃ y, Km T ζ l M y := fun k M => (ky p Y T v D x fu hv hc xL dx ζ ⟨_, isOpen_levelSubgroup_inf H k⟩ gd iv hz M).1
  have l1 : ∀ k, IsLeadApproximation T v D ζ (e (k + 1)) (φ (k + 1) * c2m T D m u (k + 1)) 1 := fun k => by rw [levelForm_succ_eq_logDeriv, ← mul_div_assoc]; exact (hφ _ k.succ_ne_zero).2
  have l2 := fun k : ℕ => (hφ _ k.succ_ne_zero).1
  have m0 : m ≠ 0 := c2_m0 H 0
  obtain ⟨v1, ε, ε1, h0⟩ := iterate_pow_sub_iterate_le H ky' nc 0 (Φ := m' / m) (div_mem (fixedField_antitone_of_le inf_le_right (prime_mul_logDeriv_mem_fixedField H m1 m2)) (c2_top 0 (logForm_mem_fixedField_top H lg))) (l2 0) (by rw [show c2m T D m u 0 = m from rfl, div_mul_cancel₀ m' m0]; exact m3) (l1 0)
  have hs := fun k => iterate_pow_sub_iterate_le H ky' nc (k + 1) (l2 k) (l2 _) (l1 k) (l1 _)
  let A : ℕ → T.KK := fun k => (fun a => D a / c2m T D m u (k + 1))^[n] (φ (k + 1))
  have vA : ∀ k, v (A k) ≤ 1 := fun k => (iterate_derivation_div_mem_and_le H _ n (l2 k)).2.trans (by cases k; exacts [v1, (hs _).1])
  obtain ⟨z1, z2⟩ := norm_root_sub_one_lt_one_and_le H
  have k1 : ∀ j t, v (A (j + t) ^ p ^ t - A j) ≤ ‖ζ 1 - 1‖ := fun j t => by
    induction t with
    | zero => simp
    | succ t ih =>
      obtain ⟨-, ε, ε1, h⟩ := hs (j + t)
      rw [pow_succ', pow_mul]
      refine c2_tr hv ((st_pow hv (st_p1 (vA _) p) (vA _) _).trans (h _ z1.le le_rfl ?_ ((c2_v3 H _ ε1.le).trans z2) n)) ih
      obtain ⟨-, -, -, -, e⟩ := c2_rel H (j + t + 1) 1
      rw [div_sub_one (c2_m0 H _)]
      refine (c2_v3 H _ ?_).trans z2
      rw [pow_one] at e
      rwa [levelForm_succ_eq_logDeriv, levelForm_succ_eq_logDeriv]
  refine ⟨?_, fun j l j0 => ?_⟩
  · have d1 : ∀ a, v a < 1 → v (a / c2m T D m u 0) < 1 := fun a h => by rwa [map_div₀, show v (c2m T D m u 0) = 1 from lg.1, div_one]
    have d2 : v (p * c2m T D m u (0 + 1) / c2m T D m u 0 - 1) < 1 := by
      rw [div_sub_one (c2_m0 H _)]; exact d1 _ (by have := prime_pow_mul_levelForm_sub_lt_one H 1; rwa [pow_one] at this)
    have r1 := max_lt z1 (max_lt d2 (d1 _ ε1))
    have := k1 0 b
    rw [zero_add] at this
    rw [theta_eq_derivation_div (m := m), pow_succ, pow_mul]
    exact st_tr hv (((st_pow hv (st_p1 (vA b) _) (vA 0) p).trans this).trans_lt z1)
      ((h0 _ r1.le (le_max_left _ _) (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _)) n).trans_lt r1)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero j0
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_succ_iff.1 l)
    rw [theta_eq_derivation_div (m := m), theta_eq_derivation_div (m := m), show (j + t).succ - j.succ = t by omega]
    exact k1 j t
end ProPGrothendieck.CurveTowers.A.P
