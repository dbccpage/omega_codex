import Gln.AbelianVarieties.UniformBounds.RelativeStatements
import Gln.ZilberPink.SiegelEffective.UniformBounds.Main

set_option autoImplicit false

namespace AndrePinkZannierTheory.P
open SiegelEffective

theorem nat_lt_two_pow_self₂ : ∀ n : ℕ, n < 2 ^ n
  | 0 => by norm_num
  | n + 1 => by have := nat_lt_two_pow_self₂ n; rw [pow_succ]; omega

theorem bounded_of_le_add_self {m x k a : ℕ} (ha : a ≤ x + x) : SiegelEffective.U.A m x k a := by
  unfold SiegelEffective.U.A
  have h1 : ack 2 x ≤ ack (m + 6) (x + k) := ack_le_ack (by omega) (by omega)
  rw [ack_two] at h1
  omega

theorem bounded_succ_add {m x k a b : ℕ} (ha : SiegelEffective.U.A m x k a) (hb : SiegelEffective.U.A m x k b) :
    SiegelEffective.U.A m x (k + 1) (a + b) := by
  have h : a + b ≤ ack 2 (ack (m + 6) (x + k)) := by
    rw [ack_two]; unfold SiegelEffective.U.A at ha hb; omega
  exact h.trans (SiegelEffective.U.A.ack (r := 2) (show SiegelEffective.U.A m x k (ack (m + 6) (x + k)) from le_rfl) (by omega))

theorem bounded_succ_mul {m x k a b : ℕ} (ha : SiegelEffective.U.A m x k a) (hb : SiegelEffective.U.A m x k b) :
    SiegelEffective.U.A m x (k + 1) (a * b) := by
  have h : a * b ≤ ack 3 (ack (m + 6) (x + k)) := by
    have h3 : (ack 0 (ack (m + 6) (x + k)) + 1) ^ 2 ≤ ack 3 (ack (m + 6) (x + k)) :=
      ack_add_one_sq_lt_ack_add_three 0 _
    rw [ack_zero] at h3
    refine le_trans ?_ h3
    unfold SiegelEffective.U.A at ha hb
    calc a * b ≤ ack (m + 6) (x + k) * ack (m + 6) (x + k) := Nat.mul_le_mul ha hb
      _ ≤ (ack (m + 6) (x + k) + 1 + 1) ^ 2 := by nlinarith
  exact h.trans (SiegelEffective.U.A.ack (r := 3) (show SiegelEffective.U.A m x k (ack (m + 6) (x + k)) from le_rfl) (by omega))

theorem bounded_add_three_pow {m x k a b : ℕ} (bx : Big x) (ha : SiegelEffective.U.A m x k a) (hb : SiegelEffective.U.A m x k b) :
    SiegelEffective.U.A m x (k + 3) (a ^ b) := by
  have h1 : a ^ b ≤ powerTower 1 (a * b) := by
    rw [show powerTower 1 (a * b) = 2 ^ (a * b) from rfl, pow_mul]
    exact Nat.pow_le_pow_left (nat_lt_two_pow_self₂ a).le b
  have h2 : SiegelEffective.U.A m x (k + 1 + 2) (powerTower 1 (a * b)) :=
    SiegelEffective.U.A.tw bx (SiegelEffective.U.A.atom (by unfold Big at bx; omega)) (bounded_succ_mul ha hb)
  exact h1.trans h2

theorem num7_one {M δ x : ℕ} (hx : δ + M = x + 6) (bx : Big x) :
    2 * M ^ 2 * om δ M ≤ ack 9 (δ + M) := by
  have a0 : SiegelEffective.U.A 2 x 6 (ack 8 M) := ack_mono_right 8 (by omega)
  have a1 := SiegelEffective.U.A.E1 bx a0
  have hdm : SiegelEffective.U.A 2 x 8 (δ + M) := bounded_of_le_add_self (by unfold Big at bx; omega)
  have a2 := bounded_succ_add a1 hdm
  have key : ∀ I, I ≤ ack 8 (x + 9) → M ≤ I → 2 * M ^ 2 * ack 8 I ≤ ack 9 (δ + M) := by
    intro I hI hMI
    have hz : M ≤ ack 8 I := hMI.trans (lt_ack_right 8 I).le
    have s1 : 2 * M ^ 2 * ack 8 I ≤ ack 7 (ack 8 I) := by
      have q1 : (ack 0 (ack 8 I) + 1) ^ 2 ≤ ack 3 (ack 8 I) := ack_add_one_sq_lt_ack_add_three 0 _
      have q2 : (ack 3 (ack 8 I) + 1) ^ 2 ≤ ack 6 (ack 8 I) := ack_add_one_sq_lt_ack_add_three 3 _
      have q3 : ack 6 (ack 8 I) ≤ ack 7 (ack 8 I) := ack_le_ack (by norm_num) le_rfl
      rw [ack_zero] at q1
      have i1 : M ^ 2 ≤ (ack 8 I + 1 + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have i2 : 2 * ack 8 I ≤ (ack 8 I + 1 + 1) ^ 2 := by rw [sq]; nlinarith
      have i3 : (ack 8 I + 1 + 1) ^ 2 ≤ ack 3 (ack 8 I) + 1 := le_trans q1 (Nat.le_succ _)
      calc 2 * M ^ 2 * ack 8 I = M ^ 2 * (2 * ack 8 I) := by ring
        _ ≤ (ack 8 I + 1 + 1) ^ 2 * (ack 8 I + 1 + 1) ^ 2 := Nat.mul_le_mul i1 i2
        _ = ((ack 8 I + 1 + 1) ^ 2) ^ 2 := by ring
        _ ≤ (ack 3 (ack 8 I) + 1) ^ 2 := Nat.pow_le_pow_left i3 2
        _ ≤ ack 6 (ack 8 I) := q2
        _ ≤ ack 7 (ack 8 I) := q3
    have t1 : x + 9 < ack 9 (x + 4) := by
      have := ack_le_ack (show 2 ≤ 9 by norm_num) (le_refl (x + 4))
      rw [ack_two] at this; omega
    have e1 := ack_succ_succ 8 (x + 4)
    have t2 : ack 8 (x + 9) < ack 9 (x + 5) :=
      calc ack 8 (x + 9) < ack 8 (ack 9 (x + 4)) := ack_strictMono_right 8 t1
        _ = ack 9 (x + 5) := e1.symm
    have e2 := ack_succ_succ 7 I
    have e3 := ack_succ_succ 8 (x + 5)
    calc 2 * M ^ 2 * ack 8 I ≤ ack 7 (ack 8 I) := s1
      _ = ack 8 (I + 1) := e2.symm
      _ ≤ ack 8 (ack 9 (x + 5)) := ack_mono_right 8 (by omega)
      _ = ack 9 (x + 6) := e3.symm
      _ = ack 9 (δ + M) := by rw [hx]
  unfold AndrePinkZannierTheory.om
  exact key _ ((Nat.add_assoc _ _ _).le.trans a2) (by omega)

theorem ackermannInequalities_holds₂ : AndrePinkZannierTheory.AckermannInequalities := by
  intro g M δ hM hd
  obtain ⟨bM, -⟩ := SiegelEffective.U.lev_big hM hd
  have h5 : ack 5 (g + 99) ≤ M := (Nat.self_le_factorial _).trans (Nat.le_of_dvd hM hd)
  have hA : 2 * (g + 99) + 3 ≤ M := by
    have := (ack_le_ack (show 2 ≤ 5 by norm_num) (le_refl (g + 99))).trans h5
    rwa [ack_two] at this
  have hB : 131069 ≤ M := by
    have := (ack_le_ack (show 3 ≤ 5 by norm_num) (show 14 ≤ g + 99 by omega)).trans h5
    rw [ack_three] at this; norm_num at this; omega
  refine ⟨?_, fun h => ?_⟩
  · obtain ⟨x, hx⟩ : ∃ x, δ + M = x + 6 := ⟨δ + M - 6, by omega⟩
    exact num7_one hx (by unfold Big; omega)
  obtain ⟨x, hx⟩ : ∃ x, δ + M + h = x + 20 := ⟨δ + M + h - 20, by omega⟩
  have bx : Big x := by unfold Big; omega
  have s0 : SiegelEffective.U.A 3 x 0 (g + h + 99) := bounded_of_le_add_self (by omega)
  have s1 : SiegelEffective.U.A 3 x 1 (ack 5 (g + h + 99)) := SiegelEffective.U.A.ack s0
  have s2 : SiegelEffective.U.A 3 x 4 (lev (g + h)) := (Nat.factorial_le_pow _).trans (bounded_add_three_pow bx s1 s1)
  have sM : SiegelEffective.U.A 3 x 4 M := bounded_of_le_add_self (by omega)
  have s3 : SiegelEffective.U.A 3 x 5 (M * lev (g + h)) := bounded_succ_mul sM s2
  have s4 : SiegelEffective.U.A 3 x 6 (ack 8 (M * lev (g + h))) := SiegelEffective.U.A.ack s3
  have s5 := SiegelEffective.U.A.E1 bx s4
  have sd : SiegelEffective.U.A 3 x 8 δ := bounded_of_le_add_self (by omega)
  have s6 := bounded_succ_add s5 sd
  have sN : SiegelEffective.U.A 3 x 9 (M * lev (g + h)) := SiegelEffective.U.A.mono s3
  have s7 := bounded_succ_add s6 sN
  have s8 : SiegelEffective.U.A 3 x 11 (om δ (M * lev (g + h))) := by unfold AndrePinkZannierTheory.om; exact SiegelEffective.U.A.ack s7
  have s9 : SiegelEffective.U.A 3 x 12 (om δ (M * lev (g + h)) ^ 2) := by rw [sq]; exact bounded_succ_mul s8 s8
  have sP : SiegelEffective.U.A 3 x 3 (M ^ (2 * g)) :=
    bounded_add_three_pow (k := 0) bx (bounded_of_le_add_self (by omega)) (bounded_of_le_add_self (by omega))
  have sR : SiegelEffective.U.A 3 x 14 (M ^ (2 * g) + M + om δ (M * lev (g + h)) ^ 2) :=
    bounded_succ_add (bounded_succ_add (SiegelEffective.U.A.mono (k' := 12) sP) (SiegelEffective.U.A.mono (k' := 12) sM)) (SiegelEffective.U.A.mono (k' := 13) s9)
  have sT : SiegelEffective.U.A 3 x 16 (powerTower 12 (M ^ (2 * g) + M + om δ (M * lev (g + h)) ^ 2)) :=
    SiegelEffective.U.A.tw bx (bounded_of_le_add_self (by omega)) sR
  have sS : SiegelEffective.U.A 3 x 17 (powerTower 12 (M ^ (2 * g) + M + om δ (M * lev (g + h)) ^ 2) ^ 2) := by
    rw [sq]; exact bounded_succ_mul sT sT
  have sF := SiegelEffective.U.A.mono (k' := 20) sS
  refine ⟨M ^ (2 * g) + M + om δ (M * lev (g + h)) ^ 2, ?_, by omega, by omega, by omega, ?_⟩
  · unfold Big at bM ⊢; omega
  · rw [hx]; exact sF

end AndrePinkZannierTheory.P
