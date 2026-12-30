import Gln.AbelianVarieties.UniformBounds.LatticeMarkingStatements
import Gln.ZilberPink.SiegelEffective.Monotonicity

set_option autoImplicit false
namespace AbelianUniformBounds.P.LatticeNumericalBounds
open SiegelEffective

theorem ack_five_ack_six (k : ℕ) : ack 5 (ack 6 k) = ack 6 (k + 1) := (ack_succ_succ 5 k).symm

theorem big_ack_five_one : Big (ack 5 1) := by
  have e0 : ack 4 0 = 13 := by rw [show ack 4 0 = ack 3 1 from ack_succ_zero 3, ack_three] <;> norm_num
  have e1 : ack 4 1 = 65533 := by
    rw [show ack 4 1 = ack 3 (ack 4 0) from ack_succ_succ 3 0, e0, ack_three] <;> norm_num
  have e2 : ack 5 1 = ack 4 (ack 4 1) := by
    rw [show ack 5 1 = ack 4 (ack 5 0) from ack_succ_succ 4 0, show ack 5 0 = ack 4 1 from ack_succ_zero 4]
  have h := add_lt_ack 4 (ack 4 1)
  unfold Big; rw [e2]; omega

theorem key {n a : ℕ} (hn : Big n) (h : Le 99 n a) : a ≤ ack 5 (ack 5 n) := by
  have h2 : n + 99 ≤ ack 5 n := by
    have := ack_le_ack (show 2 ≤ 5 by norm_num) (le_refl n)
    rw [ack_two] at this; unfold Big at hn; omega
  exact (h hn).trans ((tw_le_ack 99 n).trans (ack_le_ack (by norm_num) h2))

theorem below {z a : ℕ} (hz : Big z) (h : Le 99 z a) : a ≤ ack 5 (z.factorial + 999) :=
  (h hz).trans ((tw_le_ack 99 z).trans (ack_le_ack (by norm_num) (by have := Nat.self_le_factorial z; omega)))

theorem powerBound_le_powerBound {a b c R X Y : ℕ} (hR : Big R) (hac : a < c) (hbc : b < c) (hX : X ≤ pw b R Y) :
    pw a R X ≤ pw c R Y := by
  unfold pw at *
  have hA : E a R ≤ E (max a b) R := E_mono_left (le_max_left a b) R
  have hB : E b R ≤ E (max a b) R := E_mono_left (le_max_right a b) R
  have hM : Big (E (max a b) R) := hR.E _
  have h4 : powerTower (E (max a b) R) (E (max a b) R) ≤ E c R := by
    rw [← E_succ]; exact E_mono_left (Nat.succ_le_of_lt (max_lt hac hbc)) R
  generalize E (max a b) R = M at hA hB hM h4
  have hZ : 2 ≤ Y + 2 := by omega
  have hM1 : 1 ≤ M := le_trans (by norm_num) hM
  have h1 : X + 2 ≤ (Y + 2) ^ M + 2 := by
    have := Nat.pow_le_pow_right (show 0 < Y + 2 by omega) hB
    omega
  have t : 2 ≤ (Y + 2) ^ M := hZ.trans ((pow_one (Y + 2)).symm.le.trans (Nat.pow_le_pow_right (by omega) hM1))
  have h2 : (Y + 2) ^ M + 2 ≤ (Y + 2) ^ (M + 1) := by
    rw [pow_succ]; nlinarith [Nat.mul_le_mul_left ((Y + 2) ^ M) hZ]
  have h3 : (M + 1) * M ≤ powerTower M M := by
    have : Le 2 M ((M + 1) * M) := Le.mul (Le.add (Le.atom le_rfl) Le.num) (Le.atom le_rfl)
    exact (this hM).trans (tw_mono_left (le_trans (by norm_num) hM) M)
  calc (X + 2) ^ E a R ≤ ((Y + 2) ^ (M + 1)) ^ E a R := Nat.pow_le_pow_left (h1.trans h2) _
    _ ≤ ((Y + 2) ^ (M + 1)) ^ M := Nat.pow_le_pow_right (by positivity) hA
    _ = (Y + 2) ^ ((M + 1) * M) := (pow_mul _ _ _).symm
    _ ≤ (Y + 2) ^ E c R := Nat.pow_le_pow_right (by omega) (h3.trans h4)

theorem part2 (a R X : ℕ) (hR : Big R) : X ≤ pw a R X ∧ pw a (E 1 R) X = pw (a + 1) R X ∧
    ∀ n ≤ R, 4 ^ (n * n) * X ≤ pw 1 R X ∧ X ^ n ≤ pw 1 R X ∧
      (E 1 R * X * (E 1 R * X)) ^ 2 ≤ pw 2 R X := by
  have hX : 1 ≤ X + 2 := by omega
  refine ⟨?_, by unfold pw; rw [E_E], fun n hn => ⟨?_, ?_, ?_⟩⟩
  · unfold pw
    have h0 : 1 ≤ E a R := le_trans (le_trans (by norm_num) hR) (le_E a R)
    calc X ≤ X + 2 := Nat.le_add_right X 2
      _ = (X + 2) ^ 1 := (pow_one _).symm
      _ ≤ (X + 2) ^ E a R := Nat.pow_le_pow_right hX h0
  · unfold pw
    have h4 : 4 ≤ (X + 2) ^ 2 := by nlinarith
    have hl : 2 * (n * n) + 1 ≤ E 1 R := step0 hR (by
      repeat' first | exact Le.atom hn | (apply Le.lit; decide) | apply Le.add | apply Le.mul)
    calc 4 ^ (n * n) * X ≤ (X + 2) ^ (2 * (n * n)) * (X + 2) ^ 1 := by
          rw [pow_mul (X + 2) 2 (n * n), pow_one]
          exact Nat.mul_le_mul (Nat.pow_le_pow_left h4 _) (Nat.le_add_right X 2)
      _ = (X + 2) ^ (2 * (n * n) + 1) := (pow_add _ _ _).symm
      _ ≤ (X + 2) ^ E 1 R := Nat.pow_le_pow_right hX hl
  · unfold pw
    exact (Nat.pow_le_pow_left (Nat.le_add_right X 2) n).trans
      (Nat.pow_le_pow_right hX (hn.trans (le_E 1 R)))
  · unfold pw
    have hF : E 1 R * X ≤ (X + 2) ^ (E 1 R + 1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _))
        (Nat.le_add_right X 2)
    have hl : (E 1 R + 1 + (E 1 R + 1)) * 2 ≤ E 2 R := step (k := 1) hR (by
      repeat' first | exact Le.atom le_rfl | (apply Le.lit; decide) | apply Le.add | apply Le.mul)
    calc (E 1 R * X * (E 1 R * X)) ^ 2 ≤ ((X + 2) ^ (E 1 R + 1) * (X + 2) ^ (E 1 R + 1)) ^ 2 :=
          Nat.pow_le_pow_left (Nat.mul_le_mul hF hF) 2
      _ = (X + 2) ^ ((E 1 R + 1 + (E 1 R + 1)) * 2) := by rw [← pow_add, ← pow_mul]
      _ ≤ (X + 2) ^ E 2 R := Nat.pow_le_pow_right hX hl

theorem sc_part (H : ℕ) : IsScaleUpToGenus H (ack 5 ((ack 5 (H + 99)).factorial + 999)) := by
  have hz : Big (ack 5 (H + 99)) := big_ack_five_one.mono (ack_mono_right 5 (by omega))
  have hh : ∀ h', h' ≤ H → h' ≤ ack 5 (H + 99) := fun h' h => by
    have := lt_ack_right 5 (H + 99); omega
  refine ⟨hz.mono ((Nat.self_le_factorial _).trans ((Nat.le_add_right _ 999).trans (lt_ack_right 5 _).le)),
    fun h' hh' => ⟨?_, ?_, ?_⟩⟩
  · show ack 5 ((ack 5 (h' + 99)).factorial + 999) ≤ _
    exact ack_mono_right 5 (Nat.add_le_add_right (Nat.factorial_le (ack_mono_right 5 (by omega))) 999)
  · have h1 := hh h' hh'
    refine below hz ?_
    unfold SiegelZilberPink.N.red
    repeat' first | exact Le.atom h1 | (apply Le.lit; decide) | apply Le.add | apply Le.mul | apply Le.pow
  · exact below hz (Le.mul Le.num (Le.atom (hh h' hh')))

theorem tower_ack_five_factorial_le_ack_six (g : ℕ) :
    E 99 (ack 5 ((ack 5 (32 * (g + 1) ^ 2 + 99)).factorial + 999)) ≤ ack 6 (g + 9) := by
  have hG : Big (ack 6 g) := big_ack_five_one.mono (by rw [← ack_succ_zero 5]; exact ack_mono_right 6 (Nat.zero_le g))
  have hg : g ≤ ack 6 g := (lt_ack_right 6 g).le
  have s1 : 32 * (g + 1) ^ 2 + 99 ≤ ack 6 (g + 1 + 1) := by
    rw [← ack_five_ack_six, ← ack_five_ack_six]
    refine key hG ?_
    repeat' first | exact Le.atom hg | (apply Le.lit; decide) | apply Le.add | apply Le.mul | apply Le.pow
  have s2 : ack 5 (32 * (g + 1) ^ 2 + 99) ≤ ack 6 (g + 1 + 1 + 1) :=
    (ack_mono_right 5 s1).trans (ack_five_ack_six _).le
  have hz : Big (ack 5 (32 * (g + 1) ^ 2 + 99)) := big_ack_five_one.mono (ack_mono_right 5 (by omega))
  have s3 : (ack 5 (32 * (g + 1) ^ 2 + 99)).factorial + 1197 ≤ ack 6 (g + 1 + 1 + 1 + 1 + 1) := by
    rw [← ack_five_ack_six, ← ack_five_ack_six]
    exact key (hz.mono s2) (Le.add (Le.fact (Le.atom s2)) Le.num)
  calc E 99 _ ≤ ack 5 ((ack 5 (32 * (g + 1) ^ 2 + 99)).factorial + 999 + 2 * 99) := E_le_ack le_rfl 99
    _ ≤ ack 5 (ack 6 (g + 1 + 1 + 1 + 1 + 1)) := ack_mono_right 5 (by omega)
    _ = ack 6 (g + 1 + 1 + 1 + 1 + 1 + 1) := ack_five_ack_six _
    _ ≤ ack 6 (g + 9) := ack_mono_right 6 (by omega)

theorem part3 (g : ℕ) : ∃ R, IsScaleUpToGenus (32 * (g + 1) ^ 2) R ∧ ∀ d, 0 < d → pw 99 R d ≤ bound g d := by
  refine ⟨_, sc_part _, fun d hd => ?_⟩
  unfold pw bound
  have hA : Big (ack 6 (g + 9)) := big_ack_five_one.mono (by rw [← ack_succ_zero 5]; exact ack_mono_right 6 (Nat.zero_le _))
  have hd2 : d + 2 ≤ ack 6 (g + 9) * d := by unfold Big at hA; nlinarith
  exact (Nat.pow_le_pow_left hd2 _).trans (Nat.pow_le_pow_right (Nat.mul_pos (ack_pos 6 _) hd) (tower_ack_five_factorial_le_ack_six g))

end AbelianUniformBounds.P.LatticeNumericalBounds

theorem AbelianUniformBounds.P.num : AbelianUniformBounds.NumericalBounds₂ :=
  ⟨fun _ _ _ _ _ _ hR hac hbc hX => AbelianUniformBounds.P.LatticeNumericalBounds.powerBound_le_powerBound hR hac hbc hX,
    fun a R X hR => AbelianUniformBounds.P.LatticeNumericalBounds.part2 a R X hR, AbelianUniformBounds.P.LatticeNumericalBounds.part3⟩
