import Mathlib
import Gln.AbelianVarieties.UniformBounds.Part01
import Gln.ZilberPink.SiegelEffective.UniformBounds.Main

set_option autoImplicit false
noncomputable section
namespace AndrePinkZannierTheory
open SiegelZilberPink SiegelEffective

theorem num8_red {R h : ℕ} (hR : SiegelEffective.Big R) (hh : h ≤ R) : 8 * SiegelZilberPink.N.red h + 4 * h ≤ SiegelEffective.E 1 R := SiegelEffective.step0 hR (by
  unfold SiegelZilberPink.N.red
  repeat' first | exact SiegelEffective.Le.atom (by with_reducible assumption) | (with_reducible first | apply SiegelEffective.Le.add | apply SiegelEffective.Le.mul | apply SiegelEffective.Le.pow) | exact SiegelEffective.Le.num)

theorem two_mul_ack_five_le_ack_seven {M : ℕ} (hM : 65536 ≤ M) : 2 * ack 5 (M + 1065) ≤ ack 7 M := by
  have e : ack 5 (M + 1066) = ack 4 (ack 5 (M + 1065)) := ack_succ_succ 4 (M + 1065)
  have h0 := ack_le_ack (show 2 ≤ 4 by norm_num) (le_refl (ack 5 (M + 1065)))
  rw [ack_two] at h0
  have h2 := ack_le_ack (show 2 ≤ 5 by norm_num) (le_refl M)
  rw [ack_two] at h2
  have h3 : ack 5 (ack 5 M) < ack 7 M := by
    have := ack_ack_lt_ack_max_add_two 5 5 M
    rwa [max_self] at this
  have h4 : ack 5 (M + 1066) ≤ ack 5 (ack 5 M) := ack_le_ack le_rfl (by omega)
  omega

theorem P.num8 : UniformBoundsDef1 := by
  intro g M hM hd
  obtain ⟨bM, gM⟩ := SiegelEffective.U.lev_big hM hd
  have hk : M + 999 < SiegelEffective.kap M := lt_ack_right 5 _
  have bk : SiegelEffective.Big (SiegelEffective.kap M) := bM.mono (by omega)
  refine ⟨SiegelEffective.E 1 (SiegelEffective.kap M), ?_, (le_of_lt (by omega : M < SiegelEffective.kap M)).trans (SiegelEffective.le_E 1 _), ?_⟩
  · unfold AbelianUniformBounds.IsScaleUpToGenus
    refine ⟨bk.E 1, fun h' hh => ?_⟩
    have hl : SiegelEffective.lev h' ≤ M := Nat.le_of_dvd hM ((SiegelEffective.U.lev_dvd hh).trans hd)
    have r := num8_red bk (show h' ≤ SiegelEffective.kap M by omega)
    have hkl : SiegelEffective.kap (SiegelEffective.lev h') ≤ SiegelEffective.kap M := by
      unfold SiegelEffective.kap; exact ack_le_ack le_rfl (by omega)
    exact ⟨hkl.trans (SiegelEffective.le_E 1 _), by omega, by omega⟩
  · intro D d hD hd'
    have e1 : SiegelEffective.E 32 (SiegelEffective.E 1 (SiegelEffective.kap M)) ≤ ack 5 (M + 1065) := by
      have := SiegelEffective.E_le_ack (R := SiegelEffective.kap M) (x := M + 999) (by unfold SiegelEffective.kap; exact le_rfl) 33
      rw [SiegelEffective.E_E]
      exact this.trans (ack_le_ack le_rfl (by omega))
    have hA := two_mul_ack_five_le_ack_seven bM
    have h7 : M < ack 7 M := lt_ack_right 7 M
    unfold AbelianUniformBounds.pw AndrePinkZannierTheory.size
    have he : 2 * SiegelEffective.E 32 (SiegelEffective.E 1 (SiegelEffective.kap M)) ≤ ack 7 M := by omega
    have hx : 0 < D * d := Nat.mul_pos hD hd'
    have hb : D * (d * d) + 2 ≤ (ack 7 M * (D * d)) ^ 2 := by
      have h1 : D * (d * d) ≤ (D * d) * (D * d) := by
        calc D * (d * d) = 1 * (D * (d * d)) := (one_mul _).symm
          _ ≤ D * (D * (d * d)) := Nat.mul_le_mul hD le_rfl
          _ = (D * d) * (D * d) := by ring
      have h2 : (ack 7 M * (D * d)) ^ 2 = (ack 7 M * ack 7 M) * ((D * d) * (D * d)) := by ring
      have h3 : 4 ≤ ack 7 M * ack 7 M := Nat.mul_le_mul (show 2 ≤ ack 7 M by omega) (show 2 ≤ ack 7 M by omega)
      have h4 : 1 ≤ (D * d) * (D * d) := Nat.mul_pos hx hx
      rw [h2]; nlinarith
    calc (D * (d * d) + 2) ^ SiegelEffective.E 32 (SiegelEffective.E 1 (SiegelEffective.kap M))
        ≤ ((ack 7 M * (D * d)) ^ 2) ^ SiegelEffective.E 32 (SiegelEffective.E 1 (SiegelEffective.kap M)) := Nat.pow_le_pow_left hb _
      _ = (ack 7 M * (D * d)) ^ (2 * SiegelEffective.E 32 (SiegelEffective.E 1 (SiegelEffective.kap M))) := by rw [← pow_mul]
      _ ≤ (ack 7 M * (D * d)) ^ ack 7 M := Nat.pow_le_pow_right (Nat.mul_pos (by omega) hx) he

end AndrePinkZannierTheory
