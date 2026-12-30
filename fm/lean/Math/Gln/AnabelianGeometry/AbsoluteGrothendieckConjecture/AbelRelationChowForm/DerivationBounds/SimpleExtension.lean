import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.DerivationBounds.SimpleExtensionUnitBall
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.DerivationBounds.FlowSeries

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.X2
open AbsoluteGrothendieck.GaussFields.HyodoTheorem Polynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem additive_zpow_natCast_mul {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] (L : Subfield CC)
    (E : CC → CC) (hadd : ∀ a ∈ L, ∀ b ∈ L, E (a + b) = E a + E b) (q : ℕ) (hq : q ≠ 0)
    [CharZero CC] (j : ℤ) (z : CC) (hz : z ∈ L) : E ((q : CC) ^ j * z) = (q : CC) ^ j * E z := by
  have hnat : ∀ (n : ℕ), ∀ w ∈ L, E ((q : CC) ^ n * w) = (q : CC) ^ n * E w := fun n w hw => by
    have h := x2_D_nsmul L E hadd (q ^ n) w hw
    rw [nsmul_eq_mul, nsmul_eq_mul, Nat.cast_pow] at h
    exact h
  rcases j with n | n
  · simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact hnat n z hz
  · rw [zpow_negSucc]
    have hq0 : (q : CC) ^ (n + 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hq)
    have hw : ((q : CC) ^ (n + 1))⁻¹ * z ∈ L :=
      L.mul_mem (L.inv_mem (L.pow_mem (natCast_mem L q) _)) hz
    have h := hnat (n + 1) _ hw
    rw [← mul_assoc, mul_inv_cancel₀ hq0, one_mul] at h
    rw [h, ← mul_assoc, inv_mul_cancel₀ hq0, one_mul]

theorem norm_derivation_le_simple_extension {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [CharZero CC] [IsAlgClosed CC] (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) (K L : Subfield CC) (x : CC)
    (F : Polynomial CC) (hKc : IsClosed (K : Set CC)) (hGO : GaussFieldAbelConverse.GenOver K L x F) (D : CC → CC)
    (hDL : ∀ a ∈ L, D a ∈ L) (hadd : ∀ a ∈ L, ∀ b ∈ L, D (a + b) = D a + D b)
    (hmul : ∀ a ∈ L, ∀ b ∈ L, D (a * b) = a * D b + b * D a) (hDK : ∀ a ∈ K, D a ∈ K)
    (c : CC) (hc : c ∈ K) (hc0 : c ≠ 0) (hK : ∀ a ∈ K, ‖D a‖ ≤ ‖c‖ * ‖a‖) :
    ∀ z ∈ L, ‖D z‖ ≤ (p : ℝ) * ‖c‖ * ‖F.derivative.eval x‖⁻¹ ^ 3 * ‖z‖ := by
  have hpp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hKL : ∀ a ∈ K, a ∈ L := fun a ha => by
    rw [hGO.2.2.2.2]; exact Subfield.subset_closure (Or.inl ha)
  have hcL : c⁻¹ ∈ L := L.inv_mem (hKL c hc)
  set E : CC → CC := fun a => c⁻¹ * D a with hE
  have hEL : ∀ a ∈ L, E a ∈ L := fun a ha => L.mul_mem hcL (hDL a ha)
  have hEadd : ∀ a ∈ L, ∀ b ∈ L, E (a + b) = E a + E b := fun a ha b hb => by
    simp only [hE]; rw [hadd a ha b hb]; ring
  have hEmul : ∀ a ∈ L, ∀ b ∈ L, E (a * b) = a * E b + b * E a := fun a ha b hb => by
    simp only [hE]; rw [hmul a ha b hb]; ring
  have hEK : ∀ a ∈ K, E a ∈ K := fun a ha => K.mul_mem (K.inv_mem hc) (hDK a ha)
  have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  have hEb : ∀ a ∈ K, ‖E a‖ ≤ ‖a‖ := fun a ha => by
    simp only [hE]
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ hcn]; exact hK a ha
  obtain ⟨hde0, hb⟩ := norm_derivative_cube_mul_derivation_le_one hp K L x F hKc hGO E hEL hEadd hEmul hEK hEb
  set de := F.derivative.eval x with hdedef
  have hden : 0 < ‖de‖ := norm_pos_iff.mpr hde0
  intro z hz
  have hDz : D z = c * E z := by simp only [hE]; field_simp
  by_cases hz0 : z = 0
  · rw [hz0, x2_D_zero L D hadd, norm_zero, mul_zero]
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  obtain ⟨m, hm1, hm2⟩ := exists_mem_Ioc_zpow hzn hp1
  have hu : (p : CC) ^ (m + 1) * z ∈ L := L.mul_mem (L.zpow_mem (natCast_mem L p) _) hz
  have hpn : ‖(p : CC) ^ (m + 1)‖ = ((p : ℝ) ^ (m + 1))⁻¹ := by rw [norm_zpow, hp, inv_zpow]
  have hppos : 0 < (p : ℝ) ^ (m + 1) := zpow_pos hp0 _
  have hu1 : ‖(p : CC) ^ (m + 1) * z‖ ≤ 1 := by
    rw [norm_mul, hpn, inv_mul_le_iff₀ hppos, mul_one]; exact hm2
  have h1 := hb _ hu hu1
  rw [additive_zpow_natCast_mul L E hEadd p hpp.ne_zero (m + 1) z hz, norm_mul, norm_mul, norm_pow, hpn] at h1
  have hEz : ‖E z‖ ≤ ‖de‖⁻¹ ^ 3 * (p : ℝ) ^ (m + 1) := by
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    calc ‖E z‖ * ‖de‖ ^ 3 = ‖de‖ ^ 3 * (((p : ℝ) ^ (m + 1))⁻¹ * ‖E z‖) * (p : ℝ) ^ (m + 1) := by
          field_simp
      _ ≤ 1 * (p : ℝ) ^ (m + 1) := by gcongr
      _ = (p : ℝ) ^ (m + 1) := one_mul _
  have hpm : (p : ℝ) ^ (m + 1) ≤ p * ‖z‖ := by
    rw [zpow_add_one₀ hp0.ne', mul_comm]; exact mul_le_mul_of_nonneg_left hm1.le hp0.le
  rw [hDz, norm_mul]
  calc ‖c‖ * ‖E z‖ ≤ ‖c‖ * (‖de‖⁻¹ ^ 3 * (p * ‖z‖)) := by
        gcongr; exact hEz.trans (by gcongr)
    _ = (p : ℝ) * ‖c‖ * ‖de‖⁻¹ ^ 3 * ‖z‖ := by ring

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.X2
