import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.SenTheory.SenOperatorFamily
noncomputable section
open Classical Matrix
namespace PadicSections.G.SectionDatumSenTheory

theorem tate_norm_zc₃ {l : ℕ} [Fact l.Prime] (x : ℤ_[l]) : ‖zc x‖ = ‖x‖ := by
  have h : zc x = (((x : ℚ_[l]) : PadicAlgCl l) : ℂ_[l]) := by
    simp only [zc, RingHom.comp_apply, PadicComplex.coe_eq]
    exact IsScalarTower.algebraMap_apply ℚ_[l] (PadicAlgCl l) ℂ_[l] _
  rw [h, PadicComplex.norm_extends, PadicAlgCl.norm_extends, PadicInt.padic_norm_e_of_padicInt]

theorem Tate_A_normChi {l : ℕ} [Fact l.Prime] (σ : Au l) : ‖chi σ‖ = 1 := by
  unfold chi
  rw [tate_norm_zc₃]
  exact PadicInt.isUnit_iff.mp (Units.isUnit _)

theorem Tate_A_powNat {l : ℕ} [Fact l.Prime] (c : ℂ_[l]) (hc : ‖c‖ = 1) (n : ℕ) :
    ‖c ^ n - 1‖ ≤ n * ‖c - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : c ^ (n + 1) - 1 = c * (c ^ n - 1) + (c - 1) := by ring
    rw [e]
    calc ‖c * (c ^ n - 1) + (c - 1)‖ ≤ ‖c * (c ^ n - 1)‖ + ‖c - 1‖ := norm_add_le _ _
      _ = ‖c ^ n - 1‖ + ‖c - 1‖ := by rw [norm_mul, hc, one_mul]
      _ ≤ n * ‖c - 1‖ + ‖c - 1‖ := by gcongr
      _ = ((n + 1 : ℕ) : ℝ) * ‖c - 1‖ := by push_cast; ring

theorem Tate_A_powInt {l : ℕ} [Fact l.Prime] (c : ℂ_[l]) (hc : ‖c‖ = 1) (j : ℤ) :
    ‖c ^ j - 1‖ ≤ (j.natAbs : ℝ) * ‖c - 1‖ := by
  have c0 : c ≠ 0 := by intro h; rw [h, norm_zero] at hc; exact zero_ne_one hc
  rcases Int.natAbs_eq j with h | h
  · rw [h, zpow_natCast]; exact Tate_A_powNat c hc _
  · rw [h, _root_.zpow_neg, zpow_natCast]
    have hn : c ^ j.natAbs ≠ 0 := pow_ne_zero _ c0
    have e : (c ^ j.natAbs)⁻¹ - 1 = -(c ^ j.natAbs - 1) * (c ^ j.natAbs)⁻¹ := by
      field_simp; ring
    rw [e, norm_mul, norm_neg, norm_inv, norm_pow, hc, one_pow, inv_one, mul_one, Int.natAbs_neg, Int.natAbs_natCast]
    exact Tate_A_powNat c hc _

end PadicSections.G.SectionDatumSenTheory
