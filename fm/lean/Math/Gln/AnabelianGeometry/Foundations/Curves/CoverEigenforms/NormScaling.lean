import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.Part01

noncomputable section
open Classical
namespace PadicSections.G.Mv

def Nrm : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (N : ℕ) (a p E n : ℕ), ¬ l ∣ a → ¬ l ∣ p → n ≠ 0 →
  ∀ (t : Fin N → ℤ_[l]) (v : Fin N → ℚ_[l]), 1 < ‖(fun i => (t i : ℚ_[l])) ⬝ᵥ v‖ →
    1 < ‖(fun i => (t i : ℚ_[l])) ⬝ᵥ (((a : ℚ_[l]) * ((p : ℚ_[l]) ^ E)⁻¹ * ((n : ℚ_[l]))⁻¹) • v)‖

theorem nrm_holds₃ : Nrm := by
  intro l _ N a p E n ha hp hn t v hv
  have hl : l.Prime := Fact.out
  rw [dotProduct_smul, smul_eq_mul, norm_mul]
  have h1 : ‖(a : ℚ_[l])‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd hl).mpr ha)
  have h2 : ‖(p : ℚ_[l])‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd hl).mpr hp)
  have h3 : ‖(n : ℚ_[l])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := l) (n : ℤ)
  have h4 : 0 < ‖(n : ℚ_[l])‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hn)
  have hq : 1 ≤ ‖(a : ℚ_[l]) * ((p : ℚ_[l]) ^ E)⁻¹ * ((n : ℚ_[l]))⁻¹‖ := by
    rw [norm_mul, norm_mul, norm_inv, norm_inv, norm_pow, h1, h2, one_pow, inv_one, one_mul, one_mul]
    exact one_le_inv₀ h4 |>.mpr h3
  exact lt_of_lt_of_le hv (le_mul_of_one_le_left (norm_nonneg _) hq)

end PadicSections.G.Mv
