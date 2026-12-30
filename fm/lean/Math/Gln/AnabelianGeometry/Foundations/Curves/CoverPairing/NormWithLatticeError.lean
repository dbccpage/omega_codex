import Mathlib

noncomputable section
open Classical
namespace PadicSections.G.Mv

def NormBoundWithLatticeError : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (N : ℕ) (a p E n : ℕ), ¬ l ∣ a → ¬ l ∣ p →
  ∀ (t : Fin N → ℤ_[l]) (v v'' : Fin N → ℚ_[l]) (w : Fin N → ℤ_[l]),
    (n : ℚ_[l]) • v'' = (a : ℚ_[l]) • v + (fun i => (w i : ℚ_[l])) →
    1 < ‖(fun i => (t i : ℚ_[l])) ⬝ᵥ v‖ →
    1 < ‖(fun i => (t i : ℚ_[l])) ⬝ᵥ (((p : ℚ_[l]) ^ E)⁻¹ • v'')‖

theorem nrmZ_holds : NormBoundWithLatticeError := by
  intro l _ N a p E n ha hp t v v'' w hw hv
  have hl : l.Prime := Fact.out
  set tq : Fin N → ℚ_[l] := fun i => (t i : ℚ_[l])
  have h1 : ‖(a : ℚ_[l])‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd hl).mpr ha)
  have h2 : ‖(p : ℚ_[l])‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd hl).mpr hp)
  have h3 : ‖(n : ℚ_[l])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := l) (n : ℤ)
  have hwint : tq ⬝ᵥ (fun i => (w i : ℚ_[l])) = ((∑ i, t i * w i : ℤ_[l]) : ℚ_[l]) := by
    simp [tq, dotProduct, PadicInt.coe_sum, PadicInt.coe_mul]
  have hw1 : ‖tq ⬝ᵥ (fun i => (w i : ℚ_[l]))‖ ≤ 1 := by
    rw [hwint, PadicInt.padic_norm_e_of_padicInt]; exact PadicInt.norm_le_one _
  have hav : ‖tq ⬝ᵥ ((a : ℚ_[l]) • v)‖ = ‖tq ⬝ᵥ v‖ := by
    rw [dotProduct_smul, smul_eq_mul, norm_mul, h1, one_mul]
  have hsum : ‖tq ⬝ᵥ ((n : ℚ_[l]) • v'')‖ = ‖tq ⬝ᵥ v‖ := by
    rw [hw, dotProduct_add, ← hav]
    apply IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm _ |>.trans
    · rw [max_eq_left]; linarith [hav ▸ hv]
    · intro h; linarith [hav ▸ hv]
  have hle : ‖tq ⬝ᵥ ((n : ℚ_[l]) • v'')‖ ≤ ‖tq ⬝ᵥ v''‖ := by
    rw [dotProduct_smul, smul_eq_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) h3
  rw [dotProduct_smul, smul_eq_mul, norm_mul, norm_inv, norm_pow, h2, one_pow, inv_one, one_mul]
  linarith

end PadicSections.G.Mv
