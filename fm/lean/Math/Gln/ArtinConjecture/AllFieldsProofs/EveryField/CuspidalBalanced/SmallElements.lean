import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.UnramifiedFrobeniusCharpoly.B
open IsLocalRing

theorem j_small {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O]
    [Module.Finite ℤ_[p] O] (j : O →+* PadicAlgCl p)
    (hjZ : ∀ x : ℤ_[p], j (algebraMap ℤ_[p] O x) = algebraMap ℚ_[p] (PadicAlgCl p) (x : ℚ_[p])) (hp0 : (p : O) ≠ 0) :
    ∀ ε > 0, ∃ m : ℕ, ∀ x ∈ maximalIdeal O ^ m, ‖j x‖ < ε := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ_[p]) (M := O)
  set C := ∑ b ∈ s, ‖j b‖ with hCdef
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hC : ∀ z : O, ‖j z‖ ≤ C := by
    intro z
    have hz : z ∈ Submodule.span ℤ_[p] (s : Set O) := hs ▸ Submodule.mem_top
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hz
    rw [← hf, map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [Algebra.smul_def, map_mul, hjZ, norm_mul, PadicAlgCl.norm_extends, PadicInt.padic_norm_e_of_padicInt]
    exact mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨e, u, he⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hp0 hϖ
  have hϖe : ϖ ^ e = ↑u⁻¹ * (p : O) := by rw [he, ← mul_assoc, Units.inv_mul, one_mul]
  have hpn : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p, PadicAlgCl.norm_extends, Padic.norm_p]
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  intro ε hε
  have hC1 : (0 : ℝ) < C + 1 := by linarith
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (p : ℝ)⁻¹ ^ k < ε / (C + 1) := exists_pow_lt_of_lt_one (div_pos hε hC1) hp1
  refine ⟨e * k, fun x hx => ?_⟩
  rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hx
  obtain ⟨a, rfl⟩ := hx
  have e1 : a * ϖ ^ (e * k) = (a * ↑u⁻¹ ^ k) * (p : O) ^ k := by rw [pow_mul, hϖe, mul_pow]; ring
  rw [e1, map_mul, map_pow, norm_mul, norm_pow, map_natCast, hpn]
  calc ‖j (a * ↑u⁻¹ ^ k)‖ * (p : ℝ)⁻¹ ^ k ≤ C * (p : ℝ)⁻¹ ^ k :=
        mul_le_mul_of_nonneg_right (hC _) (by positivity)
    _ ≤ (C + 1) * (p : ℝ)⁻¹ ^ k := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hk hC1
    _ = ε := by field_simp

end ArtinAllFieldsProofs.UnramifiedFrobeniusCharpoly.B
