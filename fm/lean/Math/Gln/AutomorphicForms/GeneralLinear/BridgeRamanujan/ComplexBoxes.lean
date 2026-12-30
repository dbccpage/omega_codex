import Gln.AutomorphicForms.GeneralLinear.BridgeRamanujan.Lemmas

open Filter Topology

noncomputable section
namespace GeneralLinearForms.RamanujanBridge.ComplexFieldCharacterization

theorem box_iff {R : Type} [CommRing R] [Algebra ℚ R] {d : ℕ} (b : Fin d → R) (N : ℕ) (x : R) :
    Box b N x ↔ ∃ p : Fin d → ℚ, (∀ i, N * |p i| ≤ 1) ∧ x = ∑ i, p i • b i := by
  constructor
  · rintro ⟨M, m, h1, h2⟩
    have hM : (0 : ℚ) < M + 1 := by positivity
    refine ⟨fun i => m i / (M + 1), fun i => ?_, ?_⟩
    · have : ((N * (m i).natAbs : ℕ) : ℚ) ≤ ((M + 1 : ℕ) : ℚ) := Nat.cast_le.2 (h1 i)
      rw [abs_div, abs_of_pos hM, ← mul_div_assoc, div_le_one hM]
      simpa using this
    · rw [nat_eq, comb_eq, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ] at h2
      have := congrArg (fun y => ((M : ℚ) + 1)⁻¹ • y) h2
      simp only [Nat.cast_add, Nat.cast_one, inv_smul_smul₀ hM.ne', Finset.smul_sum] at this
      rw [this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← zsmul_eq_mul, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, ← div_eq_inv_mul]
  · rintro ⟨p, h1, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M, ∏ i, (p i).den = M + 1 := Nat.exists_eq_succ_of_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => (p i).den_nz)
    have key : ∀ i, ∃ m : ℤ, (m : ℚ) = (M + 1 : ℕ) * p i := fun i => by
      obtain ⟨k, hk⟩ : (p i).den ∣ M + 1 := hM ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      refine ⟨k * (p i).num, ?_⟩
      rw [hk]
      push_cast
      rw [← Rat.den_mul_eq_num]
      ring
    choose m hm using key
    refine ⟨M, m, fun i => ?_, ?_⟩
    · have : ((N * (m i).natAbs : ℕ) : ℚ) ≤ ((M + 1 : ℕ) : ℚ) := by
        rw [Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs, hm, abs_mul, Nat.abs_cast, mul_left_comm]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) (h1 i)
      exact Nat.cast_le.1 this
    · rw [nat_eq, comb_eq, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← zsmul_eq_mul, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, hm]

theorem box_complex_iff (N : ℕ) (x : ℂ) : Box ![1, Complex.I] N x ↔ ∃ p q : ℚ, (N * |x.re| ≤ 1 ∧ N * |x.im| ≤ 1) ∧ x.re = p ∧ x.im = q := by
  rw [box_iff]
  constructor
  · rintro ⟨p, h, rfl⟩
    have h0 := h 0
    have h1 := h 1
    refine ⟨p 0, p 1, ?_⟩
    simp only [Fin.sum_univ_two, Rat.smul_def]
    simp
    exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
  · rintro ⟨p, q, ⟨h0, h1⟩, e0, e1⟩
    rw [e0] at h0
    rw [e1] at h1
    refine ⟨![p, q], Fin.forall_fin_two.2 ⟨by simpa using (by exact_mod_cast h0 : N * |p| ≤ 1), by simpa using (by exact_mod_cast h1 : N * |q| ≤ 1)⟩, ?_⟩
    apply Complex.ext <;> simp [Fin.sum_univ_two, Rat.smul_def, e0, e1]

end GeneralLinearForms.RamanujanBridge.ComplexFieldCharacterization
