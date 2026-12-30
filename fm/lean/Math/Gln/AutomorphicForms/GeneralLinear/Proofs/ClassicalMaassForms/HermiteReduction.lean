import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassicalMaassForms.ColumnReduction

open NumberField Complex RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate Classical MatrixGroups

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntegralHermiteReduction
open GeneralLinearForms.ClassicalMaassForms

theorem exists_int_matrix_clearing_rat_column {n : ℕ} (i : Fin n) (x : Fin n → ℚ) :
    ∃ τ : Matrix (Fin n) (Fin n) ℤ, K i.val τ ∧ ∀ a, i < a → ∑ k, (τ a k : ℚ) * x k = 0 := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  choose y hy using hd
  obtain ⟨τ, hτ, h0⟩ := red i _ y rfl
  refine ⟨τ, hτ, fun a ha => ?_⟩
  have hd0 : ((d : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero d.2
  have h1 : ∑ k, τ a k * y k = 0 := h0 a ha
  have h2 : ((d : ℤ) : ℚ) * ∑ k, (τ a k : ℚ) * x k = 0 := by
    have h3 : (∑ k, (τ a k : ℚ) * (y k : ℚ)) = 0 := by exact_mod_cast h1
    rw [Finset.mul_sum, ← h3]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := hy k
    simp only [eq_intCast, zsmul_eq_mul] at this
    rw [this]; ring
  exact (mul_eq_zero.1 h2).resolve_left hd0

theorem tri (n : ℕ) (γ : GL (Fin n) ℚ) : ∀ j : ℕ, j ≤ n → ∃ (σ : SpecialLinearGroup (Fin n) ℤ) (p : GL (Fin n) ℚ),
    γ = SpecialLinearGroup.mapGL ℚ σ * p ∧ ∀ a b : Fin n, b.val < j → b < a → p.val a b = 0 := by
  intro j
  induction j with
  | zero => exact fun _ => ⟨1, γ, by simp, fun a b hb => absurd hb (Nat.not_lt_zero _)⟩
  | succ j ih =>
    intro hj
    obtain ⟨σ, p, hγ, hp⟩ := ih (by omega)
    obtain ⟨τ, hτ, h0⟩ := exists_int_matrix_clearing_rat_column (⟨j, by omega⟩ : Fin n) (fun k => p.val k ⟨j, by omega⟩)
    let t : SpecialLinearGroup (Fin n) ℤ := ⟨τ, hτ.1⟩
    refine ⟨σ * t⁻¹, SpecialLinearGroup.mapGL ℚ t * p, ?_, fun a b hb hab => ?_⟩
    · rw [map_mul, map_inv, hγ]; group
    · have hval : (SpecialLinearGroup.mapGL ℚ t * p).val a b = ∑ k, (τ a k : ℚ) * p.val k b := by
        rw [Units.val_mul, mul_apply]
        rfl
      rw [hval]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb' | hb'
      · refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : b < k
        · rw [hp k b hb' hk, mul_zero]
        · have hkb : k ≤ b := not_lt.1 hk
          have hkj : k.val < j := lt_of_le_of_lt hkb hb'
          have hak : a ≠ k := (lt_of_le_of_lt hkb hab).ne'
          rw [hτ.2 a k hkj, one_apply_ne hak]; simp
      · have hbe : b = ⟨j, hj⟩ := Fin.ext hb'
        rw [hbe] at hab ⊢
        exact h0 a hab

theorem main : RationalParabolicDecomposition := by
  intro n γ i _ hi
  obtain ⟨σ, p, hγ, hp⟩ := tri n γ i hi
  exact ⟨σ, p, hγ, fun a b hb ha => hp a b hb (Fin.lt_def.2 (lt_of_lt_of_le hb ha))⟩

end GeneralLinearForms.Proofs₂.IntegralHermiteReduction
