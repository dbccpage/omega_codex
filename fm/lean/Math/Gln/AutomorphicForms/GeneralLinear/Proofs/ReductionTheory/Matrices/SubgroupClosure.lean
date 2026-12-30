import Gln.AutomorphicForms.GeneralLinear.ReductionTheory.MatrixSubgroups

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.ReductionMatrixSubgroups
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

variable {R : Type} [CommRing R] {n : ℕ}

theorem mirabolic_one₂ (p : ℕ) : IsUnipotentFromRow p (1 : GL (Fin n) R) := by
  intro a b _ _; simp [one_apply]

theorem mirabolic_mul₂ {p : ℕ} {g h : GL (Fin n) R} (hg : IsUnipotentFromRow p g) (hh : IsUnipotentFromRow p h) : IsUnipotentFromRow p (g * h) := by
  intro a b ha hb
  rw [Units.val_mul, mul_apply, Finset.sum_eq_single a]
  · rw [hg a a ha le_rfl, if_pos rfl, one_mul]; exact hh a b ha hb
  · intro c _ hca
    rcases lt_or_gt_of_ne hca with hc | hc
    · rw [hg a c ha hc.le, if_neg (Ne.symm hca), zero_mul]
    · have hbc : b ≠ c := fun e => by rw [e] at hb; exact absurd hc (not_lt.2 hb)
      rw [hh c b (le_trans ha (Fin.le_def.1 hc.le)) (le_trans hb hc.le), if_neg (Ne.symm hbc), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem mirabolicChain_inv {p : ℕ} {g : GL (Fin n) R} (hg : IsUnipotentFromRow p g) : IsUnipotentFromRow p g⁻¹ := by
  have key : ∀ m, ∀ a : Fin n, p ≤ a.val → n - a.val ≤ m → ∀ b : Fin n, b ≤ a →
      (g⁻¹ : GL (Fin n) R).val a b = if a = b then 1 else 0 := by
    intro m
    induction m with
    | zero => intro a _ hm; have := a.2; omega
    | succ m ih =>
      intro a ha hm b hb
      have e : (g.val * (g⁻¹ : GL (Fin n) R).val) a b = (1 : Matrix (Fin n) (Fin n) R) a b := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [mul_apply, Finset.sum_eq_single a, hg a a ha le_rfl, if_pos rfl, one_mul, one_apply] at e
      · exact e
      · intro c _ hca
        rcases lt_or_gt_of_ne hca with hc | hc
        · rw [hg a c ha hc.le, if_neg (Ne.symm hca), zero_mul]
        · have hc' : a.val < c.val := hc
          have hbc : c ≠ b := fun e => by rw [← e] at hb; exact absurd hc (not_lt.2 hb)
          rw [ih c (by omega) (by omega) b (le_trans hb hc.le), if_neg hbc, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
  intro a b ha hb
  exact key n a ha (by omega) b hb

theorem unipotent_iff_mirabolic_zero (g : GL (Fin n) R) : Uni g ↔ IsUnipotentFromRow 0 g :=
  ⟨fun h a b _ hb => h a b hb, fun h a b hb => h a b (Nat.zero_le _) hb⟩

theorem columnUnipotent_one (l : ℕ) : IsUnipotentTrivialColumns₂ l (1 : GL (Fin n) R) :=
  ⟨(unipotent_iff_mirabolic_zero _).2 (mirabolic_one₂ 0), fun a b _ hab => by simp [one_apply, hab]⟩

theorem columnUnipotent_mul₃ {l : ℕ} {g h : GL (Fin n) R} (hg : IsUnipotentTrivialColumns₂ l g) (hh : IsUnipotentTrivialColumns₂ l h) : IsUnipotentTrivialColumns₂ l (g * h) := by
  refine ⟨(unipotent_iff_mirabolic_zero _).2 (mirabolic_mul₂ ((unipotent_iff_mirabolic_zero _).1 hg.1) ((unipotent_iff_mirabolic_zero _).1 hh.1)), fun a b hb hab => ?_⟩
  rw [Units.val_mul, mul_apply, Finset.sum_eq_single b]
  · rw [hg.2 a b hb hab, zero_mul]
  · intro c _ hcb; rw [hh.2 c b hb hcb, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem columnUnipotent_inv₃ {l : ℕ} {g : GL (Fin n) R} (hg : IsUnipotentTrivialColumns₂ l g) : IsUnipotentTrivialColumns₂ l g⁻¹ := by
  refine ⟨(unipotent_iff_mirabolic_zero _).2 (mirabolicChain_inv ((unipotent_iff_mirabolic_zero _).1 hg.1)), fun a b hb hab => ?_⟩
  have e : ((g⁻¹ : GL (Fin n) R).val * g.val) a b = (1 : Matrix (Fin n) (Fin n) R) a b := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [mul_apply, Finset.sum_eq_single b, hg.1 b b le_rfl, if_pos rfl, mul_one, one_apply, if_neg hab] at e
  · exact e
  · intro c _ hcb; rw [hg.2 c b hb hcb, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

end GeneralLinearForms.Proofs₂.ReductionMatrixSubgroups
