import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.ColumnsBlocksConjugation
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.OscillatoryIntegrals.ColumnMatrices

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.WhittakerColumnInduction₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {n : ℕ}

def IsLowerTriangular₂ (γ : GL (Fin n) ℝ) : Prop := ∀ a b : Fin n, a < b → γ.val a b = 0

theorem low_iff (p : ℕ) (γ : GL (Fin n) ℝ) : Low p γ ↔ IsUnipotentFromRow p γ ∧ IsLowerTriangular₂ γ := by
  constructor
  · intro h
    refine ⟨fun a b ha _ => h a b (Or.inr ha), fun a b hab => ?_⟩
    rw [h a b (Or.inl hab), if_neg (ne_of_lt hab)]
  · rintro ⟨hq, ht⟩ a b hab
    rcases hab with hab | hab
    · rw [ht a b hab, if_neg (ne_of_lt hab)]
    · by_cases hba : b ≤ a
      · exact hq a b hab hba
      · push Not at hba; rw [ht a b hba, if_neg (ne_of_lt hba)]

theorem lt_iff (γ : GL (Fin n) ℝ) : IsLowerTriangular₂ γ ↔ (γ.val).BlockTriangular OrderDual.toDual :=
  ⟨fun h _ _ hij => h _ _ (OrderDual.toDual_lt_toDual.mp hij),
   fun h _ _ hab => h (OrderDual.toDual_lt_toDual.mpr hab)⟩

theorem lt_mul (γ δ : GL (Fin n) ℝ) (h1 : IsLowerTriangular₂ γ) (h2 : IsLowerTriangular₂ δ) : IsLowerTriangular₂ (γ * δ) := by
  rw [lt_iff] at *; rw [Units.val_mul]; exact h1.mul h2

theorem lt_inv (γ : GL (Fin n) ℝ) (h : IsLowerTriangular₂ γ) : IsLowerTriangular₂ γ⁻¹ := by
  rw [lt_iff] at *
  letI := γ.invertible
  rw [Matrix.coe_units_inv]
  exact Matrix.blockTriangular_inv_of_blockTriangular h

theorem low_mul (hm : St_mat) (p : ℕ) (γ δ : GL (Fin n) ℝ) (h1 : Low p γ) (h2 : Low p δ) : Low p (γ * δ) := by
  rw [low_iff] at *
  exact ⟨((hm ℝ n).qs p).2.1 _ _ h1.1 h2.1, lt_mul _ _ h1.2 h2.2⟩

theorem low_inv (hm : St_mat) (p : ℕ) (γ : GL (Fin n) ℝ) (h : Low p γ) : Low p γ⁻¹ := by
  rw [low_iff] at *
  exact ⟨((hm ℝ n).qs p).2.2 _ h.1, lt_inv _ h.2⟩

theorem low_mono (p q : ℕ) (hpq : p ≤ q) (γ : GL (Fin n) ℝ) (h : Low p γ) : Low q γ := by
  intro a b hab
  rcases hab with hab | hab
  · exact h a b (Or.inl hab)
  · exact h a b (Or.inr (hpq.trans hab))

theorem low_one (p : ℕ) : Low p (1 : GL (Fin n) ℝ) := by
  intro a b _; rw [Units.val_one, one_apply]

def bk (l : ℕ) (h : l ≤ n) (γ : GL (Fin n) ℝ) : Matrix (Fin l) (Fin l) ℝ :=
  of fun i j => γ.val (Fin.castLE h i) (Fin.castLE h j)

theorem bk_mul_bk_of_isLowerTriangular (l : ℕ) (h : l ≤ n) (γ δ : GL (Fin n) ℝ) (hγ : IsLowerTriangular₂ γ) :
    bk l h γ * bk l h δ = bk l h (γ * δ) := by
  ext i j
  simp only [bk, mul_apply, of_apply, Units.val_mul]
  rw [GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation.sum_castLE h]
  intro c hc
  rw [hγ _ _ (by rw [Fin.lt_def]; simp; omega), zero_mul]

theorem exists_up_eq_and_val_eq_bk (hm : St_mat) (l : ℕ) (h : l ≤ n) (γ : GL (Fin n) ℝ) (hγ : Low l γ) :
    ∃ d : GL (Fin l) ℝ, up h d = γ ∧ d.val = bk l h γ := by
  have h1 := ((low_iff l γ).mp hγ).2
  have h2 := ((low_iff l γ⁻¹).mp (low_inv hm l γ hγ)).2
  have e1 : bk l h γ * bk l h γ⁻¹ = 1 := by
    rw [bk_mul_bk_of_isLowerTriangular l h _ _ h1, mul_inv_cancel]; ext i j; simp [bk, one_apply, Fin.ext_iff]
  have e2 : bk l h γ⁻¹ * bk l h γ = 1 := by
    rw [bk_mul_bk_of_isLowerTriangular l h _ _ h2, inv_mul_cancel]; ext i j; simp [bk, one_apply, Fin.ext_iff]
  refine ⟨⟨bk l h γ, bk l h γ⁻¹, e1, e2⟩, ?_, rfl⟩
  apply Units.ext
  ext i j
  rw [GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation.up_apply]
  split_ifs with e e'
  · rfl
  · subst e'
    have : ¬ i.val < l := fun hi => e ⟨hi, hi⟩
    have := hγ i i (Or.inr (by omega)); rw [this, if_pos rfl]
  · by_cases hi : i.val < l
    · have hj : ¬ j.val < l := fun hj => e ⟨hi, hj⟩
      have := hγ i j (Or.inl (by rw [Fin.lt_def]; omega)); rw [this, if_neg e']
    · have := hγ i j (Or.inr (by omega)); rw [this, if_neg e']

end
end GeneralLinearForms.GodementJacquet.WhittakerColumnInduction₂
