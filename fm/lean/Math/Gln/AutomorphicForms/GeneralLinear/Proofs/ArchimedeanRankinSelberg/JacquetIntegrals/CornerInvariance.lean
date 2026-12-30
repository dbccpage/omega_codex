import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.TorusBoundsConcatenation

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetIntegralFunctional
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

variable {i l : ℕ}

example : OpensMeasurableSpace (GL (Fin i) ℝ) := inferInstance

lemma blockDiag_mul_blockDiag₃ (a c : GL (Fin i) ℝ) (b d : GL (Fin l) ℝ) : bl a b * bl c d = bl (a * c) (b * d) := by
  ext1; simp [bl, fromBlocks_multiply]

lemma lo_add (a b : Fin l → Fin i → ℝ) : lo a * lo b = lo (a + b) := by
  ext1; simp [lo, fromBlocks_multiply]

def tw (y₁ : GL (Fin i) ℝ) (y₂ : GL (Fin l) ℝ) (v : Fin l → Fin i → ℝ) : Fin l → Fin i → ℝ := of.symm (y₂⁻¹.val * (of v * y₁.val))

lemma lowerBlock_mul_blockDiag (y₁ : GL (Fin i) ℝ) (y₂ : GL (Fin l) ℝ) (v : Fin l → Fin i → ℝ) : lo v * bl y₁ y₂ = bl y₁ y₂ * lo (tw y₁ y₂ v) := by
  ext1
  have : y₂.val * (y₂⁻¹.val * (of v * y₁.val)) = of v * y₁.val := by rw [← Matrix.mul_assoc, ← Units.val_mul]; simp
  simp [lo, bl, tw, fromBlocks_multiply, this]

lemma lo_cont : Continuous (lo : (Fin l → Fin i → ℝ) → GL (Fin (i + l)) ℝ) := by
  rw [Units.continuous_iff]
  constructor
  · show Continuous fun v : Fin l → Fin i → ℝ => reindex finSumFinEquiv finSumFinEquiv (fromBlocks (1 : Matrix (Fin i) (Fin i) ℝ) 0 (of v) 1)
    exact (Continuous.matrix_fromBlocks continuous_const continuous_const continuous_id continuous_const).matrix_reindex _ _
  · show Continuous fun v : Fin l → Fin i → ℝ => reindex finSumFinEquiv finSumFinEquiv (fromBlocks (1 : Matrix (Fin i) (Fin i) ℝ) 0 (-of v) 1)
    exact (Continuous.matrix_fromBlocks continuous_const continuous_const (continuous_id.neg) continuous_const).matrix_reindex _ _

lemma corner_add₂ (a b : Fin l → Fin i → ℝ) : lowerLeftEntry (a + b) = lowerLeftEntry a + lowerLeftEntry b := by
  unfold lowerLeftEntry
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> simp

lemma cornerEntry_mul_unipotent (y₁ : GL (Fin i) ℝ) (h : Uni y₁) (v : Fin l → Fin i → ℝ) : lowerLeftEntry (of.symm (of v * y₁.val) : Fin l → Fin i → ℝ) = lowerLeftEntry v := by
  unfold lowerLeftEntry
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  split_ifs with c
  · show (of v * y₁.val) p q = v p q
    rw [Matrix.mul_apply, Finset.sum_eq_single q]
    · rw [h q q le_rfl, if_pos rfl, mul_one]; rfl
    · intro k _ hk
      rw [h k q (by rw [Fin.le_def, c.2]; omega), if_neg hk, mul_zero]
    · simp
  · rfl

lemma cornerEntry_unipotent_mul (y₂ : GL (Fin l) ℝ) (h : Uni y₂) (v : Fin l → Fin i → ℝ) : lowerLeftEntry (of.symm (y₂.val * of v) : Fin l → Fin i → ℝ) = lowerLeftEntry v := by
  unfold lowerLeftEntry
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  split_ifs with c
  · show (y₂.val * of v) p q = v p q
    rw [Matrix.mul_apply, Finset.sum_eq_single p]
    · rw [h p p le_rfl, if_pos rfl, one_mul]; rfl
    · intro k _ hk
      rw [h p k (by rw [Fin.le_def]; have := k.2; omega), if_neg (Ne.symm hk), zero_mul]
    · simp
  · rfl

lemma corner_tw_of_unipotent (y₁ : GL (Fin i) ℝ) (y₂ : GL (Fin l) ℝ) (h1 : Uni y₁) (h2 : Uni y₂) (v : Fin l → Fin i → ℝ) : lowerLeftEntry (tw y₁ y₂ v) = lowerLeftEntry v := by
  rw [← cornerEntry_unipotent_mul y₂ h2 (tw y₁ y₂ v), ← cornerEntry_mul_unipotent y₁ h1 v]
  congr 1
  have : y₂.val * (y₂⁻¹.val * (of v * y₁.val)) = of v * y₁.val := by rw [← Matrix.mul_assoc, ← Units.val_mul]; simp
  simp [tw, this]

end GeneralLinearForms.Proofs₂.JacquetIntegralFunctional
