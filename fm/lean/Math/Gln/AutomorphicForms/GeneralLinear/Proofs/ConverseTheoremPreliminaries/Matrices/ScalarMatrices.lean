import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Translates.CosetRepresentatives

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ScalarMatricesCentral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

theorem scalarMatrix_mul_comm₉ {A : Type} [CommRing A] {n : ℕ} (t : Aˣ) (g : GL (Fin n) A) : blockScalarDiagonal n t * g = g * blockScalarDiagonal n t := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul]
  ext a b
  simp [blockScalarDiagonal, diagonal_mul, mul_diagonal, mul_comm]

theorem embedding_scalarMatrix {A B : Type} [CommRing A] [CommRing B] (ι : A →ₙ+* B) (n : ℕ) (t : Aˣ) :
    ∃ z : Bˣ, emb ι (blockScalarDiagonal n t : GL (Fin n) A) = blockScalarDiagonal n z := by
  have key : ∀ a b : A, a * b = 1 → (1 + ι (a - 1)) * (1 + ι (b - 1)) = 1 := by
    intro a b hab
    have h0 : ι ((a - 1) + (b - 1) + (a - 1) * (b - 1)) = 0 := by
      rw [show (a - 1) + (b - 1) + (a - 1) * (b - 1) = a * b - 1 by ring, hab, sub_self, map_zero]
    rw [map_add, map_add, map_mul] at h0
    linear_combination h0
  refine ⟨⟨1 + ι (t - 1), 1 + ι (↑t⁻¹ - 1), key _ _ (by simp), key _ _ (by simp)⟩, ?_⟩
  apply Units.ext
  show (1 + ((blockScalarDiagonal n t : GL (Fin n) A).val - 1).map ι : Matrix (Fin n) (Fin n) B) = _
  ext a b
  by_cases h : a = b
  · subst h; simp [blockScalarDiagonal]
  · simp [blockScalarDiagonal, h]

end GeneralLinearForms.Proofs₂.ScalarMatricesCentral
