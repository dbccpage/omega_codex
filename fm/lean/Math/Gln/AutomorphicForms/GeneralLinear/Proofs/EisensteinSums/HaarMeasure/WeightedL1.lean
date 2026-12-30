import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.HaarMeasure.TranslationContinuity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.WeightedL1Norm
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem matrixSize_continuous : Continuous (nm (k := k) (n := n)) := by
  unfold nm
  exact (Units.continuous_val.norm).add ((Units.continuous_val.comp continuous_inv).norm)

theorem zero_le_matrixSize (x : GL (Fin n) (EE k)) : 0 ≤ nm x := add_nonneg (norm_nonneg _) (norm_nonneg _)

theorem matrixSize_mul_le₂ (x y : GL (Fin n) (EE k)) : nm (x * y) ≤ nm x * nm y := by
  unfold nm
  have h1 : ‖(x * y).val‖ ≤ ‖x.val‖ * ‖y.val‖ := by rw [Units.val_mul]; exact norm_mul_le _ _
  have h2 : ‖(x * y).inv‖ ≤ ‖y.inv‖ * ‖x.inv‖ := by
    have : (x * y).inv = y.inv * x.inv := rfl
    rw [this]; exact norm_mul_le _ _
  have a1 := norm_nonneg x.val
  have a2 := norm_nonneg y.val
  have a3 := norm_nonneg x.inv
  have a4 := norm_nonneg y.inv
  nlinarith [mul_nonneg a1 a4, mul_nonneg a3 a2]

theorem main : ArchimedeanHaarUnimodular → St_l1 := by
  intro _ k _ _ n r ν _
  have : LocallyCompactSpace (GL (Fin n) (EE k)) := Units.isOpenEmbedding_val.locallyCompactSpace
  have : FirstCountableTopology (GL (Fin n) (EE k)) := Units.isOpenEmbedding_val.isInducing.firstCountableTopology
  have hN : Continuous fun x : GL (Fin n) (EE k) => nm x ^ r := matrixSize_continuous.pow r
  have h0 : ∀ x : GL (Fin n) (EE k), 0 ≤ nm x ^ r := fun x => pow_nonneg (zero_le_matrixSize x) r
  have hm : ∀ x y : GL (Fin n) (EE k), nm (x * y) ^ r ≤ nm x ^ r * nm y ^ r := fun x y => by
    rw [← mul_pow]; exact pow_le_pow_left₀ (zero_le_matrixSize _) (matrixSize_mul_le₂ x y) r
  exact ⟨rho ν hN h0 hm, spec ν hN h0 hm, nrm ν hN h0 hm, cont ν hN h0 hm⟩

end GeneralLinearForms.Proofs₂.WeightedL1Norm
