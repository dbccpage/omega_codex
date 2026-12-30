import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GodementJacquet.LocalTranslation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetMeasurability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem prodVec {R : Type} (F : R → ℝ) (x : Matrix (Fin n) (Fin n) R) : ∏ i, F (MatrixZetaIntegrals.vec x i) = ∏ p : Fin n × Fin n, F (x p.1 p.2) := by
  rw [← finProdFinEquiv.prod_comp]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [show p = (p.1, p.2) from rfl, vec_finProdFinEquiv]

theorem prodVecT {R : Type} (F : R → ℝ) (x : Matrix (Fin n) (Fin n) R) : ∏ i, F (MatrixZetaIntegrals.vec xᵀ i) = ∏ i, F (MatrixZetaIntegrals.vec x i) := by
  rw [prodVec, prodVec, ← (Equiv.prodComm (Fin n) (Fin n)).prod_comp]
  rfl

theorem contVal : Continuous fun y : G k n => (y.val : Matrix (Fin n) (Fin n) (Ad k)) := Units.continuous_val

theorem contVec : Continuous fun y : G k n => MatrixZetaIntegrals.vec y.val :=
  continuous_pi fun i => contVal.matrix_elem i.divNat i.modNat

theorem contVecT : Continuous fun y : G k n => MatrixZetaIntegrals.vec y.valᵀ :=
  continuous_pi fun i => contVal.matrix_elem i.modNat i.divNat

theorem measVecT [AdeleTopologyProperties k] : Measurable fun y : G k n => MatrixZetaIntegrals.vec y.valᵀ := contVecT.measurable

end GeneralLinearForms.Proofs₂.GodementJacquetMeasurability
