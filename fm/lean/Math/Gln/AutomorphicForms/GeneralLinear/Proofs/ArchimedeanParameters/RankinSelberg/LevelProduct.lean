import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.FactoredVectors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

namespace GeneralLinearForms.Proofs₂.RankinSelbergLevelProduct
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

variable {k : Type} [Field k] [NumberField k]

theorem levelCondition_mul {S : Set (Pl k)} {M M' : (Ad k)ˣ} (h : IsModulus₂ S M) (h' : IsModulus₂ S M') : IsModulus₂ S (M * M') := by
  refine ⟨by rw [Units.val_mul, map_mul, h.1, h'.1, one_mul], fun v => ?_, fun v hv => ?_⟩
  · rw [Units.val_mul, map_mul, norm_mul]
    exact mul_le_one₀ (h.2.1 v) (norm_nonneg _) (h'.2.1 v)
  · rw [Units.val_mul, map_mul, norm_mul, h.2.2 v hv, h'.2.2 v hv, one_mul]

theorem lev_mul {n : ℕ} {S T : Set (Pl k)} {M M' : (Ad k)ˣ} {φ : G k n → ℂ} (h' : IsModulus₂ S M') (h : Lev T M φ) : Lev T (M * M') φ ∧ Lev T (M' * M) φ := by
  have key : ∀ v, ‖pv v (M * M').val‖ ≤ ‖pv v M.val‖ := fun v => by
    rw [Units.val_mul, map_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (h'.2.1 v)
  have a : Lev T (M * M') φ := fun y g hy => h y g ⟨hy.1, hy.2.1, fun v => ⟨(hy.2.2 v).1, fun a b => le_trans ((hy.2.2 v).2 a b) (key v)⟩⟩
  exact ⟨a, by rw [mul_comm]; exact a⟩

end GeneralLinearForms.Proofs₂.RankinSelbergLevelProduct
