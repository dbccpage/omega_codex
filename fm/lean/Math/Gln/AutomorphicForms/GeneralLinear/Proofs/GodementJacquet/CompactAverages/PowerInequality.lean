import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.CompactAverages.Weight

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.GindikinKarpelevichIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K}
  {Kp : ∀ n, Subgroup (GL (Fin n) K)} {Ts : ∀ n, Set (Mx n K → ℂ)} {n : ℕ}

theorem ennreal_rpow_neg_le_of_le_mul (a : ℝ) (p w F : ℝ≥0∞) (hw : w ≠ ⊤) (hF0 : F ≠ 0) (hF : F ≠ ⊤) (ha : 0 ≤ a) (h : p ≤ F * w) :
    w ^ (-a) ≤ F ^ a * p ^ (-a) := by
  have h1 : (F * w) ^ (-a) ≤ p ^ (-a) := by
    rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow h ha)
  rw [ENNReal.mul_rpow_of_ne_top hF hw] at h1
  calc w ^ (-a) = F ^ a * (F ^ (-a) * w ^ (-a)) := by
        rw [← mul_assoc, ← ENNReal.rpow_add _ _ hF0 hF, add_neg_cancel, ENNReal.rpow_zero, one_mul]
    _ ≤ _ := by gcongr

end GeneralLinearForms.GodementJacquet.GindikinKarpelevichIntegral
