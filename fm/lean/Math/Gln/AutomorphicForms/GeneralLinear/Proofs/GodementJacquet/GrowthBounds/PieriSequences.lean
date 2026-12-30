import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.GrowthBounds.UniformiserPowers

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.SimpleRootNorms
open GeneralLinearForms.Proofs₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

theorem unif_ex {k : Type} [Field k] [NumberField k] (v : Pl k) : ∃ ϖ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have e := v.valuedAdicCompletion_eq_valuation' π
  have hne : (π : v.adicCompletion k) ≠ 0 := by
    intro h; rw [h, map_zero, hπ] at e; exact WithZero.exp_ne_zero e.symm
  exact ⟨Units.mk0 _ hne, by rw [Unif, Units.val_mk0, e, hπ]⟩

theorem norm_pieriSequence_le (huq : SymmetricFunctions.PieriFunctionUniqueness) {n c : ℕ} {Q : ℝ} {a : Multiset ℂ}
    (hc : ∀ s : (Fin n → ℤ) → ℂ, Pieri a s → s 0 = 1 → ∀ l, ‖s l‖ ≤ Q ^ (c * ∑ j, (l j).natAbs))
    (s : (Fin n → ℤ) → ℂ) (hP : Pieri a s) (l : Fin n → ℤ) : ‖s l‖ ≤ ‖s 0‖ * Q ^ (c * ∑ j, (l j).natAbs) := by
  by_cases h0 : s 0 = 0
  · rw [huq n a s hP h0]; simp
  · have h1 : ‖(s 0)⁻¹ * s l + 0 * s l‖ ≤ Q ^ (c * ∑ j, (l j).natAbs) :=
      hc _ (GeneralLinearForms.Proofs₂.MirabolicFactorization.pieri_lin hP hP (s 0)⁻¹ 0) (by
        show (s 0)⁻¹ * s 0 + 0 * s 0 = 1
        rw [zero_mul, add_zero, inv_mul_cancel₀ h0]) l
    rw [zero_mul, add_zero, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 h0)] at h1
    exact h1

end GeneralLinearForms.GodementJacquet.SimpleRootNorms
