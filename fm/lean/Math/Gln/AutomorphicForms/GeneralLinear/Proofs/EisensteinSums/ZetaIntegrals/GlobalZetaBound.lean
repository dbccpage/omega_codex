import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.ZetaIntegral.Holomorphy
import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.MatrixPoissonSummation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.GlobalZetaContinuation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.Proofs₂.LocalZetaIntegrableProduct

theorem main : GeneralLinearForms.EisensteinSums.St_P1 → ArchimedeanModels.DualLaplaceIntegralsEntire → MatrixZetaIntegrals.St_mc → ReductionTheory.ReductionTheoryDef5 → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → LocalZetaFunction.St_mod → LocalZetaFunction.ModulusWithGivenComponent → LocalZetaFunction.LevelIffLocalLevel → AdelicAnalysis.AllIdeleLogNormProperties → GeneralLinearForms.EisensteinSums.GodementJacquetContinuationNonsingular := by
  intro hP hent hmc _ _ _ _ _ _ _ _ _ _ _ hln k _ _ _ n S M a φ χ Φ σ₀ hn vec hχ hΦc hΦs hz hint
  have hl := hln k
  have mc := hmc k n S M a φ hn vec
  obtain ⟨hc1, C₀, hc2⟩ := mc.bc
  have hlm : Measurable (lnd : G k n → ℝ) := (hl.cont.comp GeneralLinearGroup.continuous_det).measurable
  have hBc : Continuous fun y : G k n => TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y) := hc1.mul (GeneralLinearForms.Proofs₂.L_c69.chi_cont hχ)
  have hBb : ∀ y : G k n, ‖TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)‖ ≤ C₀ := fun y => by rw [norm_mul, hχ.abs, mul_one]; exact hc2 y
  have hBb' : ∀ y : G k n, ‖conj (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y))‖ ≤ C₀ := fun y => by rw [RCLike.norm_conj]; exact hBb y
  obtain ⟨Z, hZ1, hZ2, hZ3⟩ := hent (G k n) Measure.haar (fun y => Φ (MatrixZetaIntegrals.vec y.val) * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)))
    (fun y => ft Φ (MatrixZetaIntegrals.vec y.valᵀ) * conj (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y))) lnd n σ₀ hlm (Nat.cast_nonneg n)
    (fun σ hσ => ⟨int_mul (hint σ hσ).1 hBc hBb, int_mul (hint σ hσ).2 (continuous_conj.comp hBc) hBb'⟩)
    (fun ρ hρ ⟨σ, hσ, h1⟩ ⟨σ', hσ', h2⟩ => by
      have := hP k n S M a φ χ Φ ρ hn vec hχ hΦc hΦs hz hρ (int_dom hlm (hint σ hσ).1 (hρ.comp hlm) fun y => h1 _)
        (int_dom hlm (hint σ' hσ').2 ((hρ.comp hlm.neg).mul (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp hlm).const_mul (n : ℂ)))) fun y => by
          rw [norm_mul, Complex.norm_exp]
          refine le_trans (le_of_eq ?_) (h2 (lnd y))
          congr 2; simp)
      simpa using this)
  refine ⟨Z, ⟨hZ1, fun a b => ⟨_, fun s h1 h2 => hZ3 (max σ₀ (max |a| |b| + n)) (le_max_left _ _) s
    (le_trans (add_le_add_left (abs_le_max_abs_abs h1 h2) _) (le_max_right _ _))⟩⟩, fun w hw => ?_⟩
  have := hZ2 w hw
  simpa using this

end GeneralLinearForms.Proofs₂.GlobalZetaContinuation
