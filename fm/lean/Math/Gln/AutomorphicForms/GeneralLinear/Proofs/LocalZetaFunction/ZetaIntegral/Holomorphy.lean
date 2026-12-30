import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ModuliAndShifts
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.AutomorphicModels
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.SphericalHeckeOperators
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.SameField.CharactersOfDeterminant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaIntegrableProduct
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals

theorem int_mul {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {A B E : X → ℂ} (h : Integrable (fun y => A y * E y) μ) (hc : Continuous B) {C : ℝ} (hb : ∀ y, ‖B y‖ ≤ C) :
    Integrable (fun y => A y * B y * E y) μ := by
  have : (fun y => A y * B y * E y) = fun y => B y * (A y * E y) := funext fun y => by ring
  rw [this]
  exact h.bdd_mul hc.aestronglyMeasurable (Eventually.of_forall hb)

theorem int_dom {X : Type} [MeasurableSpace X] {μ : Measure X} {A : X → ℂ} {l : X → ℝ} (hl : Measurable l) {σ : ℝ} (h : Integrable (fun y => A y * exp (σ * l y)) μ) {ρ : X → ℂ} (hρ : Measurable ρ)
    (hb : ∀ y, ‖ρ y‖ ≤ Real.exp (σ * l y)) : Integrable (fun y => A y * ρ y) μ := by
  have hE : Measurable fun y => exp (-(σ * l y) : ℂ) := Complex.measurable_exp.comp (((Complex.measurable_ofReal.comp hl).const_mul (σ : ℂ)).neg)
  have hA : AEStronglyMeasurable A μ := by
    have : A = fun y => A y * exp (σ * l y) * exp (-(σ * l y) : ℂ) := funext fun y => by
      rw [mul_assoc, ← Complex.exp_add]; simp
    rw [this]; exact h.aestronglyMeasurable.mul hE.aestronglyMeasurable
  refine h.mono (hA.mul hρ.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
  rw [norm_mul, norm_mul, Complex.norm_exp]
  refine mul_le_mul_of_nonneg_left ((hb y).trans (le_of_eq ?_)) (norm_nonneg _)
  congr 1; simp

theorem main : MatrixZetaIntegrals.St_P → DeepCharacters.St_ent → MatrixZetaIntegrals.St_mc → ReductionTheory.ReductionTheoryDef5 → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → LocalZetaFunction.St_mod → LocalZetaFunction.ModulusWithGivenComponent → LocalZetaFunction.LevelIffLocalLevel → AdelicAnalysis.AllIdeleLogNormProperties → LocalZetaFunction.GodementJacquetCoefficientIntegral := by
  intro hP hent hmc _ _ _ _ _ _ _ _ _ _ _ hln k _ _ _ n S M a φ χ Φ u σ₀ hn vec hχ hΦc hΦs hz hint
  have hl := hln k
  have mc := hmc k n S M a φ hn vec
  obtain ⟨hc1, C₀, hc2⟩ := mc.bc
  have hlm : Measurable (lnd : G k n → ℝ) := (hl.cont.comp GeneralLinearGroup.continuous_det).measurable
  have hBc : Continuous fun y : G k n => TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y) := hc1.mul (GeneralLinearForms.Proofs₂.L_c69.chi_cont hχ)
  have hBb : ∀ y : G k n, ‖TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)‖ ≤ C₀ := fun y => by rw [norm_mul, hχ.abs, mul_one]; exact hc2 y
  have hBb' : ∀ y : G k n, ‖conj (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y))‖ ≤ C₀ := fun y => by rw [RCLike.norm_conj]; exact hBb y
  obtain ⟨Z, hZ1, hZ2, -⟩ := hent (G k n) Measure.haar (fun y => Φ (MatrixZetaIntegrals.vec y.val) * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)))
    (fun y => ft Φ (MatrixZetaIntegrals.vec y.valᵀ) * conj (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y))) lnd n σ₀ hlm (Nat.cast_nonneg n)
    (fun σ hσ => ⟨int_mul (hint σ hσ).1 hBc hBb, int_mul (hint σ hσ).2 (continuous_conj.comp hBc) hBb'⟩)
    (fun ρ hρ ⟨σ, hσ, h1⟩ ⟨σ', hσ', h2⟩ => by
      have := hP k n S M a φ χ Φ u ρ hn vec hχ hΦc hΦs hz hρ (int_dom hlm (hint σ hσ).1 (hρ.comp hlm) fun y => h1 _)
        (int_dom hlm (hint σ' hσ').2 ((hρ.comp hlm.neg).mul (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp hlm).const_mul (n : ℂ)))) fun y => by
          rw [norm_mul, Complex.norm_exp]
          refine le_trans (le_of_eq ?_) (h2 (lnd y))
          congr 2; simp)
      simpa using this)
  refine ⟨Z, hZ1, fun w hw => ?_⟩
  have := hZ2 w hw
  simpa using this

end GeneralLinearForms.Proofs₂.LocalZetaIntegrableProduct
