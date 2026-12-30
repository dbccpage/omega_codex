import Gln.ArtinConjecture.GaloisFields.Statements.Slices.SliceDerivatives
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.SD
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers
def IntegrandPointwiseContinuous : Prop := ArtinGalois.AutomorphicHeckeAnalysis.Th.ArchReg → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd →
  ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n : ℕ), BaseField k →
  ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ (l : (k →+* ℂ) → Multiset ℤ) (Φa : RamanujanSelberg.G k (2 * n + 1) → ℂ), Arch l κ Φa →
  ∀ (M : ℝ) Φf B (Lv : ℕ) y, 1 ≤ B →
    (∀ s s' : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → g.InAdelicSymmetricSpace s' → (∀ w, cpt w s = cpt w s') → Φf s = Φf s') →
    Size g Φf B Lv y → ∀ r ∈ Finset.Icc 1 n, ∀ (t : ValuationSlice k) (d : List (LieAlgebraBasisIndex k r)) (b : SliceIntegrationDomain g (2 * n + 1) r),
      Continuous fun a => der d (fun a' => SliceIntegrand g (2 * n + 1) r (Φa * Φf) M t a' b) a

open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.SD in
def NeighbourhoodMajorantIntegral : Prop := ArtinGalois.AutomorphicHeckeAnalysis.Th.ArchReg → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd →
  ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n : ℕ), BaseField k →
  ∃ M₁ : ℝ, ∀ M₀ ≥ M₁, ∃ κ₀ : ℝ, ∀ κ ≥ κ₀, ∀ M, M₀ < M → M < 2 * M₀ → ∀ j : ℕ, (j : ℝ) ≤ M →
  ∀ Φf B (Lv : ℕ) y, 1 ≤ B →
    (∀ s s' : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → g.InAdelicSymmetricSpace s' → (∀ w, cpt w s = cpt w s') → Φf s = Φf s') →
    Size g Φf B Lv y → ∀ r ∈ Finset.Icc 1 n, ∀ (t : ValuationSlice k) (a : RamanujanSelberg.G k r),
      ∃ V ∈ 𝓝 a, ∃ Bd : SliceIntegrationDomain g (2 * n + 1) r → ℝ, Integrable Bd (meas g (2 * n + 1) r) ∧
        ∀ a' ∈ V, ∀ b, IntegrandDerivativeMajorant g (2 * n + 1) r Φf M κ j t a' b ≤ Bd b

def IntegrandDifferentiableContinuous : Prop := IntegrandPointwiseDifferentiable ∧ IntegrandPointwiseContinuous
def MajorantIntegralsOfFubini : Prop := ArtinGalois.AutomorphicHeckeAnalysis.Wl.AdelicFubini → MajorantIntegralBound ∧ NeighbourhoodMajorantIntegral
def SliceDerivativeOfContinuity : Prop := IntegrandPointwiseContinuous → NeighbourhoodMajorantIntegral → SliceDerivativeOfDomination
end ArtinGalois.AutomorphicHeckeAnalysis.SD
