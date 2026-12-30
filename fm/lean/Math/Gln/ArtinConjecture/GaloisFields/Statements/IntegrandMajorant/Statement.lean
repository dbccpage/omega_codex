import Gln.ArtinConjecture.GaloisFields.Statements.Slices.KernelContinuity
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.KernelIntegralBounds
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.SD

variable {k : Fld} [NumberField k] [IsCMField k]

def InfiniteComponentWeight (y : InfiniteAdeleRing k) : ℝ := ∏ w : InfinitePlace k, (1 + ‖y w‖) ^ (-3 : ℝ)

def HasBoundedDenominator (D : ℕ) (x : RamanujanSelberg.Ad k) : Prop := ∀ w : RamanujanSelberg.Pl k, Valued.v ((D : w.adicCompletion k) * x.2 w) ≤ 1

def ProductMajorant (g : GlobalChoices k) (N r D : ℕ) (b : SliceIntegrationDomain g N r) : ℝ :=
  (∏ i, InfiniteComponentWeight (b.1 i).1.1 * (if HasBoundedDenominator D (b.1 i).1 then 1 else 0)) * ∏ i, InfiniteComponentWeight (b.2 i).1 * (if HasBoundedDenominator D (b.2 i) then 1 else 0)

def abI {r : ℕ} (a : RamanujanSelberg.G k r) : ℝ := ∏ w : InfinitePlace k, ‖(cI w a).det‖ ^ 2

def SliceAbsEqArchimedeanAbs : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (r : ℕ) (t : ValuationSlice k) (a : RamanujanSelberg.G k r),
  cnd t a → ab a = t.Q⁻¹ * abI a

def MajorantArchimedeanFactor : Prop := ArtinGalois.AutomorphicHeckeAnalysis.Th.ArchReg → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd →
  ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n : ℕ), BaseField k → ∀ K : ℝ,
  ∃ M₁ : ℝ, ∀ M₀ ≥ M₁, ∃ κ₀ : ℝ, ∀ κ ≥ κ₀, ∀ M, M₀ < M → M < 2 * M₀ → ∀ j : ℕ, (j : ℝ) ≤ M → ∃ C : ℝ,
  ∀ r ∈ Finset.Icc 1 n, ∀ a : RamanujanSelberg.G k r, ∃ V ∈ 𝓝 a, (∀ (x : LieAlgebraBasisIndex k r) (s : ℝ), |s| ≤ 1 → eT a x s ∈ V) ∧
    ∀ a' ∈ V, ∀ b : SliceIntegrationDomain g (2 * n + 1) r,
      abI a' ^ ((((2 * n + 1 : ℕ) : ℝ) - r - 1) / 2 + M) * (1 + ArchimedeanRowSize g (2 * n + 1) r b) ^ j *
        (∏ w : InfinitePlace k, ArtinGalois.KA.entrywiseNorm (cI w (sP g (2 * n + 1) r a' b)) ^ (-κ)) ≤
      C * ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceArchWeight K a * ((∏ i, InfiniteComponentWeight (b.1 i).1.1) * ∏ i, InfiniteComponentWeight (b.2 i).1)

def MajorantFiniteFactor : Prop := ArtinGalois.AutomorphicHeckeAnalysis.Th.ArchReg → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd →
  ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n : ℕ), BaseField k →
  ∃ O C : ℝ, ∀ Φf B (Lv : ℕ) y, 1 ≤ B →
    (∀ s s' : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → g.InAdelicSymmetricSpace s' → (∀ w, cpt w s = cpt w s') → Φf s = Φf s') →
    Size g Φf B Lv y → ∀ r ∈ Finset.Icc 1 n, ∀ (t : ValuationSlice k) (a : RamanujanSelberg.G k r),
      ∃ V ∈ 𝓝 a, (∀ (x : LieAlgebraBasisIndex k r) (s : ℝ), |s| ≤ 1 → eT a x s ∈ V) ∧ ∃ D : ℕ, 0 < D ∧
        (D : ℝ) ≤ C * (Lv * max 1 t.Q) ^ O ∧
        ∀ a' ∈ V, ∀ b : SliceIntegrationDomain g (2 * n + 1) r, cnd t a' → Φf (sP g (2 * n + 1) r a' b) ≠ 0 →
          ‖Φf (sP g (2 * n + 1) r a' b)‖ ≤ B ∧ t.Q⁻¹ ≤ C * (Lv * max 1 t.Q) ^ O ∧
          (∀ i, HasBoundedDenominator D (b.1 i).1) ∧ ∀ i, HasBoundedDenominator D (b.2 i)

def ProductMajorantIntegrable₂ : Prop := ArtinGalois.AutomorphicHeckeAnalysis.Wl.AdelicFubini → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd →
  ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n : ℕ),
  ∃ C E : ℝ, ∀ r ∈ Finset.Icc 1 n, ∀ D : ℕ, 0 < D →
    Integrable (ProductMajorant g (2 * n + 1) r D) (meas g (2 * n + 1) r) ∧
    ∫ b, ProductMajorant g (2 * n + 1) r D b ∂(meas g (2 * n + 1) r) ≤ C * (D : ℝ) ^ E

end ArtinGalois.AutomorphicHeckeAnalysis.KernelIntegralBounds
