import Gln.ArtinConjecture.GaloisFields.Statements.Slices.UniformOrderCentralCharacter
import Gln.ArtinConjecture.GaloisFields.Statements.AdelicMeasures.Unimodularity
import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.StandardConjugation
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.LocalSlicePieces
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers

def SlMin : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n j : ℕ), BaseField k → ∃ M₁ : ℝ, ∀ M₀ ≥ M₁, ∃ κ₀, ∀ κ ≥ κ₀,
  ∀ l (Φa : RamanujanSelberg.G k (2 * n + 1) → ℂ), Arch l κ Φa → ∀ M, M₀ < M → M < 2 * M₀ → ∀ Φf B (Lv : ℕ) y, 1 ≤ B →
    (∀ s s' : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → g.InAdelicSymmetricSpace s' → (∀ w, cpt w s = cpt w s') → Φf s = Φf s') →
    Size g Φf B Lv y → ∀ r ∈ Finset.Icc 1 n,
    ∀ t : ValuationSlice k, slice g _ r (Φa * Φf) M t ≠ 0 → (y r)⁻¹ ≤ t.Q

def SlLoc : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n j : ℕ), BaseField k → ∃ O' M₁ : ℝ, ∀ M₀ ≥ M₁, ∃ κ₀, ∀ κ ≥ κ₀,
  ∀ l (Φa : RamanujanSelberg.G k (2 * n + 1) → ℂ), Arch l κ Φa → ∀ M, M₀ < M → M < 2 * M₀ → ∃ C : ℝ, ∀ Φf B (Lv : ℕ) y, 1 ≤ B →
    (∀ s s' : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → g.InAdelicSymmetricSpace s' → (∀ w, cpt w s = cpt w s') → Φf s = Φf s') →
    Size g Φf B Lv y → ∀ r ∈ Finset.Icc 1 n,
    ∀ t : ValuationSlice k, slice g _ r (Φa * Φf) M t ≠ 0 → ∃ (L' : ℕ) (Sg : Finset (RamanujanSelberg.Pl k)), 0 < L' ∧
      (L' : ℝ) ≤ C * (Lv * max 1 t.Q) ^ O' ∧
      (g.Z r).Unr Sg ∧ (g.Z r).InPoincareClosure Sg ((g.Z r).P (slice g _ r (Φa * Φf) M t)) ∧ Lev L' ((g.Z r).P (slice g _ r (Φa * Φf) M t)) ∧
      (g.Z r).Sob j (C * B * (Lv * max 1 t.Q) ^ O' * t.Q ^ (-M)) ((g.Z r).P (slice g _ r (Φa * Φf) M t))

def SlCnt : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n j : ℕ), BaseField k → ∃ O' M₁ : ℝ, ∀ M₀ ≥ M₁, ∃ κ₀, ∀ κ ≥ κ₀,
  ∀ l (Φa : RamanujanSelberg.G k (2 * n + 1) → ℂ), Arch l κ Φa → ∀ M, M₀ < M → M < 2 * M₀ → ∃ C : ℝ, ∀ Φf B (Lv : ℕ) y, 1 ≤ B →
    (∀ s s' : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → g.InAdelicSymmetricSpace s' → (∀ w, cpt w s = cpt w s') → Φf s = Φf s') →
    Size g Φf B Lv y → ∀ r ∈ Finset.Icc 1 n,
    ∀ x ≥ (1 : ℝ), {t : ValuationSlice k | slice g _ r (Φa * Φf) M t ≠ 0 ∧ t.Q ≤ x}.Finite ∧
      ({t : ValuationSlice k | slice g _ r (Φa * Φf) M t ≠ 0 ∧ t.Q ≤ x}.ncard : ℝ) ≤ C * (Lv * x) ^ O'

def SlSum : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n j : ℕ), BaseField k → ∃ M₁ : ℝ, ∀ M₀ ≥ M₁, ∃ κ₀, ∀ κ ≥ κ₀,
  ∀ l (Φa : RamanujanSelberg.G k (2 * n + 1) → ℂ), Arch l κ Φa → ∀ M, M₀ < M → M < 2 * M₀ → ∀ Φf B (Lv : ℕ) y, 1 ≤ B →
    (∀ s s' : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → g.InAdelicSymmetricSpace s' → (∀ w, cpt w s = cpt w s') → Φf s = Φf s') →
    Size g Φf B Lv y → ∀ r ∈ Finset.Icc 1 n,
    HasSum (fun t : ValuationSlice k => (g.Z r).WhittakerCoefficientAt ((g.Z r).P (slice g _ r (Φa * Φf) M t)) 1) (GeometricRankTerm g _ r (Φa * Φf))

open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers

def SlUnr : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k), ∃ Sg : Finset (RamanujanSelberg.Pl k), ∀ r, (g.Z r).Unr Sg

def SlLvl : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n : ℕ), BaseField k → ∃ O' M₁ : ℝ, ∀ M₀ ≥ M₁, ∃ κ₀, ∀ κ ≥ κ₀,
  ∀ l (Φa : RamanujanSelberg.G k (2 * n + 1) → ℂ), Arch l κ Φa → ∀ M, M₀ < M → M < 2 * M₀ → ∀ j : ℕ, (j : ℝ) ≤ M → ∃ C : ℝ, ∀ Φf B (Lv : ℕ) y, 1 ≤ B →
    (∀ s s' : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → g.InAdelicSymmetricSpace s' → (∀ w, cpt w s = cpt w s') → Φf s = Φf s') →
    Size g Φf B Lv y → ∀ r ∈ Finset.Icc 1 n, ∀ t : ValuationSlice k, slice g _ r (Φa * Φf) M t ≠ 0 →
      ∃ (L' : ℕ) (Sg : Finset (RamanujanSelberg.Pl k)), 0 < L' ∧ (L' : ℝ) ≤ C * (Lv * max 1 t.Q) ^ O' ∧
        Lev L' (slice g _ r (Φa * Φf) M t) ∧
        ∀ v ∉ Sg, ∀ x ∈ RamanujanSelberg.KO v r, ∀ a, slice g _ r (Φa * Φf) M t (a * RamanujanSelberg.finitePlaceEmbedding v x) = slice g _ r (Φa * Φf) M t a

def SliceInL2Closure : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n : ℕ), BaseField k → ∃ M₁ : ℝ, ∀ M₀ ≥ M₁, ∃ κ₀, ∀ κ ≥ κ₀,
  ∀ l (Φa : RamanujanSelberg.G k (2 * n + 1) → ℂ), Arch l κ Φa → ∀ M, M₀ < M → M < 2 * M₀ → ∀ j : ℕ, (j : ℝ) ≤ M → ∃ C : ℝ, ∀ Φf B (Lv : ℕ) y, 1 ≤ B →
    (∀ s s' : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → g.InAdelicSymmetricSpace s' → (∀ w, cpt w s = cpt w s') → Φf s = Φf s') →
    Size g Φf B Lv y → ∀ r ∈ Finset.Icc 1 n, ∀ t : ValuationSlice k, slice g _ r (Φa * Φf) M t ≠ 0 →
      ∃ Sg : Finset (RamanujanSelberg.Pl k), Continuous ((g.Z r).P (slice g _ r (Φa * Φf) M t)) ∧
        MemLp ((g.Z r).P (slice g _ r (Φa * Φf) M t)) 2 ((g.Z r).μ.restrict (g.Z r).D) ∧
        ∀ e > (0 : ℝ), ∃ h : RamanujanSelberg.G k r → ℂ, Continuous h ∧ HasCompactSupport h ∧
          (∀ v ∉ Sg, ∀ x ∈ RamanujanSelberg.KO v r, ∀ a, h (a * RamanujanSelberg.finitePlaceEmbedding v x) = h a ∧ h (RamanujanSelberg.finitePlaceEmbedding v x * a) = h a) ∧
          eLpNorm ((g.Z r).P (slice g _ r (Φa * Φf) M t) - (g.Z r).P h) 2 ((g.Z r).μ.restrict (g.Z r).D) ≤ ENNReal.ofReal e

def SlDer : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n : ℕ), BaseField k → ∃ M₁ : ℝ, ∀ M₀ ≥ M₁, ∃ κ₀, ∀ κ ≥ κ₀,
  ∀ l (Φa : RamanujanSelberg.G k (2 * n + 1) → ℂ), Arch l κ Φa → ∀ M, M₀ < M → M < 2 * M₀ → ∀ j : ℕ, (j : ℝ) ≤ M → ∃ C : ℝ, ∀ Φf B (Lv : ℕ) y, 1 ≤ B →
    (∀ s s' : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → g.InAdelicSymmetricSpace s' → (∀ w, cpt w s = cpt w s') → Φf s = Φf s') →
    Size g Φf B Lv y → ∀ r ∈ Finset.Icc 1 n, ∀ t : ValuationSlice k, slice g _ r (Φa * Φf) M t ≠ 0 →
      ∀ d : List (LieAlgebraBasisIndex k r), d.length ≤ j → der d ((g.Z r).P (slice g _ r (Φa * Φf) M t)) =
          (g.Z r).P (der d (slice g _ r (Φa * Φf) M t)) ∧ Continuous (der d ((g.Z r).P (slice g _ r (Φa * Φf) M t))) ∧
        (d.length < j → ∀ (a : LieAlgebraBasisIndex k r) x, DifferentiableAt ℝ (fun s : ℝ =>
          der d ((g.Z r).P (slice g _ r (Φa * Φf) M t)) (x * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((s : ℂ) • a.X)).unit)) 0)

def SliceDerivativeL2Bound : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n : ℕ), BaseField k → ∃ O' M₁ : ℝ, ∀ M₀ ≥ M₁, ∃ κ₀, ∀ κ ≥ κ₀,
  ∀ l (Φa : RamanujanSelberg.G k (2 * n + 1) → ℂ), Arch l κ Φa → ∀ M, M₀ < M → M < 2 * M₀ → ∀ j : ℕ, (j : ℝ) ≤ M → ∃ C : ℝ, ∀ Φf B (Lv : ℕ) y, 1 ≤ B →
    (∀ s s' : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → g.InAdelicSymmetricSpace s' → (∀ w, cpt w s = cpt w s') → Φf s = Φf s') →
    Size g Φf B Lv y → ∀ r ∈ Finset.Icc 1 n, ∀ t : ValuationSlice k, slice g _ r (Φa * Φf) M t ≠ 0 →
      ∀ d : List (LieAlgebraBasisIndex k r), d.length ≤ j → eLpNorm ((g.Z r).P (der d (slice g _ r (Φa * Φf) M t))) 2
        ((g.Z r).μ.restrict (g.Z r).D) ≤ ENNReal.ofReal (C * B * (Lv * max 1 t.Q) ^ O' * t.Q ^ (-M))

def XSlDer : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → SlDer
def SliceDerivativeL2BoundOfUnimodular : Prop := ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → SliceDerivativeL2Bound
def XSlSum : Prop := ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → SlSum
def XSlInH : Prop := ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → SlDer → SliceDerivativeL2Bound → SlLvl → SliceInL2Closure
def J : Prop := SlDer → SliceDerivativeL2Bound → SlSum → SliceInL2Closure → ArtinGalois.AdelicMeasuresSpectralDensities.PsiLoc → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.BaseChangeLemmaOfInputs.KSlice
end ArtinGalois.AutomorphicHeckeAnalysis.LocalSlicePieces
