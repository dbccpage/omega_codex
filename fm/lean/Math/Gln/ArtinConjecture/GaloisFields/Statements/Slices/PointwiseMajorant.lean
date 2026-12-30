import Gln.ArtinConjecture.GaloisFields.Statements.Slices.LocalSlicePieces
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.Sv
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers
def SliceArchWeight {k : Fld} [NumberField k] [IsCMField k] {r : ℕ} (K : ℝ) (a : RamanujanSelberg.G k r) : ℝ :=
  ∏ w : InfinitePlace k, (ArtinGalois.KA.entrywiseNorm (cI w a) + ArtinGalois.KA.entrywiseNorm (cI w a⁻¹)) ^ (-K)

def SliceBoundedDenominatorSet {k : Fld} [NumberField k] {r : ℕ} (R : ℕ) : Set (RamanujanSelberg.G k r) :=
  {a | ∀ (w : RamanujanSelberg.Pl k) (i j : Fin r), Valued.v ((R : w.adicCompletion k) * (cpt w a).val i j) ≤ 1 ∧
    Valued.v ((R : w.adicCompletion k) * (cpt w a⁻¹).val i j) ≤ 1}

def SliceThetaMajorant {k : Fld} [NumberField k] [IsCMField k] {r : ℕ} (Z : Fix k r) (K : ℝ) (R : ℕ) (x : RamanujanSelberg.G k r) : ENNReal :=
  ∫⁻ u in Z.DU, ∑' a : RationalGeneralLinear k r, ENNReal.ofReal (SliceArchWeight K (u.1⁻¹ * a.1 * x) *
    (if u.1⁻¹ * a.1 * x ∈ SliceBoundedDenominatorSet R then 1 else 0)) ∂Z.μU

def SliceThetaMajorantBound : Prop := ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ∀ (k : Fld) [NumberField k] [IsCMField k] (r : ℕ) (Z : Fix k r), 1 ≤ r →
  ∃ K₀ O : ℝ, ∀ K ≥ K₀, ∃ C : ℝ, ∀ R : ℕ, 0 < R →
    eLpNorm (SliceThetaMajorant Z K R) 2 (Z.μ.restrict Z.D) ≤ ENNReal.ofReal (C * (R : ℝ) ^ O)

def SliceSupportBound : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n : ℕ), BaseField k →
  ∃ O' M₁ : ℝ, ∀ M₀ ≥ M₁, ∃ κ₀, ∀ κ ≥ κ₀,
  ∀ l (Φa : RamanujanSelberg.G k (2 * n + 1) → ℂ), Arch l κ Φa → ∀ M, M₀ < M → M < 2 * M₀ → ∃ C : ℝ, ∀ Φf B (Lv : ℕ) y, 1 ≤ B →
    (∀ s s' : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → g.InAdelicSymmetricSpace s' → (∀ w, cpt w s = cpt w s') → Φf s = Φf s') →
    Size g Φf B Lv y → ∀ r ∈ Finset.Icc 1 n, ∀ t : ValuationSlice k, slice g _ r (Φa * Φf) M t ≠ 0 →
      ∃ R : ℕ, 0 < R ∧ (R : ℝ) ≤ C * (Lv * max 1 t.Q) ^ O' ∧
        ∀ a, slice g _ r (Φa * Φf) M t a ≠ 0 → a ∈ SliceBoundedDenominatorSet R

def SliceDecayBound : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n : ℕ), BaseField k → ∀ K : ℝ,
  ∃ O' M₁ : ℝ, ∀ M₀ ≥ M₁, ∃ κ₀, ∀ κ ≥ κ₀,
  ∀ l (Φa : RamanujanSelberg.G k (2 * n + 1) → ℂ), Arch l κ Φa → ∀ M, M₀ < M → M < 2 * M₀ → ∀ j : ℕ, (j : ℝ) ≤ M → ∃ C : ℝ, ∀ Φf B (Lv : ℕ) y, 1 ≤ B →
    (∀ s s' : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → g.InAdelicSymmetricSpace s' → (∀ w, cpt w s = cpt w s') → Φf s = Φf s') →
    Size g Φf B Lv y → ∀ r ∈ Finset.Icc 1 n, ∀ t : ValuationSlice k, slice g _ r (Φa * Φf) M t ≠ 0 →
      ∀ d : List (LieAlgebraBasisIndex k r), d.length ≤ j → ∀ a,
        ‖der d (slice g _ r (Φa * Φf) M t) a‖ ≤ C * B * (Lv * max 1 t.Q) ^ O' * t.Q ^ (-M) * SliceArchWeight K a

def SliceSupportBoundOfUnimodular : Prop := Unimod → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → SliceSupportBound
def SliceDecayBoundOfUnimodular : Prop := Unimod → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → SliceDecayBound
def J : Prop := SliceSupportBound → SliceDecayBound → ArtinGalois.AutomorphicHeckeAnalysis.LocalSlicePieces.SliceDerivativeL2BoundOfUnimodular
def SliceSumOfSupportDecay : Prop := SliceSupportBound → SliceDecayBound → ArtinGalois.AutomorphicHeckeAnalysis.LocalSlicePieces.SlCnt → ArtinGalois.AutomorphicHeckeAnalysis.LocalSlicePieces.SlMin → ArtinGalois.AutomorphicHeckeAnalysis.LocalSlicePieces.XSlSum
def SliceDerivativeOfSupportDecay : Prop := SliceSupportBound → SliceDecayBound → Unimod → ArtinGalois.AutomorphicHeckeAnalysis.LocalSlicePieces.XSlDer
def SliceInClosureOfSupportDecay : Prop := SliceSupportBound → SliceDecayBound → ArtinGalois.AutomorphicHeckeAnalysis.LocalSlicePieces.XSlInH
def SliceCountAndMinimum : Prop := ArtinGalois.AutomorphicHeckeAnalysis.LocalSlicePieces.SlCnt ∧ ArtinGalois.AutomorphicHeckeAnalysis.LocalSlicePieces.SlMin
end ArtinGalois.AutomorphicHeckeAnalysis.Sv
