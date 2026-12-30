import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.StandardConjugation
import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.UniformThetaBounds
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.Th
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter

def ArchReg : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ),
    ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ (l : (k →+* ℂ) → Multiset ℤ) (Φa : RamanujanSelberg.G k N → ℂ), Arch l κ Φa → ∀ m : List (LieAlgebraBasisIndex k N),
  ∃ C : ℝ, ∀ s : RamanujanSelberg.G k N, g.InAdelicSymmetricSpace s →
    Continuous (der m fun y => Φa (g.act s y)) ∧
    (∀ (a : LieAlgebraBasisIndex k N) (y : RamanujanSelberg.G k N), DifferentiableAt ℝ
      (fun t : ℝ => der m (fun y => Φa (g.act s y)) (y * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit)) 0) ∧
    ‖der m (fun y => Φa (g.act s y)) 1‖ ≤ C * ∏ w : InfinitePlace k, ArtinGalois.KA.entrywiseNorm (cI w s) ^ (-(κ : ℝ))

def CptBd : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ)
    (C : Set (RamanujanSelberg.G k N)), IsCompact C → ∃ (c : ℝ) (D : ℕ), 0 < c ∧ 0 < D ∧ ∀ y ∈ C, ∀ s : RamanujanSelberg.G k N,
  (∀ w : InfinitePlace k, c * ArtinGalois.KA.entrywiseNorm (cI w s) ≤ ArtinGalois.KA.entrywiseNorm (cI w (g.act s y))) ∧
  ∀ (L : ℕ) (z : (RamanujanSelberg.Ad k)ˣ), (∀ (w : RamanujanSelberg.Pl k) i j, Valued.v ((L : w.adicCompletion k) *
      (cpt w (RamanujanSelberg.blockScalarDiagonal N z * g.act s y)).val i j) ≤ 1) →
    ∀ (w : RamanujanSelberg.Pl k) i j, Valued.v (((L * D : ℕ) : w.adicCompletion k) * (cpt w (RamanujanSelberg.blockScalarDiagonal N z * s)).val i j) ≤ 1

def RepCnt : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ), ∃ κ₀ : ℕ,
  ∀ κ ≥ κ₀, ∀ L : ℕ, 0 < L → Summable fun s : g.RationalSymmetricSpaceModCenter N =>
    if ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧ ∀ (w : RamanujanSelberg.Pl k) i j,
        Valued.v ((L : w.adicCompletion k) * (cpt w (RamanujanSelberg.blockScalarDiagonal N z * s.out.1.1)).val i j) ≤ 1
    then ∏ w : InfinitePlace k, ArtinGalois.KA.entrywiseNorm (cI w s.out.1.1) ^ (-(κ : ℝ)) else 0

def LocCst : Prop := ∀ (k : Type) [Field k] [NumberField k] (N L : ℕ) (F : RamanujanSelberg.G k N → ℂ), 0 < L → Lev L F →
  (∀ y y' : RamanujanSelberg.G k N, (∀ i j, (y.val i j).2 = (y'.val i j).2) → F y = F y') → Continuous F
def XArchReg : Prop := ArchReg
def XCptBd : Prop := CptBd
def J : Prop := ArchReg → CptBd → ArtinGalois.AutomorphicHeckeAnalysis.Sq.UniformThetaOfStandardConjugation
end ArtinGalois.AutomorphicHeckeAnalysis.Th
