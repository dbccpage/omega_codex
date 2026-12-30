import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.AdmissibleTranslations
import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.OrbitSum
import Gln.ArtinConjecture.GaloisFields.Statements.AdelicMeasures.Unimodularity
import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.StandardConjugation
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.Sq
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.Sp

def ThU : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → Tree → SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.FamCount →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
    ∀ (S : Sys T Tw n gc g κ O) i μ, IsSupportedOffS T Tw n gc μ →
      (∀ s : g.RationalSymmetricSpaceModCenter (2 * n + 1), Continuous fun y => S.Φ i μ (g.act s.out.1.1 y)) ∧
      ∀ (l : List (LieAlgebraBasisIndex k (2 * n + 1))) (C : Set (RamanujanSelberg.G k (2 * n + 1))), IsCompact C →
        ∃ u : g.RationalSymmetricSpaceModCenter (2 * n + 1) → ℝ, Summable u ∧
          ∀ s y, y ∈ C → ‖der l (fun y => S.Φ i μ (g.act s.out.1.1 y)) y‖ ≤ u s

set_option synthInstance.maxHeartbeats 400000 in
def ThetaCuspidality : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → Tree → SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.FamCount →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
    ∀ (S : Sys T Tw n gc g κ O) t, TOk S t → ∀ i,
      ∀ r, 0 < r → r < 2 * n + 1 → ∀ (μ : MeasureTheory.Measure (RamanujanSelberg.Blk (2 * n + 1) r → RamanujanSelberg.Ad k))
        [μ.IsAddHaarMeasure] (D : Set (RamanujanSelberg.Blk (2 * n + 1) r → RamanujanSelberg.Ad k)),
        MeasureTheory.IsAddFundamentalDomain
          (AddSubgroup.pi Set.univ fun _ : RamanujanSelberg.Blk (2 * n + 1) r => AdeleRing.principalSubgroup (𝓞 k) k) D μ →
        ∀ y, ∫ x in D, g.θ (S.Φ i 0) (RamanujanSelberg.uni x * y * t⁻¹) ∂μ = 0

def Bd : Prop := ThU → ThetaCuspidality → ArtinGalois.BaseChangeLemmaOfInputs.In → Tree → SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.FamCount →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
    ∀ (S : Sys T Tw n gc g κ O) t, TOk S t → ∀ i, ∃ C : ℝ, ∀ z, ‖g.θ (S.Φ i 0) (z * t⁻¹)‖ ≤ C

def ThetaHasInfinitesimalCharacter : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → Tree → SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.FamCount →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
    ∀ (S : Sys T Tw n gc g κ O) t, TOk S t → ∀ i, ∀ τ : k →+* ℂ, ∃ l, RamanujanSelberg.HasInfinitesimalCharacter τ (fun z => g.θ (S.Φ i 0) (z * t⁻¹)) l

def UniformThetaOfStandardConjugation : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ThU
def XBd : Prop := ArtinGalois.SliceCentralCharacter.SysCen → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → Bd
def InfinitesimalCharacterOfUniformTheta : Prop := ThU → ThetaHasInfinitesimalCharacter
def ThetaConvergenceOfInputs : Prop := ArtinGalois.SliceCentralCharacter.SysCen → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ArtinGalois.BaseChangeLemmaOfInputs.In → ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.FamCount → ThU →
  ArtinGalois.AutomorphicHeckeAnalysis.Sp.ThC ∧ ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces.Conv
def J : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ThU → Bd → ThetaHasInfinitesimalCharacter → ArtinGalois.AutomorphicHeckeAnalysis.Sp.J
def ThetaCuspidalOfInputs : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.SliceCentralCharacter.SysCen → ThU → Bd → ThetaHasInfinitesimalCharacter → ArtinGalois.AutomorphicHeckeAnalysis.Sp.ThetaTranslateAdmissible
end ArtinGalois.AutomorphicHeckeAnalysis.Sq
