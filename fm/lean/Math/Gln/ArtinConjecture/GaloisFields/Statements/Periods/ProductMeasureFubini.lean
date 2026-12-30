import Gln.ArtinConjecture.GaloisFields.Statements.Periods.LocalFactorization
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.ProductMeasureFubini
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.Lo ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation
local instance inst_measurableSpace_gl_adicCompletion {k : Fld} [NumberField k] (N : ℕ) (w : RamanujanSelberg.Pl k) :
    MeasurableSpace (GL (Fin N) (w.adicCompletion k)) := borel _
local instance inst_borelSpace_gl_adicCompletion {k : Fld} [NumberField k] (N : ℕ) (w : RamanujanSelberg.Pl k) : BorelSpace (GL (Fin N) (w.adicCompletion k)) := ⟨rfl⟩
local instance instMMat (N : ℕ) : MeasurableSpace (Matrix (Fin N) (Fin N) ℂ) := borel _

def productMeasureIntegralAbovePlace {k : Fld} [NumberField k] [IsCMField k] {N : ℕ} (μw : ∀ w : RamanujanSelberg.Pl k, Measure (GL (Fin N) (w.adicCompletion k)))
    (v : (places k).V) (f : RamanujanSelberg.G k N → ℂ) : ℂ :=
  if (places k).split v then ∫ p, f (RamanujanSelberg.finitePlaceEmbedding v.1 p.1 * RamanujanSelberg.finitePlaceEmbedding (conjOf v.1) p.2) ∂((μw v.1).prod (μw (conjOf v.1)))
  else ∫ a, f (RamanujanSelberg.finitePlaceEmbedding v.1 a) ∂μw v.1

def W2 : Prop := ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.AutomorphicHeckeAnalysis.Wl.WeilCut → ArtinGalois.AutomorphicHeckeAnalysis.Wl.FixIso → ArtinGalois.AutomorphicHeckeAnalysis.PiB.FinVolB → SysCen → ConjStd →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∀ d : UnfoldingMeasureData g (2 * n + 1), d.IsAdmissibleMeasureData →
  ∃ νH : Measure (RamanujanSelberg.G k (2 * n + 1)), IsHaarOnFixedTimesCentre g νH ∧ ∃ CW : ℂ, ∀ β, IsCutoffOnTestSupport S νH β →
  ∀ i (τ : ArtinGalois.PW.Mem Tw i) φ, IsVectorOfMember τ φ → IsKFiniteUnramifiedOff (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) φ →
    unfoldedIntegral d (S.Φ i 0) φ = CW * ∫ y, (β y : ℂ) * PeriodIntegrand S d i φ y ∂(g.Z (2 * n + 1)).μ

def GeneralLinearFubiniProduct : Prop := ArtinGalois.AutomorphicHeckeAnalysis.Wl.AdelicFubini → ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ),
  ∃ μw : ∀ w : RamanujanSelberg.Pl k, Measure (GL (Fin N) (w.adicCompletion k)), LocHaar μw ∧
  ∀ E : Finset (places k).V, ∃ (κ : ℂ) (μI : Measure (InfinitePlace k → Matrix (Fin N) (Fin N) ℂ)),
  ∀ (F : (InfinitePlace k → Matrix (Fin N) (Fin N) ℂ) → ℂ) (f : (places k).V → RamanujanSelberg.G k N → ℂ), (∀ v ∈ E, LocalAt v (f v)) →
    ∫ y, F (fun w => cI w y) * (∏ v ∈ E, f v y) * (IntegralOffPlacesIndicator E y : ℂ) ∂(g.Z N).μ =
      κ * (∫ m, F m ∂μI) * ∏ v ∈ E, productMeasureIntegralAbovePlace μw v (f v)

def Hilbert90CutoffProduct : Prop := ArtinGalois.AutomorphicHeckeAnalysis.Wl.FixIso → SysCen → ConjStd →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∀ νH : Measure (RamanujanSelberg.G k (2 * n + 1)), IsHaarOnFixedTimesCentre g νH →
  ∀ μw : ∀ w : RamanujanSelberg.Pl k, Measure (GL (Fin (2 * n + 1)) (w.adicCompletion k)), LocHaar μw →
  ∃ (βI : (InfinitePlace k → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) → ℝ)
    (βv : (places k).V → RamanujanSelberg.G k (2 * n + 1) → ℝ) (κv : (places k).V → ℂ),
    (∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, LocalAt v (βv v)) ∧
    IsCutoffOnTestSupport S νH (fun y => βI (fun w => cI w y) * (∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, βv v y) * IntegralOffPlacesIndicator (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) y) ∧
    ∀ i (τ : ArtinGalois.PW.Mem Tw i) Wf, InMod g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf → ∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S,
      productMeasureIntegralAbovePlace μw v (fun y => (βv v y : ℂ) * locΦ S i v (g.act 1 y) * conj (locPhi g v Wf (g.act 1 y))) =
        κv v * locInt g v (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φs (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φi Wf

end ArtinGalois.AutomorphicHeckeAnalysis.ProductMeasureFubini
