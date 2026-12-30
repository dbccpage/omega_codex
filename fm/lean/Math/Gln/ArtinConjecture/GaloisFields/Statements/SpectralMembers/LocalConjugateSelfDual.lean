import Gln.ArtinConjecture.GaloisFields.Statements.SpectralMembers.ComponentsAtRamifiedPlaces
import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.DensityFactor
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.LocalConjSelfDuality
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.Sp ArtinGalois.AutomorphicHeckeAnalysis.HasSobolevSmoothness

def LocalConjSelfDual : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (f : RamanujanSelberg.Form k) (w : RamanujanSelberg.Pl k)
  (σ τ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n) (σb σb' : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf w)) f.n),
  ArtinGalois.Aut.Polarised f → conjOf w ≠ w → ArtinGalois.Aut.Loc w f.φ σ → ArtinGalois.Aut.Loc (conjOf w) f.φ σb → σ.IsDual τ →
  ArtinGalois.AutomorphicHeckeAnalysis.DensityFactorLocalData.IsConjugateTransport σb' τ → LocalCorrespondence.Irr.Iso σb σb'

def ThLoc : Prop := ArtinGalois.SliceCentralCharacter.SysCen → ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.AutomorphicHeckeAnalysis.Sq.ThU →
  ArtinGalois.BaseChangeLemmaOfInputs.In → Tree → SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.FamCount →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
    ∀ (S : Sys T Tw n gc g κ O) t, TOk S t → ∀ i (J : ℕ) φ a,
      EigDec Tw.S (fun z => g.θ (S.Φ i 0) (z * t⁻¹)) J φ a → ∀ j,
      ∀ (Φs : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ)
        (Φi : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ),
      (∀ s, g.InAdelicSymmetricSpace s → S.Φf i 0 s = ∏ᶠ v, if h : (places k).split v then Φs v h (cpt (g.Qs v h).w s).val
        else Φi v h (cpt (g.Qi v h).w s).val) →
      ∀ v (h : (places k).split v), v ∈ (W0 T Tw n gc).S →
        ∀ (ω : (g.Qs v h).x.Kˣ →* ℂˣ) (E : SplitWhittakerFamily (g.Qs v h) (2 * n) (Φs v h)), (g.Qs v h).Test ω (Φs v h) →
          (∀ o, (E.τ₁ o).IsDual (E.τ₂ o)) →
          (∀ o, E.f o = 1 ∧ Φs v h = (g.Qs v h).SplitTestFunctionOfWhittaker (E.W₁ o) (E.W₂ o)) →
          ∀ o, ArtinGalois.Aut.Loc (g.Qs v h).w (φ j) (E.τ₁ o) ∧
            ∃ σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf (g.Qs v h).w)) (2 * n + 1),
              ArtinGalois.Aut.Loc (conjOf (g.Qs v h).w) (φ j) σb ∧ ArtinGalois.AutomorphicHeckeAnalysis.DensityFactorLocalData.IsConjugateTransport σb (E.τ₂ o)

def ThetaComponentIsoOfConjSelfDual : Prop := LocalConjSelfDual → ThLoc → ArtinGalois.AutomorphicHeckeAnalysis.ThetaLocalComponents.ThetaComponentIso

end ArtinGalois.AutomorphicHeckeAnalysis.LocalConjSelfDuality
