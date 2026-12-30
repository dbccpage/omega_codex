import Gln.ArtinConjecture.GaloisFields.Statements.SpectralMembers.PeriodImpliesMember
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.ThetaLocalComponents
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.Sp ArtinGalois.AutomorphicHeckeAnalysis.HasSobolevSmoothness

def ThetaComponentIso : Prop := ArtinGalois.SliceCentralCharacter.SysCen → ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.AutomorphicHeckeAnalysis.Sq.ThU →
  ArtinGalois.BaseChangeLemmaOfInputs.In → Tree → SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.FamCount →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
    ∀ (S : Sys T Tw n gc g κ O) t, TOk S t → ∀ i (J : ℕ) φ a,
      EigDec Tw.S (fun z => g.θ (S.Φ i 0) (z * t⁻¹)) J φ a → ∀ j (hj : RamanujanSelberg.IsCuspForm (φ j)),
        ∀ t₀ ∈ Tw.Floor i.1, i.2.1 = {t' ∈ Tw.Floor i.1 | SameFam Tw i.1 t₀ t'} →
          ∀ (f₀ : RamanujanSelberg.Form k) (hf₀ : f₀.n = Tw.N) (hf : (form (2 * n + 1) (Nat.succ_pos _) (φ j) hj).n = Tw.N),
            Tw.Member i.1 t₀ f₀ → ∀ w ∈ Tw.S, ∃ σ σ', ArtinGalois.Aut.Loc w f₀.φ σ ∧
              ArtinGalois.Aut.Loc w (form (2 * n + 1) (Nat.succ_pos _) (φ j) hj).φ σ' ∧
              LocalCorrespondence.Irr.Iso (hf₀ ▸ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) Tw.N) (hf ▸ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) Tw.N)

def ThetaComponentSmooth : Prop := ArtinGalois.SliceCentralCharacter.SysCen → ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.AutomorphicHeckeAnalysis.Sq.ThU →
  ArtinGalois.BaseChangeLemmaOfInputs.In → Tree → SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.FamCount →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
    ∀ (S : Sys T Tw n gc g κ O) t, TOk S t → ∀ i (J : ℕ) φ a,
      EigDec Tw.S (fun z => g.θ (S.Φ i 0) (z * t⁻¹)) J φ a → ∀ j, ∀ w ∈ Tw.S,
        IsOpen {x : GL (Fin (2 * n + 1)) (w.adicCompletion k) | ∀ y, φ j (y * RamanujanSelberg.finitePlaceEmbedding w x) = φ j y}

end ArtinGalois.AutomorphicHeckeAnalysis.ThetaLocalComponents
