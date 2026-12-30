import Gln.ArtinConjecture.GaloisFields.Statements.LocalParameters.GenericityFixedData
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.GammaParameterGeneric
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8

def ParGen6 : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.BaseChangeIntermediate.NearPar → TrMeas → ArtinGalois.AutomorphicHeckeAnalysis.ParameterGenericNonempty.FixDataNonempty → ArtinGalois.AutomorphicHeckeAnalysis.ParameterExponentBound.ExpPt → ArtinGalois.AutomorphicHeckeAnalysis.DensityFactorLocalData.TrEx → ∀ (k : Fld) [NumberField k] [IsCMField k] (k' L K : Fld) [NumberField K] [NumberField L]
    (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (r : ℕ) (c : Cf (base T) r) (t : Fin c.1 → ℝ) (S : RamanujanSelberg.RealIsobaricSum k),
  IsPt c t S → ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr → ∀ w : RamanujanSelberg.Pl k,
    (∀ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r, IsobaricHasFiniteParameter rr w S (rr (LocalCorrespondence.lf w) r σ) → σ.Generic ∧ HasExponentsBelowHalf σ ∧ ∃ ωP, σ.IsCentralCharacter ωP) ∧
    ∀ (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf w)) r) (σ₂ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r), IsobaricHasFiniteParameter rr (conjOf w) S (rr _ r σb) → IsConjugateTransport₂ σb σ₂ →
      σ₂.Generic ∧ HasExponentsBelowHalf σ₂ ∧ ∃ ω₂, σ₂.IsCentralCharacter ω₂
def GamPar4 : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicHeckeAnalysis.ParameterGenericNonempty.FixDataNonempty → ArtinGalois.AutomorphicHeckeAnalysis.DensityFactorLocalData.TrEx → TrMeas → ∀ (k : Fld) [NumberField k] [IsCMField k] (k' L K : Fld) [NumberField K] [NumberField L]
    (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (r : ℕ) (c : Cf (base T) r) (t : Fin c.1 → ℝ) (S S' : RamanujanSelberg.RealIsobaricSum k),
  IsPt c t S → IsPt c t S' → ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (a' : LocalCorrespondence.ArtinMapFamily) (ε' : LocalCorrespondence.EpsilonFactorFunction) (rr' : LocalCorrespondence.Rec),
    LocalCorrespondence.IsLocalLanglandsData a ε rr → LocalCorrespondence.IsLocalLanglandsData a' ε' rr' → ∀ w : RamanujanSelberg.Pl k,
    (∀ σ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r, IsobaricHasFiniteParameter rr w S (rr (LocalCorrespondence.lf w) r σ) → IsobaricHasFiniteParameter rr' w S' (rr' (LocalCorrespondence.lf w) r σ') →
      ∀ (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) (m : ℕ) (τ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) m) (s : ℂ), rankinSelbergGamma D τ σ s = rankinSelbergGamma D τ σ' s) ∧
    ∀ (σb σb' : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf w)) r) (σ₂ σ₂' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r),
      IsobaricHasFiniteParameter rr (conjOf w) S (rr _ r σb) → IsobaricHasFiniteParameter rr' (conjOf w) S' (rr' _ r σb') → IsConjugateTransport₂ σb σ₂ → IsConjugateTransport₂ σb' σ₂' →
      ∀ (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) (m : ℕ) (τ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) m) (s : ℂ), rankinSelbergGamma D τ σ₂ s = rankinSelbergGamma D τ σ₂' s
end ArtinGalois.AutomorphicHeckeAnalysis.GammaParameterGeneric
