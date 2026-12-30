import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.LocalDataOfSums
set_option autoImplicit false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.SmallParameterRegular
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces

def RegSmall : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ) (U : LocalCorrespondence.WD x n), ArtinGalois.Par.SmallF U → WeilDeligneDictionary.Regular U

def DataX3 : Prop := RegSmall → (∃ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr) ∧
  (ArtinGalois.AutomorphicAnalyticInputs.Tree → WeilDeligneDictionary.Checks → ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (v : (places k).V) (r' : ℕ) (St : RamanujanSelberg.RealIsobaricSum k)
    (Sg : Finset (RamanujanSelberg.Pl k)) (x : ArtinGalois.Pair.Dat k), IsDatumOfIsobaricSum Sg (r' + 1) St x →
  ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr →
    (∀ h : (places k).split v, ∃ (σ₁ σ₂ : LocalCorrespondence.Irr (g.Qs v h).x (r' + 1))
      (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf (g.Qs v h).w)) (r' + 1)) (ω₁ ω₂ : (g.Qs v h).x.Kˣ →* ℂˣ),
      IsobaricHasFiniteParameter rr (g.Qs v h).w St (rr (g.Qs v h).x (r' + 1) σ₁) ∧
      IsobaricHasFiniteParameter rr (conjOf (g.Qs v h).w) St (rr _ (r' + 1) σb) ∧ IsConjugateTransport₂ σb σ₂ ∧
      σ₁.Generic ∧ σb.Generic ∧ σ₂.Generic ∧ HasExponentsBelowHalf σ₁ ∧ HasExponentsBelowHalf σ₂ ∧ σ₁.IsCentralCharacter ω₁ ∧ σ₂.IsCentralCharacter ω₂) ∧
    (∀ h : ¬ (places k).split v, ∃ (lam : ℂ) (σ' : LocalCorrespondence.Irr (g.Qi v h).x (r' + 1)) (ωP : (g.Qi v h).x.Kˣ →* ℂˣ),
      (g.Qi v h).Lam ε lam ∧ lam ≠ 0 ∧ IsobaricHasFiniteParameter rr (g.Qi v h).w St (rr (g.Qi v h).x (r' + 1) σ') ∧
      σ'.Generic ∧ HasExponentsBelowHalf σ' ∧ σ'.IsCentralCharacter ωP))
end ArtinGalois.AutomorphicHeckeAnalysis.SmallParameterRegular
