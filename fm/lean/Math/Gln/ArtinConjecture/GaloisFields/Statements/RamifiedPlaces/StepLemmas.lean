import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.Basic
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.BoundedStepLemmas
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par

def HasBoundedWeilImage {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) : Prop := ∃ C : ℝ, ∀ w i j, ‖V.ρ w i j‖ ≤ C

def BoundedImageNoMonodromy : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ) (V : LocalCorrespondence.WD x n), HasBoundedWeilImage V → V.N = 0

def StepBd : Prop := AllL fun _ _ r => AllExt fun F K _ _ _ _ _ => IsTotallyComplex F → IsGalois F K → (Module.finrank F K).Prime →
  ∀ (A : RamanujanSelberg.RealIsobaricSum F) (A' : RamanujanSelberg.RealIsobaricSum K) (φ : Fam F) (X : Fam K), IsSum A → IsSum A' →
  EqAtAlmostAllPlaces (isobaricSumDatum A') (res K (isobaricSumDatum A)) → OfSum r A φ → OfSum r A' X →
  ∀ w : RamanujanSelberg.Pl K, (HasBoundedWeilImage (φ.fin (w.under (𝓞 F))) ↔ HasBoundedWeilImage (X.fin w))

def StepCond : Prop := AllL fun _ ε r => AllExt fun F K _ _ _ _ _ => IsTotallyComplex F → IsGalois F K → (Module.finrank F K).Prime →
  ∀ (n : ℕ) (w : RamanujanSelberg.Pl K), ∃ C : ℕ, ∀ (A : RamanujanSelberg.RealIsobaricSum F) (A' : RamanujanSelberg.RealIsobaricSum K) (φ : Fam F) (X : Fam K), IsSum A → IsSum A' →
  EqAtAlmostAllPlaces (isobaricSumDatum A') (res K (isobaricSumDatum A)) → OfSum r A φ → OfSum r A' X → φ.n = n →
  ((ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (X.fin w) : ℤ) -
    (w.asIdeal.ramificationIdx (𝓞 F) : ℤ) * (ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (φ.fin (w.under (𝓞 F))) : ℤ)).natAbs ≤ C

def StepEx : Prop := AllExt fun F K _ _ _ _ _ => IsTotallyComplex F → IsGalois F K → (Module.finrank F K).Prime →
  ∀ A : RamanujanSelberg.RealIsobaricSum F, IsSum A → ∃ A' : RamanujanSelberg.RealIsobaricSum K, IsSum A' ∧ EqAtAlmostAllPlaces (isobaricSumDatum A') (res K (isobaricSumDatum A))

def TopSupp : Prop := ArtinGalois.RamifiedPlaceBounds.RamifiedBaseChangeInputs →
  ∀ (k k' L K : DworkFamily.St.Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : ArtinGalois.FieldTowers.Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : ArtinGalois.FieldTowers.Tower2 k), ArtinGalois.FieldTowers.BaseField' k →
  T.d < Tw.N → ∃ (K'' : DworkFamily.St.Fld) (hK : K ≤ K'') (_ : NumberField K''),
  (letI := ArtinGalois.alg hK; SolubleTowers.IsTower K K'') ∧ ∃ C : ℕ, ∀ M : ℕ, ∃ e₁ : ℕ, ∀ e ≥ e₁, ∀ t, ArtinGalois.InducedOftenGood.IsMemberWithWeakBaseChange hS Tw e t →
  ∀ SK : RamanujanSelberg.RealIsobaricSum K, (∀ i, Sph (SK.f i).φ) → ArtinGalois.EntirenessBoundedConductor.IsBC (hS.le1.trans hS.le2) t SK →
  letI := ArtinGalois.alg hK
  letI := ArtinGalois.alg ((hS.le1.trans hS.le2).trans hK)
  ∀ A'' : RamanujanSelberg.RealIsobaricSum K'', IsSum A'' → EqAtAlmostAllPlaces (isobaricSumDatum A'') (res K'' (isobaricSumDatum SK)) →
  ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ X : Fam K'', OfSum r A'' X →
  ∀ u : RamanujanSelberg.Pl K'', (u.under (𝓞 k) ∈ Tw.S ∨ u.under (𝓞 k) ∈ T.Sig) →
  HasBoundedWeilImage (X.fin u) ∧
  ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (X.fin u) ≤ (if u.under (𝓞 k) ∈ Tw.Sd then u.asIdeal.ramificationIdx (𝓞 k) * Tw.N * e else 0) + C ∧
  (u.under (𝓞 k) ∈ Tw.Sd → ∀ {ι : Type} [Fintype ι] (d : ι → ℕ) (U : ∀ i, LocalCorrespondence.WD (LocalCorrespondence.lf u) (d i))
    (s : ι → ℂ), LocalCorrespondence.WD.IsSum U s (X.fin u) → ∀ i, 0 < d i → M ≤ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (U i))

def LocBdJ : Prop := BoundedImageNoMonodromy → StepBd → StepEx → TopSupp → ArtinGalois.RamifiedPlaceBounds.LocBdW
def RamifiedConductorBoundOfSteps : Prop := StepCond → StepEx → TopSupp → ArtinGalois.RamifiedPlaceBounds.RamifiedConductorPartBound
def MemCondJ : Prop := ArtinGalois.BaseChangeIntermediate.VirtualStrongMultiplicityOne → StepCond → StepEx → TopSupp → ArtinGalois.RamifiedPlaceBounds.MemCondW
end ArtinGalois.BoundedStepLemmas
