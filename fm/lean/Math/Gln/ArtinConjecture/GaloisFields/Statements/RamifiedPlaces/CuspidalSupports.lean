import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.ConductorRestrictionLower
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.TopFieldSupport

def CondResUp : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
  ∀ (k K'' : DworkFamily.St.Fld) [NumberField k] [NumberField K''] (h : k ≤ K''), letI := ArtinGalois.alg h
  ∀ (u : RamanujanSelberg.Pl K'') (j : LocalCorrespondence.Ext (LocalCorrespondence.lf (u.under (𝓞 k))) (LocalCorrespondence.lf u)), j.Over →
  ∃ C : ℕ, ∀ (n : ℕ) (V : LocalCorrespondence.WD (LocalCorrespondence.lf (u.under (𝓞 k))) n) (U : LocalCorrespondence.WD (LocalCorrespondence.lf u) n), V.N = 0 → U.N = 0 →
    ArtinGalois.SupportRestrictionCharacters.IsResS j V U → ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε U ≤ u.asIdeal.ramificationIdx (𝓞 k) * ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V + C

def TopField : Prop := ArtinGalois.RamifiedPlaceBounds.RamifiedBaseChangeInputs → ArtinGalois.SupportRestrictionCharacters.SupportRestrictsAtFinitePlaces → ArtinGalois.SupportRestrictionCharacters.Step2c → ArtinGalois.InertialTypeConductor.FiniteInertialTypesBoundedCond →
  ∀ (k k' L K : DworkFamily.St.Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : ArtinGalois.FieldTowers.Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : ArtinGalois.FieldTowers.Tower2 k), ArtinGalois.FieldTowers.BaseField' k →
  T.d < Tw.N → ∃ (K'' : DworkFamily.St.Fld) (hK : K ≤ K'') (_ : NumberField K''), (letI := ArtinGalois.alg hK; SolubleTowers.IsTower K K'') ∧
  letI := ArtinGalois.alg hK
  letI := ArtinGalois.alg ((hS.le1.trans hS.le2).trans hK)
  ∃ e₁ : ℕ, ∀ u : RamanujanSelberg.Pl K'', (u.under (𝓞 k) ∈ Tw.S ∨ u.under (𝓞 k) ∈ T.Sig) →
  ∃ j : LocalCorrespondence.Ext (LocalCorrespondence.lf (u.under (𝓞 k))) (LocalCorrespondence.lf u), j.Over ∧
  ∀ e ≥ e₁, ∀ t, ArtinGalois.InducedOftenGood.IsMemberWithWeakBaseChange hS Tw e t → ∀ f : RamanujanSelberg.Form k, Tw.Member e t f →
  ∀ SK : RamanujanSelberg.RealIsobaricSum K, (∀ i, ArtinGalois.Aut.Sph (SK.f i).φ) → ArtinGalois.EntirenessBoundedConductor.IsBC (hS.le1.trans hS.le2) t SK →
  ∀ A'' : RamanujanSelberg.RealIsobaricSum K'', ArtinGalois.Pair.IsSum A'' → ArtinGalois.Pair.EqAtAlmostAllPlaces (ArtinGalois.Pair.isobaricSumDatum A'') (ArtinGalois.Pair.res K'' (ArtinGalois.Pair.isobaricSumDatum SK)) →
  ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ X : ArtinGalois.Par.Fam K'', ArtinGalois.Par.OfSum r A'' X →
  ∃ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf (u.under (𝓞 k))) f.n, ArtinGalois.Aut.Loc (u.under (𝓞 k)) f.φ σ ∧
  ∃ h : X.n = f.n, ArtinGalois.SupportRestrictionCharacters.IsResS j (r _ f.n σ) (h ▸ X.fin u : LocalCorrespondence.WD (LocalCorrespondence.lf u) f.n) ∧ ArtinGalois.SupportRestrictionCharacters.IsSumOfCharacters (X.fin u)

def LocCons : Prop := ArtinGalois.RamifiedPlaceBounds.RamifiedBaseChangeInputs → ArtinGalois.InducedDatumApproximation.TemperedAtUnramifiedPlaces → ArtinGalois.InertialTypeConductor.CondResLow → CondResUp →
  ∀ (k k' L K : DworkFamily.St.Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : ArtinGalois.FieldTowers.Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : ArtinGalois.FieldTowers.Tower2 k), ArtinGalois.FieldTowers.BaseField' k →
  T.d < Tw.N → ∀ (K'' : DworkFamily.St.Fld) [NumberField K''] (h : k ≤ K''), letI := ArtinGalois.alg h
  ∀ u : RamanujanSelberg.Pl K'', (u.under (𝓞 k) ∈ Tw.S ∨ u.under (𝓞 k) ∈ T.Sig) →
  ∀ j : LocalCorrespondence.Ext (LocalCorrespondence.lf (u.under (𝓞 k))) (LocalCorrespondence.lf u), j.Over →
  ∃ C : ℕ, ∀ M : ℕ, ∃ e₁ : ℕ, ∀ e ≥ e₁, ∀ t, ∀ f : RamanujanSelberg.Form k, Tw.Member e t f →
  ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
  ∀ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf (u.under (𝓞 k))) f.n, ArtinGalois.Aut.Loc (u.under (𝓞 k)) f.φ σ →
  ∀ (m : ℕ) (U : LocalCorrespondence.WD (LocalCorrespondence.lf u) m) (hm : m = f.n), ArtinGalois.SupportRestrictionCharacters.IsResS j (r _ f.n σ) (hm ▸ U : LocalCorrespondence.WD (LocalCorrespondence.lf u) f.n) →
  ArtinGalois.SupportRestrictionCharacters.IsSumOfCharacters U →
  ArtinGalois.BoundedStepLemmas.HasBoundedWeilImage U ∧
  ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε U ≤ (if u.under (𝓞 k) ∈ Tw.Sd then u.asIdeal.ramificationIdx (𝓞 k) * Tw.N * e else 0) + C ∧
  (u.under (𝓞 k) ∈ Tw.Sd → ∀ {ι : Type} [Fintype ι] (d : ι → ℕ) (Us : ∀ i, LocalCorrespondence.WD (LocalCorrespondence.lf u) (d i))
    (s : ι → ℂ), LocalCorrespondence.WD.IsSum Us s U → ∀ i, 0 < d i → M ≤ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (Us i))

def TopSuppR3 : Prop := ArtinGalois.InducedDatumApproximation.TemperedAtUnramifiedPlaces → ArtinGalois.SupportRestrictionCharacters.SupportRestrictsAtFinitePlaces → ArtinGalois.SupportRestrictionCharacters.Step2c → ArtinGalois.InertialTypeConductor.FiniteInertialTypesBoundedCond → ArtinGalois.InertialTypeConductor.CondResLow →
  CondResUp → TopField → LocCons → ArtinGalois.BoundedStepLemmas.TopSupp
end ArtinGalois.TopFieldSupport
