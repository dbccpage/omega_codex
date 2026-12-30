import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.StepLemmas
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.SupportRestrictionCharacters
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par

def IsResS {x y : LocalCorrespondence.LF} {n : ℕ} (j : LocalCorrespondence.Ext x y) (V : LocalCorrespondence.WD x n) (U : LocalCorrespondence.WD y n) : Prop :=
  ∃ X : GL (Fin n) ℂ, ∀ w' w, j.Im w' w → U.ρ w' * X.val = X.val * V.ρ w

def IsSumOfCharacters {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) : Prop := ∃ χ : Fin n → (x.W →* ℂˣ),
  ∃ X : GL (Fin n) ℂ, ∀ w, V.ρ w * X.val = X.val * Matrix.diagonal fun a => ((χ a w : ℂˣ) : ℂ)

def SupportRestrictsAtFinitePlaces : Prop := ∀ (k K : DworkFamily.St.Fld) [NumberField k] [IsCMField k] [NumberField K] [IsCMField K] (h : k ≤ K),
  ArtinGalois.FieldTowers.BaseField' k → ArtinGalois.FieldTowers.BaseField' K → ∀ (τ : RamanujanSelberg.RealIsobaricSum k) (SK : RamanujanSelberg.RealIsobaricSum K), IsSum τ → IsSum SK →
  (letI := ArtinGalois.alg h; EqAtAlmostAllPlaces (isobaricSumDatum SK) (res K (isobaricSumDatum τ))) → ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
  letI := ArtinGalois.alg h
  ∀ (u : RamanujanSelberg.Pl K) (j : LocalCorrespondence.Ext (LocalCorrespondence.lf (u.under (𝓞 k))) (LocalCorrespondence.lf u)), j.Over → ∀ (m : ℕ) (V : LocalCorrespondence.WD (LocalCorrespondence.lf (u.under (𝓞 k))) m),
  IsobaricHasFiniteParameter r (u.under (𝓞 k)) τ V → ∃ V' : LocalCorrespondence.WD (LocalCorrespondence.lf u) m, IsResS j V V' ∧ IsobaricHasFiniteParameter r u SK V'

def Step2c : Prop := AllL fun _ _ r => AllExt fun F K _ _ _ _ _ => IsTotallyComplex F → IsGalois F K →
  (Module.finrank F K).Prime → ∀ (A : RamanujanSelberg.RealIsobaricSum F) (A' : RamanujanSelberg.RealIsobaricSum K), IsSum A → IsSum A' → EqAtAlmostAllPlaces (isobaricSumDatum A') (res K (isobaricSumDatum A)) →
  ∀ (w : RamanujanSelberg.Pl K) (j : LocalCorrespondence.Ext (LocalCorrespondence.lf (w.under (𝓞 F))) (LocalCorrespondence.lf w)), j.Over →
  ∀ (m : ℕ) (V : LocalCorrespondence.WD (LocalCorrespondence.lf (w.under (𝓞 F))) m), IsobaricHasFiniteParameter r (w.under (𝓞 F)) A V → IsSumOfCharacters V →
  ∃ V' : LocalCorrespondence.WD (LocalCorrespondence.lf w) m, IsResS j V V' ∧ IsobaricHasFiniteParameter r w A' V'

def TopSuppR : Prop := SupportRestrictsAtFinitePlaces → Step2c → ArtinGalois.BoundedStepLemmas.TopSupp
end ArtinGalois.SupportRestrictionCharacters
