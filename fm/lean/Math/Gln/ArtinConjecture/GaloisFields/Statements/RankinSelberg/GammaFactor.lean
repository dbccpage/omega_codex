import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.ArchimedeanParameters
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.FamilyConductorBounds
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.TwistedNonvanishingTowers₂ ArtinGalois.InducedOftenGood ArtinGalois.Par
def InfGam : Prop := ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L] (hS : Setting k k' L K) (Tw : Tower2 k), BaseField' k → ∃ e₁, ∀ e ≥ e₁, ∀ t, IsMemberWithWeakBaseChange hS Tw e t → ∀ SK, ArtinGalois.EntirenessBoundedConductor.IsBC (hS.le1.trans hS.le2) t SK → ∀ j, ArtinGalois.Aut.Sph (SK.f j).φ → ∀ φ, OfForm r (SK.f j) φ → ∀ w hw, ∀ c ∈ φ.co w hw, ∃ τ, ∃ l ∈ Tw.l τ, c.2 + (c.1.natAbs : ℂ) / 2 = (l.natAbs : ℂ)
def ArchimedeanBoundOfGammaFactor : Prop := ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → InfGam → BaseChangeArchimedeanBounded
end ArtinGalois.FamilyConductorBounds
