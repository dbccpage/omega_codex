import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.DistinctConstituents
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.FamilyConductorBounds
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.TwistedNonvanishingTowers₂ ArtinGalois.InducedOftenGood ArtinGalois.Par
def BaseChangeArchimedeanBounded : Prop := ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L] (hS : Setting k k' L K) (Tw : Tower2 k), BaseField' k → ∃ M : ℕ, ∃ e₁ : ℕ, ∀ e ≥ e₁, ∀ t, IsMemberWithWeakBaseChange hS Tw e t → ∀ SK : RamanujanSelberg.RealIsobaricSum K, ArtinGalois.EntirenessBoundedConductor.IsBC (hS.le1.trans hS.le2) t SK → ∀ j, ArtinGalois.Aut.Sph (SK.f j).φ → ∀ φ, ArtinGalois.Par.OfForm r (SK.f j) φ → ∀ w hw, ∀ c ∈ φ.co w hw, c.2 = 0 ∧ c.1.natAbs ≤ M
def LocalEntirenessOfArchimedeanBound : Prop := ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat → BaseChangeArchimedeanBounded → EntLocC
end ArtinGalois.FamilyConductorBounds
