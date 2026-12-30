import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.InducedCharacter
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.RanksAndTraces
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.ArtinFamilyInduction
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open DworkFamily.St (Fld AbsGaloisRat)
def ArtinInductionCompatibility : Prop := ∀ (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K) (n : ℕ) (ρ : AbsGaloisRat → GL (Fin n) ℂ), letI := Top.alg h
  ∀ (A' : Fam K) (θ : Fam F), ArtinRep K ρ → OfArtin K ρ A' → Ind A' θ → ∃ ρ₀ : AbsGaloisRat → GL (Fin θ.n) ℂ, ArtinRep F ρ₀ ∧
    OfArtin F ρ₀ θ ∧ ((∀ y : Fin n → ℂ, (∀ g ∈ DworkFamily.St.Gal K, (ρ g).val.mulVec y = y) → y = 0) →
      ∀ y : Fin θ.n → ℂ, (∀ g ∈ DworkFamily.St.Gal F, (ρ₀ g).val.mulVec y = y) → y = 0) ∧
    ∀ (s : Finset AbsGaloisRat), (∀ t ∈ s, t ∈ DworkFamily.St.Gal F) → (∀ g ∈ DworkFamily.St.Gal F, ∃! t, t ∈ s ∧ t⁻¹ * g ∈ DworkFamily.St.Gal K) →
      ∀ g ∈ DworkFamily.St.Gal F, (ρ₀ g).val.trace = ∑ t ∈ s, open Classical in
        if t⁻¹ * g * t ∈ DworkFamily.St.Gal K then (ρ (t⁻¹ * g * t)).val.trace else 0
def ArtinInductionReduction : Prop := LocalCorrespondence.LLC → InducedFamilyCharacter.IndTr → FamilyRanksAndTraces.Ranks → EL.WDa → ArtinInductionCompatibility
end ArtinGalois.ArtinFamilyInduction
