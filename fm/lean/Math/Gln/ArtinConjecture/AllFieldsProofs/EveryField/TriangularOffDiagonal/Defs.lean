import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamiliesDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TriangularFamilyFilling
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinAllFields.EF.RankInduction₂ (WildPrime)
variable {p : ℕ} [Fact p.Prime] {E₁ : ImagQuad p}

def FamilyH2Claim (F : ArtinAllFields.Fld E₁) (E : PField p) [FiniteDimensional ℚ_[p] E] : Prop :=
  ∀ (v : WildPrime F) (α β : Dec v.1 → PowerSeries (IntegerSubring₂ E)),
    (∀ g h, α (g * h) = α g * α h) → (∀ g h, β (g * h) = β g * β h) →
    IsCont (PowerSeries (IntegerSubring₂ E)) α → IsCont (PowerSeries (IntegerSubring₂ E)) β →
    (∀ g, ¬ IsUnit (α g - 1)) → (∀ g, ¬ IsUnit (β g - 1)) →
    ∀ (g₀ : Dec v.1) (u : IntegerSubring₂ E), (u : PadicAlgCl p) = toQ (F.ε g₀.1) →
    ∀ C : Dec v.1 × Dec v.1 → PowerSeries (IntegerSubring₂ E), IsCont (PowerSeries (IntegerSubring₂ E)) C →
      (∀ g h k, α g * C (h, k) - C (g * h, k) + C (g, h * k) - C (g, h) * β k = 0) →
      ∃ Y : Dec v.1 → PowerSeries (IntegerSubring₂ E), IsCont (PowerSeries (IntegerSubring₂ E)) Y ∧
        ∀ g h, (α g₀ - PowerSeries.C u * β g₀) * C (g, h) = α g * Y h - Y (g * h) + Y g * β h

end ArtinAllFieldsProofs.TriangularFamilyFilling
