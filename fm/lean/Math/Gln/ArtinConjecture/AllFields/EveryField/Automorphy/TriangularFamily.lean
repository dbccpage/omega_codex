import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.SolutionDefs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TriangularFamily.Main
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.LocalSecondCohomology.Family
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinSoluble ArtinSoluble.L Gal
open RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {E₁ : ImagQuad p} {F : Fld E₁} {n : ℕ} {E : PField p}

theorem exists_tri {ι : Type} [Finite ι] (v : ι → WildPrime F) (L : Dom E) (c : Bool → ∀ a, Dec (v a).1 → Mat n (PadicAlgCl p))
    (hc : ∀ t a, IsTriQ (c t a)) (hE : ∀ t a g i k, c t a g i k ∈ E) :
    ∃ (B : Dom E) (i : L →ₐ[IntegerSubring₂ E] B) (ρ : ∀ a, Dec (v a).1 → Mat n B), IsLocalHom i ∧ (∀ a, IsLift (ρ a) ∧ IsTri (ρ a)) ∧
      ∀ t (l : L.Pt), ∃ b : B.Pt, (∀ x, b.f (i x) = l.f x) ∧ ∀ a g, (ρ a g).map b.f = c t a g := by
  have := L.fd
  exact ArtinAllFieldsProofs.WeightedGradedCompletion.exists_triangular_family_of_familyH2 ArtinAllFieldsProofs.LocalSecondCohomologyAnnihilator.family_local_second_cohomology v L c hc hE

end ArtinAllFields.EF.EveryFieldAutomorphy
