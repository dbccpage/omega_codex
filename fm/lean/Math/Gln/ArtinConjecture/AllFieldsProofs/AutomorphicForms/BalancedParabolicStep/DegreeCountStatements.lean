import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedEigensystems.PureWeightDefs
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11

def ArJ : Prop :=
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E], 0 < Fintype.card (AutomorphicRepresentationsGL.CP E) → ∀ a b : ℕ, 0 < a → 0 < b →
    AutomorphicCohomology.cohomologyBottomDegree E a + AutomorphicCohomology.lz E a + (AutomorphicCohomology.cohomologyBottomDegree E b + AutomorphicCohomology.lz E b) + Fintype.card (AutomorphicRepresentationsGL.CP E) * a * b + 1 =
      AutomorphicCohomology.cohomologyBottomDegree E (a + b) + AutomorphicCohomology.lz E (a + b)

def ConjugateEmbeddingCountSum : Prop :=
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [NumberField.IsTotallyComplex E] (a b : ℕ) (X Y : (E →+* ℂ) → Multiset ℤ) (w : ℤ),
    (∀ τ, (X τ).card = a) → (∀ τ, (Y τ).card = b) →
    (∀ τ, X (NumberField.ComplexEmbedding.conjugate τ) = (X τ).map fun u => w - u) →
    (∀ τ, Y (NumberField.ComplexEmbedding.conjugate τ) = (Y τ).map fun v => w - v) →
    (∀ τ, ∀ u ∈ X τ, ∀ v ∈ Y τ, u ≠ v) →
    ∑ τ : E →+* ℂ, Multiset.card (Multiset.filter (fun q : ℤ × ℤ => q.1 < q.2) (X τ ×ˢ Y τ)) =
      Fintype.card (AutomorphicRepresentationsGL.CP E) * a * b

end ArtinAllFieldsProofs.P3_11
