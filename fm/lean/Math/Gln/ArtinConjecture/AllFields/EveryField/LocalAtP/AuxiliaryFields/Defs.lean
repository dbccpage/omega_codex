import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.RealTowers
open ArtinSoluble ArtinAllFields.Gal Filter
open scoped Classical
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.AuxiliaryFields
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

structure Anti (D : Setting p) (F' : Subgroup (𝔾 p)) (Q : Set (Place p)) (γ : 𝔾 p → ℤ_[p]) : Prop where
  add : ∀ g ∈ F' ⊓ D.E.E, ∀ h ∈ F' ⊓ D.E.E, γ (g * h) = γ g + γ h
  cont : ContinuousOn γ (F' ⊓ D.E.E : Subgroup _)
  anti : ∀ g ∈ F' ⊓ D.E.E, γ (complexConjugation p * g * (complexConjugation p)⁻¹) = -γ g
  unr : ∀ w ∉ pPlaces p ∪ Q, ∀ g ∈ F' ⊓ D.E.E, g ∈ w.I → γ g = 0

structure Unr (D : Setting p) (F' : Subgroup (𝔾 p)) (M : ℕ) (χ : 𝔾 p → ZMod (p ^ M)) : Prop where
  add : ∀ g ∈ F' ⊓ D.E.E, ∀ h ∈ F' ⊓ D.E.E, χ (g * h) = χ g + χ h
  cont : IsLocallyConstant fun g : (F' ⊓ D.E.E : Subgroup (𝔾 p)) => χ g
  anti : ∀ g ∈ F' ⊓ D.E.E, χ (complexConjugation p * g * (complexConjugation p)⁻¹) = -χ g
  unr : ∀ w : Place p, ∀ g ∈ F' ⊓ D.E.E, g ∈ w.I → χ g = 0
  triv : ∀ w ∈ pPlaces p, ∀ g ∈ w.D ⊓ F', χ g = 0

def InertPrimeConditions (D : Setting p) (F' : Subgroup (𝔾 p)) (T : Finset ℕ) (w : Place p) : Prop :=
  w.IsFixed ∧ w.I ≤ D.E.E ∧ ¬ w.D ⊓ F' ≤ D.E.E ∧ (∀ g ∈ w.D ⊓ F', (p : ℤ_[p]) ∣ eps p g - 1) ∧ w ∉ above p T

end ArtinAllFields.EF.LocalAtP.AuxiliaryFields
