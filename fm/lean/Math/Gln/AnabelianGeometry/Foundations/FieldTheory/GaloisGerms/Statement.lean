import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

variable {U : Ultrafilter ℕ} {Nb Om : ℕ → Type} [∀ i, Field (Nb i)] [∀ i, Field (Om i)]
  [∀ i, Algebra (Nb i) (Om i)]

def BoundedDegreeGerms (M : ∀ i, IntermediateField (Nb i) (Om i)) (dg : ∀ i, Om i → ℕ) : Set (UP U Om) :=
  {x | ∃ w : ∀ i, Om i, (∀ᶠ i in (U : Filter ℕ), w i ∈ M i) ∧
    (∃ C : ℕ, ∀ᶠ i in (U : Filter ℕ), dg i (w i) ≤ C) ∧ x = mk U w}

def GaloisGermHypotheses (M : ∀ i, IntermediateField (Nb i) (Om i)) (dg : ∀ i, Om i → ℕ) (d R : ℕ)
    (ys : ∀ i, Fin R → M i) (R0 F0 : Subfield (UP U Om)) : Prop :=
  (∀ᶠ i in (U : Filter ℕ), FiniteDimensional (Nb i) (M i) ∧ IsGalois (Nb i) (M i) ∧
    Module.finrank (Nb i) (M i) = d) ∧
  (∀ᶠ i in (U : Filter ℕ), ∀ (σ : M i ≃ₐ[Nb i] M i) (y : M i), dg i ((σ y : M i) : Om i) = dg i (y : Om i)) ∧
  (∃ C : ℕ, ∀ᶠ i in (U : Filter ℕ), ∀ t, dg i (ys i t : Om i) ≤ C) ∧
  (∀ᶠ i in (U : Filter ℕ), ∀ σ : M i ≃ₐ[Nb i] M i, (∀ t, σ (ys i t) = ys i t) → σ = 1) ∧
  (R0 : Set (UP U Om)) = BoundedDegreeGerms (U := U) M dg ∧
  (∀ x ∈ F0, ∃ w : ∀ i, Om i, (∀ᶠ i in (U : Filter ℕ), w i ∈ (⊥ : IntermediateField (Nb i) (Om i))) ∧
    x = mk U w) ∧
  (∀ w : ∀ i, Om i, (∀ᶠ i in (U : Filter ℕ), w i ∈ (⊥ : IntermediateField (Nb i) (Om i))) →
    mk U w ∈ R0 → mk U w ∈ F0)

def GermExtensionDegree : Prop :=
  ∀ (M : ∀ i, IntermediateField (Nb i) (Om i)) (dg : ∀ i, Om i → ℕ) (d R : ℕ)
    (ys : ∀ i, Fin R → M i) (R0 F0 : Subfield (UP U Om)) (hle : F0 ≤ R0),
    GaloisGermHypotheses (U := U) M dg d R ys R0 F0 →
      letI : Algebra F0 R0 := (Subfield.inclusion hle).toAlgebra
      Module.finrank F0 R0 = d

def GermExtensionGenerators : Prop :=
  ∀ (M : ∀ i, IntermediateField (Nb i) (Om i)) (dg : ∀ i, Om i → ℕ) (d R : ℕ)
    (ys : ∀ i, Fin R → M i) (R0 F0 : Subfield (UP U Om)),
    GaloisGermHypotheses (U := U) M dg d R ys R0 F0 →
      Subfield.closure ((F0 : Set (UP U Om)) ∪ Set.range fun t => mk U (fun i => (ys i t : Om i))) = R0

end UltralimitFunctionField
end G
end PadicSections
