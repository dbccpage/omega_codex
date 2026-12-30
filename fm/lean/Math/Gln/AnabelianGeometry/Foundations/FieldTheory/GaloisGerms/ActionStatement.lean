import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisGerms.Statement

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

variable {U : Ultrafilter ℕ} {Nb Om : ℕ → Type} [∀ i, Field (Nb i)] [∀ i, Field (Om i)]
  [∀ i, Algebra (Nb i) (Om i)]

def GermExtensionGeneratorsOfLe : Prop :=
  ∀ (M : ∀ i, IntermediateField (Nb i) (Om i)) (dg : ∀ i, Om i → ℕ) (d R : ℕ)
    (ys : ∀ i, Fin R → M i) (R0 F0 : Subfield (UP U Om)) (_hle : F0 ≤ R0),
    GaloisGermHypotheses (U := U) M dg d R ys R0 F0 →
      Subfield.closure ((F0 : Set (UP U Om)) ∪ Set.range fun t => mk U (fun i => (ys i t : Om i))) = R0

def GermExtensionGaloisAction : Prop :=
  ∀ (M : ∀ i, IntermediateField (Nb i) (Om i)) (dg : ∀ i, Om i → ℕ) (d R : ℕ)
    (ys : ∀ i, Fin R → M i) (R0 F0 : Subfield (UP U Om)) (hle : F0 ≤ R0),
    GaloisGermHypotheses (U := U) M dg d R ys R0 F0 →
      letI : Algebra F0 R0 := (Subfield.inclusion hle).toAlgebra
      ∃ (G : Type) (_ : Group G) (_ : Finite G) (e : ∀ i, G → (M i ≃ₐ[Nb i] M i))
        (r : G ≃* (R0 ≃ₐ[F0] R0)),
        Nat.card G = d ∧
        (∀ᶠ i in (U : Filter ℕ), Function.Bijective (e i) ∧ ∀ g h, e i (g * h) = e i g * e i h) ∧
        ∀ (g : G) (w : ∀ i, M i) (hw : mk U (fun i => (w i : Om i)) ∈ R0),
          ((r g ⟨_, hw⟩ : R0) : UP U Om) = mk U (fun i => ((e i g (w i) : M i) : Om i))

end UltralimitFunctionField
end G
end PadicSections
