import Gln.AnabelianGeometry.Foundations.Valuations.TameDetection.Resolvents

namespace PadicSections
namespace G

def ResolventDegreeBound : Prop :=
  ∀ (E A : Type) [Field E] [Field A] [Algebra E A] (r : ℕ) (a ζ : A),
    IsIntegral E a → IsIntegral E ζ → ∃ D : ℕ, ∀ (g : A ≃ₐ[E] A) (k : ℕ),
      IsIntegral E (EigenvalueResolvent g r a (ζ ^ k)) ∧ (minpoly E (EigenvalueResolvent g r a (ζ ^ k))).natDegree ≤ D

end G
end PadicSections
