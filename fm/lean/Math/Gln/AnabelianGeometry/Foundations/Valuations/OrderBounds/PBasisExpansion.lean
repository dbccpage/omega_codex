import Gln.AnabelianGeometry.Foundations.Algebra.RamifiedWittVectors.Digits

noncomputable section

namespace PadicSections
namespace G
namespace RamifiedWittVectors

open PadicSections.G.OrderBoundAtPoint

def PBasisDiscreteValuationBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [CharP Ω p] (F : Subfield Ω) (y : Ω)
    (w : ValuationSubring Ω) (t₀ : Ω), IsPBasis₂ p F y → IsUniformiserOfSubfield F w t₀ →
    ∃ C : ℕ, ∀ (f : Ω) (c : Fin p → F) (m₀ m : ℤ), f ∈ F → f = ∑ i, ((c i : F) : Ω) ^ p * y ^ (i : ℕ) →
      ((c ⟨0, (Fact.out : p.Prime).pos⟩ : F) : Ω) ≠ 0 →
      w.valuation ((c ⟨0, (Fact.out : p.Prime).pos⟩ : F) : Ω) = w.valuation t₀ ^ m₀ →
      w.valuation f = w.valuation t₀ ^ m → m - C ≤ (p : ℤ) * m₀

end RamifiedWittVectors
end G
end PadicSections
