import Mathlib

noncomputable section

open NumberField

namespace PadicSections
namespace G

def Nf0DfU : Prop :=
  ∀ (C : Type) [Field C] (L : Type) [Field L] [NumberField L] (ι : L →+* C) (Q : Ideal (𝓞 L)),
    Q ≠ ⊤ → ∃ u : ValuationSubring C, (∀ x : 𝓞 L, ι x ∈ u) ∧ ∀ x ∈ Q, u.valuation (ι x) < 1

def Nf0DfNorm : Prop :=
  ∀ (K M L : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Field L] [NumberField L]
    [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L] (Q : Ideal (𝓞 L)) (r : ℕ),
    Q.IsPrime → Q ≠ ⊥ → r.Prime → Ideal.absNorm (Q.under (𝓞 M)) = r →
      Ideal.absNorm (Q.under (𝓞 K)) = r

end G
end PadicSections
