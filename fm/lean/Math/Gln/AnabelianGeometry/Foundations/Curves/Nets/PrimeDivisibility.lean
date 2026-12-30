import Mathlib

namespace PadicSections
namespace G

variable (k : Type) [Field k]

def PrimeDvdOfVanishingOff : Prop := ∀ (σ : Type) [Fintype σ] (La de h : MvPolynomial σ k), Irreducible La →
  ¬ La ∣ de → (∀ v : σ → k, MvPolynomial.eval v La = 0 → MvPolynomial.eval v de ≠ 0 →
    MvPolynomial.eval v h = 0) → La ∣ h

end G
end PadicSections
