import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreier.OddPrimes

noncomputable section

namespace PadicSections
namespace G

open Matrix

def StableLatticeExists₂ : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
    (S : Set (Matrix (Fin 2) (Fin 2) E)) (n : ℕ) (u : Fin n → Fin 2 → E),
    Submodule.span E (Set.range u) = ⊤ →
    (∀ A ∈ S, ∀ k, ∃ c : Fin n → ℤ_[l],
      A *ᵥ u k = ∑ j, ((algebraMap ℚ_[l] E).comp PadicInt.Coe.ringHom (c j)) • u j) →
    ∃ P : GeneralLinearGroup (Fin 2) E, ∀ A ∈ S, ∀ i j,
      IsPadicIntIntegral l ((((P⁻¹ : GeneralLinearGroup (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) * A *
        (P : Matrix (Fin 2) (Fin 2) E)) i j)

end G
end PadicSections
