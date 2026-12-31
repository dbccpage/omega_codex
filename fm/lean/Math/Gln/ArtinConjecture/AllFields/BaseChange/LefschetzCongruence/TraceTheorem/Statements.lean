import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.Defs
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.HomologyTheories.Defs
namespace ArtinAllFields.Tr
open CategoryTheory

variable (p : ℕ) [Fact p.Prime] (κ : Type) [Field κ]

def TraceOperator : Prop :=
  ∀ (h : HomologyTheory p) (ℓ : WittVector p κ →+ ℤ_[p]) (X : Space κˣ), FinDim X → FiniteCoh ((chains (teich p κ)).obj X) →
    ∀ (Γ : Type) [Group Γ] (ρ : Γ →* Aut X) (F : Aut X), (∀ γ, Commute (ρ γ) F) →
      ∃ Ξ, ∀ n (s : Cyc p n →* Γ), h.HasMark Ξ s (ℓ (lefschetzOnFixed (teich p κ) (ρ (s (.ofAdd 1))) F))

def TraceCongruence : Prop :=
  ∀ (n : ℕ) (X : Space κˣ), FinDim X → FiniteCoh ((chains (teich p κ)).obj X) →
    ∀ g t : Aut X, g ^ p ^ (n + 1) = 1 → (∀ i : ℕ, Commute t (g ^ i * t * (g ^ i)⁻¹)) →
      (p : WittVector p κ) ^ (n / 2) ∣ lefschetzOnFixed (teich p κ) g ((t * g) ^ p ^ (n + 1)) -
        WittVector.frobenius (lefschetzOnFixed (teich p κ) (g ^ p) (g * (t * g ^ p) ^ p ^ n))

end ArtinAllFields.Tr
