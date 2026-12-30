import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.Statements

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

def LGood1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (te : kˣ →* ℂˣ) (N : ℕ),
    0 < N → ∃ t : k → ℂ, Good N t ∧ ∃ a : ℕ, 1 ≤ a ∧ ∀ x : k, x ^ N = 1 → teF te x = t x ^ a

def NewtonIdentitiesPosPowerSum : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∃ Q : MvPolynomial ℕ ℤ, ∀ s : Multiset ℂ,
    (s.map (· ^ a)).sum = MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => s.esymm i) Q

end GreenBrauerCharacters
end G
end PadicSections
