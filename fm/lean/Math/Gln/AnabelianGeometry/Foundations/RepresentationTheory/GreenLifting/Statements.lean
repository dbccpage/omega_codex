import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.Defs

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

open Matrix Polynomial

def VirtualCharactersFormRing : Prop :=
  ∀ (G : Type) [Group G], IsVirtualCharacter₂ (fun _ : G => (1 : ℂ)) ∧
    (∀ φ ψ : G → ℂ, IsVirtualCharacter₂ φ → IsVirtualCharacter₂ ψ → IsVirtualCharacter₂ (φ + ψ) ∧ IsVirtualCharacter₂ (φ * ψ)) ∧
    (∀ φ : G → ℂ, IsVirtualCharacter₂ φ → IsVirtualCharacter₂ (-φ))

def InductionPreservesVirtualCharacters : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G) (φ : H → ℂ), IsVirtualCharacter₂ φ → IsVirtualCharacter₂ (inducedClassFunction₂ H φ)

def FrobeniusInductionFormula : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G) (θ : G → ℂ) (φ : H → ℂ),
    (∀ x g : G, θ (x * g * x⁻¹) = θ g) →
    ∀ g, inducedClassFunction₂ H (fun h => θ h * φ h) g = θ g * inducedClassFunction₂ H φ g

def BrauerInductionNilpotent : Prop :=
  ∀ (G : Type) [Group G] [Finite G], ∃ (n : ℕ) (E : Fin n → Subgroup G) (φ : (i : Fin n) → E i → ℂ),
    (∀ i, Group.IsNilpotent (E i)) ∧ (∀ i, IsVirtualCharacter₂ (φ i)) ∧ ∀ g, ∑ i, inducedClassFunction₂ (E i) (φ i) g = 1

def LClass : Prop :=
  ∀ (k : Type) [Field k] (G : Type) [Group G] (m : ℕ) (t : k → ℂ)
    (U : G →* Matrix.GeneralLinearGroup (Fin m) k) (x g : G), tf t U (x * g * x⁻¹) = tf t U g

def LRootPow : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (G : Type) [Group G] [Finite G] (m : ℕ)
    (U : G →* Matrix.GeneralLinearGroup (Fin m) k) (g : G) (x : k),
    x ∈ ((U g).1 : Matrix (Fin m) (Fin m) k).charpoly.roots → x ^ Nat.card G = 1

def L1 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (G : Type) [Group G] [Finite G] (m : ℕ) (t : k → ℂ)
    (U : G →* Matrix.GeneralLinearGroup (Fin m) k), Good (Nat.card G) t → m ≤ 1 → IsVirtualCharacter₂ (tf t U)

def LpRed : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
    (G : Type) [Group G] [Finite G] [Group.IsNilpotent G] (m : ℕ) (t : k → ℂ)
    (U : G →* Matrix.GeneralLinearGroup (Fin m) k), p ∣ Nat.card G →
    ∃ H : Subgroup G, H ≠ ⊤ ∧ ∃ π : G →* H, ∀ g, tf t U g = tf t (U.comp H.subtype) (π g)

def NilpotentCoprimeRepCases : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
    (G : Type) [Group G] [Finite G] [Group.IsNilpotent G] (m : ℕ) (t : k → ℂ)
    (U : G →* Matrix.GeneralLinearGroup (Fin m) k), ¬ p ∣ Nat.card G → Good (Nat.card G) t →
    m ≤ 1 ∨
    (∃ (m₁ m₂ : ℕ) (U₁ : G →* Matrix.GeneralLinearGroup (Fin m₁) k)
        (U₂ : G →* Matrix.GeneralLinearGroup (Fin m₂) k),
        0 < m₁ ∧ 0 < m₂ ∧ m₁ + m₂ = m ∧ ∀ g, tf t U g = tf t U₁ g + tf t U₂ g) ∨
    U.ker ≠ ⊥ ∨
    (∃ K : Subgroup G, K ≠ ⊤ ∧ ∃ (m' : ℕ) (V : K →* Matrix.GeneralLinearGroup (Fin m') k),
        ∀ g, tf t U g = inducedClassFunction₂ K (tf t V) g)

def CharacterPowOfInjOnRootsOfUnity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (te : kˣ →* ℂˣ) (N : ℕ),
    0 < N → ∃ t : k → ℂ, Good N t ∧ ∃ a : ℕ, ∀ x : k, x ^ N = 1 → teF te x = t x ^ a

def NewtonIdentitiesPowerSum : Prop :=
  ∀ a : ℕ, ∃ Q : MvPolynomial ℕ ℤ, ∀ s : Multiset ℂ,
    (s.map (· ^ a)).sum = MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => s.esymm i) Q

def ExteriorPowerEigenvalues₂ : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (G : Type) [Group G] (m : ℕ)
    (U : G →* Matrix.GeneralLinearGroup (Fin m) k) (i : ℕ),
    ∃ (m' : ℕ) (W : G →* Matrix.GeneralLinearGroup (Fin m') k), ∀ g,
      ((W g).1 : Matrix (Fin m') (Fin m') k).charpoly.roots =
        ((((U g).1 : Matrix (Fin m) (Fin m) k).charpoly.roots).powersetCard i).map Multiset.prod

def Green : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
    (G : Type) [Group G] [Finite G] (m : ℕ) (U : G →* Matrix.GeneralLinearGroup (Fin m) k)
    (te : kˣ →* ℂˣ), IsVirtualCharacter₂ (tf (teF te) U)

end GreenBrauerCharacters
end G
end PadicSections
