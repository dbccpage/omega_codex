import Mathlib

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

open Matrix Polynomial

noncomputable def tf {k : Type} [Field k] {G : Type} [Group G] {m : ℕ} (t : k → ℂ)
    (U : G →* Matrix.GeneralLinearGroup (Fin m) k) (g : G) : ℂ :=
  ((((U g).1 : Matrix (Fin m) (Fin m) k).charpoly.roots).map t).sum

noncomputable def teF {k : Type} [Field k] (te : kˣ →* ℂˣ) (x : k) : ℂ := by
  classical
  exact if h : x = 0 then 0 else ((te (Units.mk0 x h) : ℂˣ) : ℂ)

def IsVirtualCharacter₂ {G : Type} [Group G] (φ : G → ℂ) : Prop :=
  ∃ (a b : ℕ) (ρ₁ : G →* Matrix.GeneralLinearGroup (Fin a) ℂ)
    (ρ₂ : G →* Matrix.GeneralLinearGroup (Fin b) ℂ),
    ∀ g, φ g = ((ρ₁ g).1 : Matrix (Fin a) (Fin a) ℂ).trace - ((ρ₂ g).1 : Matrix (Fin b) (Fin b) ℂ).trace

noncomputable def inducedClassFunction₂ {G : Type} [Group G] [Finite G] (H : Subgroup G) (φ : H → ℂ) (g : G) : ℂ := by
  classical
  haveI := Fintype.ofFinite G
  exact (Nat.card H : ℂ)⁻¹ * ∑ x : G, if h : x⁻¹ * g * x ∈ H then φ ⟨_, h⟩ else 0

def Good {k : Type} [Field k] (N : ℕ) (t : k → ℂ) : Prop :=
  (∀ x y : k, x ^ N = 1 → y ^ N = 1 → t (x * y) = t x * t y) ∧
  (∀ x y : k, x ^ N = 1 → y ^ N = 1 → t x = t y → x = y)

end GreenBrauerCharacters
end G
end PadicSections
