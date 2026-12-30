import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

def digitWordIntValue {I : Type} (q : ℕ) (w : List (I → ℕ)) (i : I) : ℤ :=
  ∑ pos : Fin w.length, ((w.get pos) i : ℤ) * (q : ℤ) ^ (pos : ℕ)

def K4 : Prop :=
  ∀ (I : Type) [Fintype I] (q : ℕ), 2 ≤ q → ∀ Sl : Finset (I → ℕ), (∀ d ∈ Sl, ∀ i, d i < q) →
    Submodule.span ℚ {v : I → ℚ | ∃ d ∈ Sl, ∃ d' ∈ Sl, v = fun i => ((d i : ℚ) - d' i)} = ⊤ →
    ∀ (s : ℕ) (l : Fin s → I → ℤ), (∀ r, l r ≠ 0) →
    ∃ w' : List (I → ℕ), (∀ d ∈ w', d ∈ Sl) ∧ ∀ w : List (I → ℕ), (∀ d ∈ w, d ∈ Sl) → w'.IsInfix w →
      ∀ r, ¬ ((q : ℤ) ^ w.length - 1 ∣ ∑ i, l r i * digitWordIntValue q w i)

section K8
variable {W G E : Type} [CommRing W] [Group G] [Fintype G] [AddCommGroup E] [Module W E]

def repSumAction {n : ℕ} (ρ : Representation W G E) (i : G → Fin n → W) (x : E) : Fin n → E :=
  fun c => ∑ g, i g c • ρ g x

def monoidAlgebraVector {n : ℕ} (i : G → Fin n → W) : Fin n → MonoidAlgebra W G :=
  fun c => ∑ g, MonoidAlgebra.single g (i g c)

def monoidAlgebraMatrixAction {n : ℕ} (ρ : Representation W G E) (ph : Matrix (Fin n) (Fin n) (MonoidAlgebra W G))
    (m : Fin n → E) : Fin n → E :=
  fun c => ∑ d, ρ.asAlgebraHom (ph c d) (m d)

end K8

def K8 : Prop :=
  ∀ (W : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [CharZero W]
    [Finite (IsLocalRing.ResidueField W)] [IsAdicComplete (IsLocalRing.maximalIdeal W) W]
    (ϖ : W), Irreducible ϖ →
  ∀ (G : Type) [Group G] [Fintype G] (E : Type) [AddCommGroup E] [Module W E] [Module.Free W E]
    [Module.Finite W E] (ρ : Representation W G E) (N0 : Submodule W E),
    (∀ g, ∀ x ∈ N0, ρ g x ∈ N0) →
  ∀ (n : ℕ) (E' : Submodule W (Fin n → E)), (∀ m ∈ E', ∀ c, m c ∈ N0) →
  ∀ I : ℕ → Set (G → Fin n → W),
    (∀ κ, ∀ i ∈ I κ, ∀ x ∈ N0, ∃ e ∈ E', ∃ z : Fin n → E, repSumAction ρ i x = e + ϖ ^ κ • z) →
    (∀ κ κ₁, κ₁ ≤ κ → ∀ ph : Matrix (Fin n) (Fin n) (MonoidAlgebra W G),
      (∀ i ∈ I κ, ∀ c, ∃ z : MonoidAlgebra W G, ph.mulVec (monoidAlgebraVector i) c = ϖ ^ κ₁ • z) →
      ∀ m ∈ E', ∃ z : Fin n → E, monoidAlgebraMatrixAction ρ ph m = ϖ ^ κ₁ • z) →
  ∃ (π' : Matrix (Fin n) (Fin n) (MonoidAlgebra W G)) (m r : ℕ), π' * π' = ϖ ^ m • π' ∧
    (∀ x ∈ E', ∃ y : Fin n → E, (∀ c, y c ∈ N0) ∧ ϖ ^ r • x = monoidAlgebraMatrixAction ρ π' y) ∧
    ∀ y : Fin n → E, (∀ c, y c ∈ N0) → ϖ ^ r • monoidAlgebraMatrixAction ρ π' y ∈ E'

end Hzk
end G
end PadicSections
