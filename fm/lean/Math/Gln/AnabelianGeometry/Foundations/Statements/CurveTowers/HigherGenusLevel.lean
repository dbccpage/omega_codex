import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveTowers.FiniteIndexTowers
noncomputable section
open Classical
namespace PadicSections.G.MvA3
open PadicSections.G.Mv
def MvL (k F X : Type) [Field k] [Field F] [Field X] [Algebra k F] [Algebra F X] [Algebra k X]
    [IsScalarTower k F X] : Prop :=
  ∃ E : IntermediateField F X, FiniteDimensional F E ∧ (∃ g : ℕ, B.IsGenus k E g ∧ 2 ≤ g) ∧ IsNonIsotrivial k E
def HigherGenusLevelTheorem : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k] (F F' X X' : Type) [Field F] [Field F'] [Field X] [Field X']
    [Algebra k F] [Algebra k F'] [Algebra F X] [Algebra F' X'] [Algebra k X] [Algebra k X']
    [IsScalarTower k F X] [IsScalarTower k F' X'] (F₀ : Subfield F) (F₀' : Subfield F'),
    l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
    B.IsFunField k F → B.IsFunField k F' → ZarhinThetaJacobians.Kf (k := k) K F₀ → ZarhinThetaJacobians.Kf (k := k) K F₀' →
    LfX K k X F₀ → Tow k F X l ∅ → Tow k F' X' l ∅ → MvL k F' X' →
  ∀ φ : PiX X F₀ →* PiX X' F₀',
    (∀ (g : PiX X F₀) (c c' : k), (g : RingAut X) (algebraMap k X c) = algebraMap k X c' →
      (φ g : RingAut X') (algebraMap k X' c) = algebraMap k X' c') →
    (∀ y : X', ∃ J : Finset X, ∀ g : PiX X F₀, (∀ x ∈ J, (g : RingAut X) x = x) → (φ g : RingAut X') y = y) →
    (∃ J : Finset X', ∀ σ : PiX X' F₀', (∀ x : F', (σ : RingAut X') (algebraMap F' X' x) = algebraMap F' X' x) →
      (∀ y ∈ J, (σ : RingAut X') y = y) →
      ∃ g : PiX X F₀, (∀ x : F, (g : RingAut X) (algebraMap F X x) = algebraMap F X x) ∧ φ g = σ) →
  ∃ (e : ℕ) (ψ : X' →+* X), (∀ c : k, ψ (algebraMap k X' c) = algebraMap k X c ^ p ^ e) ∧
    ∀ (g : PiX X F₀) (y : X'), (g : RingAut X) (ψ y) = ψ ((φ g : RingAut X') y)
def AWi : Prop := ∀ (p : ℕ) (k F X : Type) [Field k] [Field F] [Field X] [Algebra k F] [Algebra F X]
    [Algebra k X] [IsScalarTower k F X] [CharP k p] (V : B.HPlace k F), p.Prime → IsAlgClosed k →
    B.IsFunField k F → (∃ t : k, ∀ N : ℕ, 1 ≤ N → t ^ p ^ N ≠ t) →
    (∀ E : IntermediateField F X, FiniteDimensional F E → ∀ f : E,
      (∀ W : B.HPlace k E, ¬ PadicSections.G.twOverSet k F {V} E W.1 → f ∈ W.1) → ∃ z : X, z ^ p - z = (f : X)) →
  MvL k F X
end PadicSections.G.MvA3
