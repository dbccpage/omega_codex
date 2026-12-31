import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.LocalDivisorClasses.Statements

namespace PadicSections
namespace V

open B

def SpectralNormClosedBall (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [Algebra ℚ_[l] E] (g k : ℕ) :
    Set (Fin g → E) :=
  {r | ∀ a, spectralNorm ℚ_[l] E (r a) ≤ ‖(l : ℚ_[l])‖ ^ k}

def IsFormalGroupChart {A : Type} [AddCommGroup A] (l : ℕ) [Fact l.Prime] (E : Type) [Field E]
    [Algebra ℚ_[l] E] (g N : ℕ) (ρ : (Fin g → E) → A) : Prop :=
  ρ 0 = 0 ∧ Set.InjOn ρ (SpectralNormClosedBall l E g N) ∧
    (∃ σ : (Fin g → E) → (Fin g → E) → Fin g → E,
      (∀ x ∈ SpectralNormClosedBall l E g N, ∀ y ∈ SpectralNormClosedBall l E g N,
        σ x y ∈ SpectralNormClosedBall l E g N ∧ ρ x + ρ y = ρ (σ x y)) ∧
      ∀ i j : ℕ, ∀ x ∈ SpectralNormClosedBall l E g (N + i), ∀ y ∈ SpectralNormClosedBall l E g N,
        ∀ y' ∈ SpectralNormClosedBall l E g N, y - y' ∈ SpectralNormClosedBall l E g (N + j) →
          σ x y - σ x y' - (y - y') ∈ SpectralNormClosedBall l E g (N + i + j + 2)) ∧
    ∀ i : ℕ, ∀ r ∈ SpectralNormClosedBall l E g (N + i),
      ∃ s ∈ SpectralNormClosedBall l E g N, -ρ r = ρ s ∧ s + r ∈ SpectralNormClosedBall l E g (N + i + i + 2)

def IsChartBasePoints {E FE : Type} [Field E] [Field FE] [Algebra E FE] {g : ℕ}
    (Q : Fin g → HPlace E FE) (t : Fin g → FE) : Prop :=
  Function.Injective Q ∧ (∀ a, (Q a).deg = 1) ∧ (∀ a, IsUnif (Q a) (t a)) ∧
    Module.finrank E (LSp (K := E) (F := FE) (∑ a, Finsupp.single (Q a) (1 : ℤ))) = 1

def IsDivisorClassChart (l : ℕ) [Fact l.Prime] (E FE : Type) [Field E] [Algebra ℚ_[l] E] [Field FE]
    [Algebra E FE] {g : ℕ} (Q : Fin g → HPlace E FE) (t : Fin g → FE) (N : ℕ)
    (ρ : (Fin g → E) → PicardZero E FE) : Prop :=
  IsFormalGroupChart l E g N ρ ∧ ∃ R : (Fin g → E) → Fin g → HPlace E FE,
    (∀ r ∈ SpectralNormClosedBall l E g N, ∀ a, (R r a).deg = 1 ∧ IsFunctionValueAtPlace (R r a) (t a) (r a)) ∧
    (∀ r ∈ SpectralNormClosedBall l E g N,
      ∃ hD : (∑ a, Finsupp.single (R r a) (1 : ℤ) - ∑ a, Finsupp.single (Q a) 1) ∈ DegreeZeroDivisors E FE,
        (QuotientAddGroup.mk ⟨_, hD⟩ : PicardZero E FE) = ρ r) ∧
    ∀ (a : Fin g) (f : FE) (c : E), IsFunctionValueAtPlace (Q a) f c → ∀ m : ℕ, ∃ k : ℕ,
      ∀ r ∈ SpectralNormClosedBall l E g (N + k), ∃ c' : E, IsFunctionValueAtPlace (R r a) f c' ∧
        spectralNorm ℚ_[l] E (c' - c) ≤ ‖(l : ℚ_[l])‖ ^ m

def InfinitelyManyDegreeOnePlaces : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (E FE : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
    [Field FE] [Algebra E FE], B.IsFunField E FE → (∃ V : B.HPlace E FE, V.deg = 1) →
    {V : B.HPlace E FE | V.deg = 1}.Infinite

def NonspecialDegreeOnePlacesExist : Prop :=
  ∀ (E FE : Type) [Field E] [Field FE] [Algebra E FE], B.IsFunField E FE →
    {V : B.HPlace E FE | V.deg = 1}.Infinite →
    ∃ g : ℕ, B.IsGenus E FE g ∧ ∃ (Q : Fin g → B.HPlace E FE) (t : Fin g → FE), IsChartBasePoints Q t

def LocalJacobianChartExists : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (E FE : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
    [Field FE] [Algebra E FE], B.IsFunField E FE → ∀ g : ℕ, B.IsGenus E FE g →
    ∀ (Q : Fin g → B.HPlace E FE) (t : Fin g → FE), IsChartBasePoints Q t →
    ∃ (N : ℕ) (ρ : (Fin g → E) → B.PicardZero E FE), IsDivisorClassChart l E FE Q t N ρ

def FormalGroupBallImageSubgroup : Prop :=
  ∀ (A : Type) [AddCommGroup A] (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [Algebra ℚ_[l] E]
    [FiniteDimensional ℚ_[l] E] (g N : ℕ) (ρ : (Fin g → E) → A), IsFormalGroupChart l E g N ρ →
    ∃ Bg : AddSubgroup A, (Bg : Set A) = ρ '' SpectralNormClosedBall l E g N ∧
      (∀ b ∈ Bg, l • b = 0 → b = 0) ∧
      (∀ b ∈ Bg, (∀ n : ℕ, ∃ b' ∈ Bg, b = l ^ n • b') → b = 0) ∧
      (∀ b : ℕ → A, (∀ n, b n ∈ Bg) → (∀ n, ∃ d ∈ Bg, b (n + 1) - b n = l ^ n • d) →
        ∃ b₀ ∈ Bg, ∀ n, ∃ d ∈ Bg, b₀ - b n = l ^ n • d)

def BallImageFiniteIndex : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (E FE : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
    [Field FE] [Algebra E FE], B.IsFunField E FE → ∀ g : ℕ, B.IsGenus E FE g →
    ∀ (Q : Fin g → B.HPlace E FE) (t : Fin g → FE), IsChartBasePoints Q t →
    ∀ (N : ℕ) (ρ : (Fin g → E) → B.PicardZero E FE), IsDivisorClassChart l E FE Q t N ρ →
    ∀ Bg : AddSubgroup (B.PicardZero E FE), (Bg : Set (B.PicardZero E FE)) = ρ '' SpectralNormClosedBall l E g N →
      Bg.FiniteIndex

theorem spectralNormClosedBall_anti (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [Algebra ℚ_[l] E] (g : ℕ)
    {a b : ℕ} (hab : a ≤ b) : SpectralNormClosedBall l E g b ⊆ SpectralNormClosedBall l E g a := by
  intro r hr i
  refine (hr i).trans (pow_le_pow_of_le_one (norm_nonneg _) ?_ hab)
  rw [Padic.norm_p]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt.le)

end V
end PadicSections
