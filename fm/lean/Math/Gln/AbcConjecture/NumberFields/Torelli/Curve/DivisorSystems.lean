import Gln.AbcConjecture.NumberFields.Torelli.Curve.Statements

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real
open Module (finrank)

structure Sys (X A : Type) [AddCommGroup A] (g : ℕ) where
  φ : X → A
  k : A
  h : ℤ → A → ℕ
  unc : Uncountable X
  inj : Function.Injective φ
  pos : ∀ n a, 0 < h n a ↔ ∃ T : Multiset X, (T.card : ℤ) = n ∧ (T.map φ).sum = a
  step : ∀ n a P, h (n - 1) (a - φ P) ≤ h n a ∧ h n a ≤ h (n - 1) (a - φ P) + 1
  base : ∀ n a P, h (n - 1) (a - φ P) = h n a ↔ ∀ T : Multiset X, (T.card : ℤ) = n → (T.map φ).sum = a → P ∈ T
  rr : ∀ n a, (h n a : ℤ) = h (2 * g - 2 - n) (k - a) + n + 1 - g

def sums {X A : Type} [AddCommGroup A] (φ : X → A) (r : ℕ) : Set A := {a | ∃ T : Multiset X, T.card = r ∧ (T.map φ).sum = a}

def Surf.Polar (S : Surf) (p : ℤ) (a : S.C → ℂ) (T : Finset S.C) (m : S.C → ℂ → ℂ) : Prop :=
  (∀ P ∉ T, S.SmoothAt p 0 a P) ∧ ∀ P ∈ T, MeromorphicAt (m P) (S.pt P) ∧
    ∃ u : ℂ → ℂ, (∀ᶠ z in 𝓝 (S.pt P), ContDiffAt ℝ ∞ u z) ∧ S.rd p 0 a P =ᶠ[𝓝[≠] S.pt P] m P + u

def Surf.HasEnoughFunctions (S : Surf) : Prop := ∀ Q, (∃ (x : S.C → ℂ) (D : S.C →₀ ℤ), S.Nice 0 x ∧ S.IsDiv 0 x D ∧ D Q = 1 ∧ ∀ P, D P ≤ 1) ∧
  ∀ T : Finset S.C, Q ∉ T → ∃ y, S.Nice 0 y ∧ S.HolAt 0 y Q ∧ y Q = 1 ∧ ∀ P ∈ T, S.HolAt 0 y P ∧ y P = 0

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W}

def Curve.dlog (c : Curve Λ) (n : ℕ) (s : W → ℂ) (e v : W) (P : c.C) (z : ℂ) : ℂ :=
  fderiv ℂ (hol n s) (c.lf P z - e) v / hol n s (c.lf P z - e)

def Curve.cl (c : Curve Λ) (P : c.C) : W ⧸ Λ := c.x P

def Curve.AbelIf (c : Curve Λ) : Prop := ∀ D : c.C →₀ ℤ, D.degree = 0 → c.aj D ∈ Λ → ∃ a, c.IsDiv 0 a D

def Curve.Good (c : Curve Λ) (s : W → ℂ) (κ : W) : Prop := ∀ F : Finset c.C, ∃ T : Finset c.C, Disjoint F T ∧
  ∀ Q ∈ F, c.Zeros 1 s (c.x Q + c.sum T.val + κ) (Q ::ₘ T.val)

end AbcNumberFields.Torelli
