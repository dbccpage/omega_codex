import Gln.GaussianModel.FormsAsCovers.Boundary.UnitHalves.Defs
import Gln.GaussianModel.FormsAsCovers.SheafTests.Basic

noncomputable section
namespace FormsAsCovers.Boundary.Good
open Grand Grand.Entry Grand.Limit FormsAsCovers.Tests
variable {n : ℕ} {P : Type}

structure Clean (c : Chain n) (w s : ℝ) : Prop where
  atomic : c.Atomic s
  lt {N : Window} (A : Atoms c N) : c.time N.mod s < A.stop w

def InTube (c : Chain n) (w w' : ℝ) : Prop := ∃ s, Clean c w s ∧ Clean c.mirror w' (-s)

theorem InTube.mirror {c : Chain n} {w w'} : InTube c w w' → InTube c.mirror w' w
  | ⟨s, a, b⟩ => ⟨-s, b, by simpa⟩

structure Bounds (𝒱 : PointedCone ℝ (P → ℝ)) (c : P → Chain n) : Prop where
  nonneg {V} : V ∈ 𝒱 → 0 ≤ V
  fibre {N} : N ≠ 0 → ∃ V ∈ 𝒱, ∀ p, fibre (c p) N ≤ V p
  dwell (N : Window) {w w' : ℝ} : 0 < w → 0 < w' →
    ∃ V ∈ 𝒱, ∀ p (A : Atoms (c p) N) s, (c p).Atomic s → Clean (c p).mirror w' (-s) → A.stop w - (c p).time N.mod s ≤ V p

structure IsBase (𝒱 : PointedCone ℝ (P → ℝ)) (c : P → Chain n) : Prop where
  first : Bounds 𝒱 c
  second : Bounds 𝒱 fun p => (c p).mirror

def ages (c : Chain n) (s : ℝ) (φ : Test (Fin n) ℝ) : ℝ := c.upto s φ - φ 0 * c.time 1 s

def OnBoundary (𝒱 : PointedCone ℝ (P → ℝ)) (c : P → Chain n) (h : P → ℝ) : Prop := ∃ (ι : Type) (f : Finset ι) (φ ψ : ι → Test (Fin n) ℝ),
  ∀ w > 0, ∀ w' > 0, ∃ V ∈ 𝒱, ∀ p s, Clean (c p) w s → Clean (c p).mirror w' (-s) →
    h p ≤ ∑ i ∈ f, |ages (c p) s (φ i)| + ∑ i ∈ f, |ages (c p).mirror (-s) (ψ i)| + V p

theorem onBoundary_units {𝒱} {c : P → Chain n} {h V : P → ℝ} (f : Finset (Exponent n)) (m : V ∈ 𝒱) (l : ∀ p, h p ≤ ∑ φ ∈ f, |(c p).val φ| + V p) :
    OnBoundary 𝒱 c h := ⟨_, f, (·.val), (Test.mirror ·.val), fun _ _ _ _ => ⟨V, m, fun p s _ _ => by
  grw [l, ← Finset.sum_add_distrib]
  gcongr with φ
  simpa [ages, ← (c p).upto_add_mirror s] using abs_add_le ..⟩⟩

theorem onBoundary_theta {𝒱} {c : P → Chain n} {h : P → ℝ} (γ : Test (Fin n) ℝ) (l : ∀ w > 0, ∀ w' > 0, ∃ V ∈ 𝒱, ∀ p s, Clean (c p) w s →
    Clean (c p).mirror w' (-s) → h p ≤ (c p).G γ - γ 0 * (c p).time 1 s - Test.mirror γ 0 * (c p).mirror.time 1 (-s) + V p) : OnBoundary 𝒱 c h :=
  ⟨Unit, {()}, fun _ => γ, fun _ => Test.mirror γ, fun w a w' b => (l w a w' b).imp fun V h => ⟨h.1, fun p s x y => by
    grw [h.2 p s x y, Finset.sum_singleton, Finset.sum_singleton, ← le_abs_self, ← le_abs_self, ages, ages, ← (c p).upto_add_mirror s]
    linarith⟩⟩

structure Norms (P : Type) (E : Type*) [AddCommGroup E] [Module ℝ E] where
  le : (P → ℝ) → E → ℝ → Prop
  mono {D D' t a a'} : le D t a → D' ≤ D → a ≤ a' → le D' t a'
  pos {D t a} : le D t a → le (D ⊔ 0) t a
  add {D t t' a a'} : le D t a → le D t' a' → le D (t + t') (a + a')
  smul {D t a} (r : ℝ) : le D t a → le D (r • t) (|r| * a)

namespace Norms
variable {E : Type*} [AddCommGroup E] [Module ℝ E] (ν : Norms P E) (𝒱 : PointedCone ℝ (P → ℝ)) (c : P → Chain n) (S : Set (P → ℝ))

def Cuts (T : Sheaves P) (C : ℕ) : Prop := ∀ ⦃ι : Type⦄ [Fintype ι] [Nonempty ι] ⦃D : ι → P → ℝ⦄ ⦃R t a⦄, 1 ≤ R → 0 ≤ a → (∀ i, 0 ≤ D i) →
  (∀ s : Finset ι, T.Dom R (∑ i ∈ s, D i)) → (∀ i, ν.le (D i) t a) → ν.le (∑ i, D i) t ((2 * R) ^ C * a)

def Sees (t : E) (w w' a : ℝ) : Prop := ∀ D ∈ S, (∃ V ∈ 𝒱, ∀ p, InTube (c p) w w' → D p ≤ V p) → ν.le D t a

def FarTestRecurrence (t : ℤ → E) : Prop := ∃ h : Polynomial ℝ, h ≠ 0 ∧ ∀ D (j : ℤ), ν.le D (∑ e ∈ h.support, h.coeff e • t (j + e)) 0

structure IsFar (b : ℝ) (t : ℤ → E) : Prop where
  decays : ∃ a ≥ 1, ∀ k : ℕ, ∃ C ≥ 0, ∀ j (J : ℕ), ν.Sees 𝒱 c S (t j) (b ^ j / b ^ J) (b ^ (-j) / b ^ J) (C * a ^ j.natAbs / (b ^ J) ^ k)
  recurs : ν.FarTestRecurrence t

def Null (D : P → ℝ) (t : E) : Prop := ∀ ε > 0, ν.le D t ε

def Rapid (b : ℝ) (h m : P → ℝ) (t : E) : Prop := ∀ k : ℕ, ∀ᶠ J : ℕ in Filter.atTop, ν.le (h - ((b ^ J) ^ k)⁻¹ • m) t ((b ^ J) ^ k)⁻¹

def Thick (m : P → ℝ) (t : E) : Prop := ∃ k : ℕ, ∀ᶠ R : ℝ in Filter.atTop, ν.le ((R ^ k)⁻¹ • m) t R⁻¹

end Norms
end FormsAsCovers.Boundary.Good
