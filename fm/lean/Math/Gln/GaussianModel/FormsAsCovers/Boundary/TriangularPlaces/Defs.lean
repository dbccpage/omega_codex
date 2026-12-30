import Gln.GaussianModel.AllRanks.Chain.Blocks.BallsAndGaps
import Gln.GaussianModel.AllRanks.Chain.Defs

noncomputable section
namespace FormsAsCovers.Boundary.Bars
open Grand Grand.𝔸 Grand.Chain Grand.Chain.Blocks MeasureTheory Set
variable {n : ℕ}

def Blocked (S : Radii n) : Prop := ∀ s, IsBall S s ∨ ∃ g : Gap S, g.m ≤ n + 2 ∧ s ∈ range g.ρ

structure Whole (c : Chain n) : Prop where
  fwd : Blocked c.fwd.1
  bwd : Blocked c.bwd.1

def Keeps (c : Chain n) (s κ : ℝ) (u : Fin n → 𝔸) : Prop :=
  ∀ ⦃a⦄, s ≤ a → ∀ (b) (φ : Test (Fin n) ℝ), (∀ x, 0 ≤ φ x) → (∀ x, φ (-x) = φ x) →
    κ * ∫ x, φ x ∂c.fwd.green a b ≤ ∫ x, Test.translate u φ x ∂c.fwd.green a b

def points (c : Chain n) (s : ℝ) : Set (Fin n → 𝔸) := {u | Keeps c s (.exp (-.pi)) u}

structure Std (ε : ℝ) (N : ℕ) (i : Fin n) (x : Fin n → 𝔸) : Prop where
  int : finite x ∈ lattice (Fin n) 1
  low : ∀ j < i, |real x j| < 1
  high : ∀ j ≥ i, |real x j - if j = i then 1 else 0| < ε
  residue : ∀ j ≥ i, (finite x j - if j = i then 1 else 0) ∈ multiples N

variable (n) in
def triangularExceptionalSet (k : ℕ) : Set (Fin n → 𝔸) :=
  {x | finite x ∈ lattice (Fin n) 1 ∧ (∀ j : Fin n, |real x j| < if j < k then (2 * n + 1 : ℝ) else 3 / 4) ∧
    ∃ j : Fin n, k ≤ j ∧ (4⁻¹ < |real x j| ∨ finite x j ∉ multiples 2)}

structure HasBars (c : Chain n) (ε : ℝ) (N : ℕ) (t : Fin n → Fin n → 𝔸) (y d : Fin n → ℝ) : Prop where
  std (i) : Std ε N i (t i)
  mono : Monotone y
  lt (i) : y i < d i
  born (i) : t i ∈ points c (y i)
  clean (i : Fin n) : Disjoint (points c (d i)) (triangularExceptionalSet n i)

def Long (c : Chain n) (ε : ℝ) (N : ℕ) (ρ : ℝ) : Prop := ∃ t y d, HasBars c ε N t y d ∧ ∀ i, ρ ≤ (c.fwd.green (y i) (d i)).real (box 1 1)

def trace (c : Chain n) (s : ℝ) : AddSubgroup (Euc (Fin n)) :=
  (c.fwd.stab s ⊓ (lattice (Fin n) 1).comap finite.toAddMonoidHom).map real.toAddMonoidHom

structure IsTriangular (c : Chain n) (b : Module.Basis (Fin n) ℝ (Euc (Fin n))) (y d : Fin n → ℝ) : Prop where
  ball (s) : IsBall c.fwd.1 s
  born (i) : b i ∈ trace c (y i)
  alive {i j u} : u ∈ trace c (d i) → i ≤ j → (∀ l > j, b.repr u l = 0) → ∃ m : ℤ, b.repr u j = m

variable (n) in
def slack : ℝ := (100 * (n + 1) * (4 * (n + 1)) ^ n : ℝ)⁻¹

end FormsAsCovers.Boundary.Bars
