import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.DivisorCoordinates
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.ShortCovectorProduct
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

noncomputable section

namespace FormsAsCovers.Infinity.Norm

open Tests Topology Matrix

variable {P : Type} {Y : Space P} {n : ℕ}

def translate (γ : Matrix (Fin n) (Fin n) ℂ) (x : Point n) : Point n := (fun i => x.1 i ᵥ* γ, x.2.1, x.2.2 ᵥ* γ)

def Same (Γ : Subgroup (SpecialLinearGroup (Fin n) ℂ)) (x y : Point n) : Prop :=
  ∃ γ ∈ Γ, ∃ c d : ℂ, ‖c * d‖ = 1 ∧ rescale c d (translate γ.1 x) = y

def Fibre.Over (F : Fibre Y) (At : P → Point n → Prop) (x : Point n) (c : ℝ) (u : P → Point n → ℝ) : Prop :=
  ∃ N ∈ 𝓝 x, ∃ s : Finset (P → ℝ), (∀ p, ∀ y ∈ N, At p y → ∃ E ∈ s, F.z p ≤ E p) ∧
    ∀ E ∈ s, E ∈ Y.Div ∧ ∃ v ∈ Y.Convex, ∀ p, ∀ y ∈ N, At p y → 0 < E p → v p = c * F.H p + u p y

variable (n) in
structure Atlas (F : Fibre Y) where
  Γ : Subgroup (SpecialLinearGroup (Fin n) ℂ)
  discrete (R : ℝ) : {γ ∈ Γ | ∀ i k, ‖γ i k‖ ≤ R}.Finite
  At : P → Point n → Prop
  same {p x y} : At p x → Same Γ x y → At p y
  Ω : Set (Point n)
  isOpen : IsOpen Ω
  ne {x} : x ∈ Ω → x.2.1 ≠ 0 ∧ x.2.2 ≠ 0 ∧ detAt x ≠ 0
  coord (h : Fn n) : (∀ γ ∈ Γ, ∀ x, h.1 (translate γ.1 x) = h.1 x) → (∃ K ⊆ Ω, IsCompact K ∧ ∀ x, h.1 x ≠ 0 → ∃ y ∈ K, Same Γ x y) →
    ∃ f ∈ F.coords, (∀ p x, At p x → f p = h.1 x) ∧ ∀ p, 0 < F.z p → f p ≠ 0 → ∃ x, At p x
  flat {x} (h : Fn n) : x ∈ Ω → hessian (cx h) x = 0 → ∀ ε > 0, F.Over At x ε fun p y => F.z p * h.1 y

namespace Atlas

variable {F : Fibre Y} (A : Atlas n F)

def short (x : Point n) : Set (Idx n → ℂ) :=
  {a | ∃ (s : Bool) (f : Fn n), (F.Over A.At x 1 fun p y => -(F.z p * (f.1 y - f.1 x) ^ 2)) ∧ derivLinearMap x s f = a}

structure Small (x : Point n) (m : ℕ) (w : Point n → ExteriorFockSpace (Idx n)) (c : ℝ) : Prop where
  val : Size (A.short x) (2 * m) (w x) c
  one : Size (A.short x) (2 * m + 1) (D₁ w x) c
  two : Size (A.short x) (2 * m + 1) (D₂ w x) c
  both : Size (A.short x) (2 * m + 2) (D₁ (D₂ w) x) c

def points (Z : P → ℝ) : Set (Point n) := A.Ω ∩ closure {x | ∃ p, 0 < Z p ∧ A.At p x}

end Atlas

end FormsAsCovers.Infinity.Norm
