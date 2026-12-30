import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Adjugate

noncomputable section

namespace FormsAsCovers.Infinity

open Finset

abbrev ExteriorFockSpace (ι : Type) := Finset ι → ℂ

section Fock

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def sortSign (a : ι) (s : Finset ι) : ℂ :=
  ∏ b ∈ s, if Fintype.equivFin ι b < Fintype.equivFin ι a then -1 else 1

def exteriorUnit : ExteriorFockSpace ι := fun s => if s = ∅ then 1 else 0

def wedge (a : ι) : ExteriorFockSpace ι →L[ℂ] ExteriorFockSpace ι :=
  .pi fun s => (if a ∈ s then sortSign a s else 0) • .proj (s.erase a)

def contract (a : ι) : ExteriorFockSpace ι →L[ℂ] ExteriorFockSpace ι :=
  .pi fun s => (if a ∈ s then 0 else sortSign a s) • .proj (insert a s)

def HasDegree (k : ℕ) (w : ExteriorFockSpace ι) : Prop := ∀ s : Finset ι, s.card ≠ k → w s = 0

end Fock

section Wirtinger

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup E]
  [NormedSpace ℂ E]

def dHol (F : X → E) (x v : X) : E :=
  (2⁻¹ : ℂ) • (fderiv ℝ F x v - Complex.I • fderiv ℝ F x (Complex.I • v))

def dAnti (F : X → E) (x v : X) : E :=
  (2⁻¹ : ℂ) • (fderiv ℝ F x v + Complex.I • fderiv ℝ F x (Complex.I • v))

end Wirtinger

abbrev Point (n : ℕ) := (Fin n → Fin n → ℂ) × (Fin n → ℂ) × (Fin n → ℂ)

abbrev Period (n : ℕ) := Fin n ⊕ Fin n

abbrev Idx (n : ℕ) := Period n ⊕ Period n

variable {n : ℕ}

def detAt (x : Point n) : ℂ := (Matrix.of x.1).det

def yAt (x : Point n) : ℂ := x.2.2 ⬝ᵥ (Matrix.of x.1).adjugate.mulVec x.2.1 / detAt x

def dir : Period n → Point n
  | .inl i => (0, Pi.single i 1, 0)
  | .inr k => (0, 0, Pi.single k 1)

def slide (x : Point n) : Period n → Point n
  | .inl i => (fun a b => (Pi.single i 1 : Fin n → ℂ) a * x.2.2 b, 0, 0)
  | .inr k => (fun a b => x.2.1 a * (Pi.single k 1 : Fin n → ℂ) b, 0, 0)

def D₁ (w : Point n → ExteriorFockSpace (Idx n)) (x : Point n) : ExteriorFockSpace (Idx n) :=
  ∑ a : Period n, (wedge (.inl a) (dHol w x (dir a)) + wedge (.inr a) (dAnti w x (slide x a)))

def D₂ (w : Point n → ExteriorFockSpace (Idx n)) (x : Point n) : ExteriorFockSpace (Idx n) :=
  ∑ a : Period n, (wedge (.inr a) (dAnti w x (dir a)) - wedge (.inl a) (dHol w x (slide x a)))

def hessian (h : Point n → ℂ) : Point n → ExteriorFockSpace (Idx n) := D₁ (D₂ fun x => h x • exteriorUnit)

def ClosedAt (w : Point n → ExteriorFockSpace (Idx n)) (x : Point n) : Prop := D₁ w x = 0 ∧ D₂ w x = 0

def rescale (c d : ℂ) (x : Point n) : Point n := (x.1, c • x.2.1, d • x.2.2)

def IsUnitScalingInvariant {E : Type*} (h : Point n → E) : Prop :=
  ∀ c d : ℂ, ‖c * d‖ = 1 → ∀ x, h (rescale c d x) = h x

def factorOf (c d e : ℂ) : Idx n → ℂ
  | .inl a => Sum.elim (fun _ => c) (fun _ => d) a / e
  | .inr a => star (Sum.elim (fun _ => c) (fun _ => d) a / e)

def euler (x : Point n) : Period n → ℂ := Sum.elim x.2.1 (-x.2.2)

structure IsLeafForm (w : Point n → ExteriorFockSpace (Idx n)) : Prop where
  invariant : ∀ c d e : ℂ, ‖e‖ = 1 → c * d = e ^ 2 → ∀ x s,
    (∏ a ∈ s, factorOf c d e a) * w (rescale c d x) s = w x s
  hol : ∀ x, ∑ a, euler x a • contract (.inl a) (w x) = 0
  anti : ∀ x, ∑ a, star (euler x a) • contract (.inr a) (w x) = 0

end FormsAsCovers.Infinity
