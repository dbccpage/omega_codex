import Mathlib.Data.Matrix.Mul

namespace GaussianCohomology.Angles

structure IsClifford {ι n : Type} [DecidableEq ι] [Fintype n] [DecidableEq n] (A B : ι → Matrix n n ℤ) : Prop where
  sq (i : ι) : A i * A i = 0
  anti (i j : ι) : A i * A j + A j * A i = 0
  homotopy (i j : ι) : A i * B j + B j * A i = if i = j then 1 else 0

def IsPiece {ι p q s : Type} [DecidableEq ι] [Fintype p] [Fintype s] [DecidableEq q] (φ : ι → Matrix p q ℤ) (ψ : ι → Matrix q s ℤ) : Prop :=
  ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n) (A B : ι → Matrix n n ℤ) (u : Matrix q n ℤ) (v : Matrix n q ℤ) (a : Matrix n p ℤ) (b : Matrix s n ℤ),
    IsClifford A B ∧ u * v = 1 ∧ (∀ i, A i * v = a * φ i) ∧ ∀ i, u * A i = ψ i * b

def linear {ι p q N : Type*} [Fintype ι] [AddCommGroup N] (φ : ι → Matrix p q ℤ) (x : ι → N) : Matrix p q N := .of fun a b => ∑ i, φ i a b • x i

end GaussianCohomology.Angles
