import Mathlib.Algebra.Group.Pi.Units
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

namespace ArthurParameters
open Matrix
open scoped Nat

structure Cartan (ι : Type) [Fintype ι] [DecidableEq ι] where
  A : Matrix ι ι ℤ
  finite : A.IsFiniteCartan

variable {ι n R : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] {C : Cartan ι}

structure Chevalley (C : Cartan ι) (n : Type) [Fintype n] [DecidableEq n] where
  wt : n → ι → ℤ
  span_wt : Submodule.span ℤ (Set.range wt) = ⊤
  (e f : ι → Matrix n n ℤ)
  wt_e (i a b) : e i a b ≠ 0 → wt a = wt b + C.A i
  wt_f (i a b) : f i a b ≠ 0 → wt a = wt b - C.A i
  lie (i j) : e i * f j - f j * e i = if i = j then diagonal (wt · i) else 0
  dvd_e (i k a b) : (k ! : ℤ) ∣ (e i ^ k) a b
  dvd_f (i k a b) : (k ! : ℤ) ∣ (f i ^ k) a b
  exists_form : ∃ B : Matrix n n ℤ, B.PosDef ∧ ∀ i, (e i)ᵀ * B = B * f i

namespace Chevalley

def exp (X : Matrix n n ℤ) (c : R) : Matrix n n R :=
  ∑ k ∈ Finset.range (Fintype.card n), c ^ k • (X ^ k).map fun x => ((x / k ! : ℤ) : R)

variable (G : Chevalley C n)

variable (R) in
def points : Subgroup (GL n R) := .closure {g | ∃ i c, g.1 = exp (G.e i) c ∨ g.1 = exp (G.f i) c}

def cochar (μ : ι → ℤ) (z : Rˣ) : GL n R :=
  Units.map (diagonalRingHom n R).toMonoidHom (MulEquiv.piUnits.symm fun a => z ^ (G.wt a ⬝ᵥ μ))

def IsUnipotent (g : GL n R) : Prop :=
  g ∈ G.points R ∧ ∀ a b, (g.1 - 1) a b ≠ 0 → G.wt a - G.wt b ∈ AddSubsemigroup.closure (Set.range fun i => C.A i)

end Chevalley
end ArthurParameters
