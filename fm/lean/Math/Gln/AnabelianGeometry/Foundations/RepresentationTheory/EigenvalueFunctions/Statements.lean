import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.EulerProducts.LambdaOperations

namespace PadicSections
namespace G
namespace VirtualEigenvalueFunctions₂

open Polynomial PadicSections.G.LambdaSeriesRank

noncomputable section

open Classical in
def ofMultisetUnits {F : Type} [Field F] (m : Multiset F) : MonoidAlgebra ℤ Fˣ :=
  (m.map fun a => if h : a = 0 then 0 else MonoidAlgebra.of ℤ Fˣ (Units.mk0 a h)).sum

def endEigenvalues {F V : Type} [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]
    (f : V →ₗ[F] V) : MonoidAlgebra ℤ Fˣ :=
  ofMultisetUnits (LinearMap.charpoly f).roots

def matrixEigenvalues {F n : Type} [Field F] [Fintype n] [DecidableEq n] (A : Matrix n n F) :
    MonoidAlgebra ℤ Fˣ :=
  ofMultisetUnits A.charpoly.roots

def dRootsOne {F : Type} [Field F] (d : ℕ) (a : Fˣ) : MonoidAlgebra ℤ Fˣ :=
  ofMultisetUnits ((Polynomial.X ^ d - Polynomial.C (a : F) : F[X]).roots)

def dRoots {F : Type} [Field F] (d : ℕ) (s : MonoidAlgebra ℤ Fˣ) : MonoidAlgebra ℤ Fˣ :=
  Finsupp.sum s.coeff (fun a m => m • dRootsOne d a)


def cyclicBlockMatrix {F n : Type} [Field F] [DecidableEq n] (d : ℕ) (B : Matrix n n F) :
    Matrix (Fin d × n) (Fin d × n) F :=
  fun p q => if (p.1 : ℕ) = (q.1 : ℕ) + 1 then (1 : Matrix n n F) p.2 q.2
    else if (p.1 : ℕ) = 0 ∧ (q.1 : ℕ) + 1 = d then B p.2 q.2 else 0

open Classical in
def ind {X R : Type} [Semiring R] (S : Set X) : X → R := fun x => if x ∈ S then 1 else 0

def R1 : Prop :=
  ∀ (F : Type) [Field F] [IsAlgClosed F] (m n : Type) [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (A : Matrix m m F) (B : Matrix n n F),
    matrixEigenvalues (Matrix.fromBlocks A 0 0 B) = matrixEigenvalues A + matrixEigenvalues B ∧
    matrixEigenvalues (Matrix.kroneckerMap (· * ·) A B) = matrixEigenvalues A * matrixEigenvalues B

def R2 : Prop :=
  ∀ (Mg : Type) [CommMonoid Mg] (s t : MonoidAlgebra ℤ Mg),
    lambdaSeries (s + t) = lambdaSeries s * lambdaSeries t ∧ lambdaSeries (-s) = (lambdaSeries s)⁻¹

def R4 : Prop :=
  (∀ (F n : Type) [Field F] [Fintype n] [DecidableEq n] (d : ℕ) (B : Matrix n n F), 1 ≤ d →
    (cyclicBlockMatrix d B).charpoly = B.charpoly.comp (Polynomial.X ^ d)) ∧
  ∀ (F : Type) [Field F] [IsAlgClosed F] (d : ℕ), 1 ≤ d →
    (∀ (n : Type) [Fintype n] [DecidableEq n] (B : Matrix n n F),
      matrixEigenvalues (cyclicBlockMatrix d B) = dRoots d (matrixEigenvalues B)) ∧
    ∀ s : MonoidAlgebra ℤ Fˣ, (Eff s → Eff (dRoots d s)) ∧ rank (dRoots d s) = d * rank s

def R5 : Prop :=
  ∀ (k X : Type) [Field k] (UU : Subring (X → MonoidAlgebra ℤ kˣ)),
    (∀ i : ℕ, ∀ e ∈ UU, (fun x => lam i (e x)) ∈ UU) →
    (∀ e ∈ UU, ∃ N : ℕ, 1 ≤ N ∧ ∀ (x : X) (a : kˣ), e x = MonoidAlgebra.of ℤ kˣ a → a ^ N = 1) →
    ∀ e ∈ UU, ∀ rh : ℕ, (∀ x, Eff (e x) ∧ rank (e x) ≤ rh) →
      ∀ i : ℤ, ind {x | rank (e x) = i} ∈ UU

def R7 : Prop :=
  ∀ (X R : Type) [CommRing R] (UU : Subring (X → R)) (S T : Set X),
    ind S ∈ UU → ind T ∈ UU →
      ind (S ∩ T) ∈ UU ∧ ind (S ∪ T) ∈ UU ∧ ind Sᶜ ∈ UU ∧ ind (S \ T) ∈ UU

structure Leaves : Prop where
  r1 : R1
  r2 : R2
  r4 : R4
  r5 : R5
  r7 : R7

end

end VirtualEigenvalueFunctions₂
end G
end PadicSections
