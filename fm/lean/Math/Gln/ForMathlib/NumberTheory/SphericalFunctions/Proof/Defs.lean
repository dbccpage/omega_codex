import Gln.ForMathlib.Algebra.SquareZeroUnits.Defs
import Gln.ForMathlib.Analysis.WeylIntegration.Defs
import Gln.ForMathlib.NumberTheory.SphericalFunctions.Defs

open Finset

noncomputable section

namespace Science.SphericalFunctions

section Polynomials

open MvPolynomial

variable {A : Type*} [CommRing A] {n : ℕ}

def insertPerm (p q : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquiv' p).trans (σ.optionCongr.trans (finSuccEquiv' q).symm)

def alt (f : MvPolynomial (Fin n) A) : MvPolynomial (Fin n) A :=
  ∑ w : Equiv.Perm (Fin n), Equiv.Perm.sign w • rename w f

variable (n) in
def kernel (t : A) : MvPolynomial (Fin n) A := ∏ i, ∏ j ∈ Ioi i, (X i - C t * X j)

variable (A n) in
def vdm : MvPolynomial (Fin n) A := ∏ i, ∏ j ∈ Ioi i, (X i - X j)

variable (n) in
def staircase : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (WeylIntegration.delta n i).toNat

def blockKernel (t : A) (l : Fin n → ℕ) : MvPolynomial (Fin n) A :=
  ∏ i, ∏ j ∈ Ioi i, (X i - C (if l i = l j then 0 else t) * X j)

def factorSeries (t a : A) : PowerSeries A :=
  PowerSeries.C t + PowerSeries.C (1 - t) * PowerSeries.mk fun k => a ^ k

def qValue {ι : Type*} [Fintype ι] (t : A) (x : ι → A) (s : ℕ) : A :=
  PowerSeries.coeff s (∏ i, factorSeries t (x i))

variable (n) in
def qPoly (t : A) (s : ℕ) : MvPolynomial (Fin n) A := qValue (C t) X s

def IsGradedSeries {σ : Type*} (w : σ → ℕ) (F : PowerSeries (MvPolynomial σ A)) : Prop :=
  ∀ d, IsWeightedHomogeneous w (PowerSeries.coeff d F) d

def tupleB (t : A) (l : Fin n → ℕ) : A :=
  ∏ k ∈ (univ.image l).erase 0, ∏ i ∈ range #{i | l i = k}, (1 - t ^ (i + 1))

variable (n) in
def partitions (d : ℕ) : Finset (Fin n → ℕ) := {l ∈ piAntidiag univ d | Antitone l}

def laurentX (n : ℕ) (i : Fin n) : (AddMonoidAlgebra ℂ (Fin n → ℤ))ˣ :=
  ⟨.single (Pi.single i 1) 1, .single (-Pi.single i 1) 1,
    by simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def],
    by simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]⟩

end Polynomials

section Matrices

open Matrix

variable {K : Type*} [Field K] {n : ℕ}

abbrev oneAdd (X : Matrix (Fin n) (Fin n) K) (h : X * X = 0) : GL (Fin n) K := SquareZeroUnits.oneAdd X h

end Matrices

end Science.SphericalFunctions
