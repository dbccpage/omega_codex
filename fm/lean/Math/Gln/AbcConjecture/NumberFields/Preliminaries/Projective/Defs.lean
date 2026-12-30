module
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Smooth.Basic

@[expose] public section

noncomputable section

namespace AbcNumberFields.Projective

open MvPolynomial

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

variable (B) in
def chart (y : ι → K) (c : ι) : Subalgebra B K := Algebra.adjoin B (Set.range fun a => y a / y c)

variable (B) in
def piece (y : ι → K) (m : ℕ) : Submodule B K := Submodule.span B (Set.range y) ^ m

variable (B) in
def IsGradedFamily (y : ι → K) : Prop :=
  ∀ G : MvPolynomial ι B, aeval y G = 0 → ∀ m, aeval y (homogeneousComponent m G) = 0

variable (B) in
def ChartInjective (y : ι → K) (I : Ideal B) (m : ℕ) : Prop :=
  ∀ b ∈ piece B y m, (∀ c, b / y c ^ m ∈ I • (chart B y c).toSubmodule) → b ∈ I • piece B y m

variable (B) in
def ChartSurjective (y : ι → K) (I : Ideal B) (m : ℕ) : Prop :=
  ∀ t : ι → K, (∀ c, t c ∈ chart B y c) →
    (∀ c c', t c - (y c' / y c) ^ m * t c' ∈ I • (chart B y c ⊔ chart B y c').toSubmodule) →
      ∃ b ∈ piece B y m, ∀ c, b / y c ^ m - t c ∈ I • (chart B y c).toSubmodule

variable (B ν g) in
structure Parallelism (y : ι → K) where
  deriv : Fin g → Derivation B K K
  covector : ν → Fin g → K
  volume : K
  minor : (Fin g → ν) → B
  algebraMap_minor : ∀ E, algebraMap B K (minor E) = volume * (Matrix.of fun i j => covector (E i) j).det
  span_minor : Ideal.span (Set.range minor) = ⊤
  wronskian : ∀ a b, (fun j => y b * deriv j (y a) - y a * deriv j (y b)) ∈
    Submodule.span B {v | ∃ w ∈ piece B y 2, ∃ e, v = w • covector e}
  gradient : ∀ c e, y c ^ 4 • covector e ∈
    Submodule.span B {v | ∃ w ∈ piece B y 2, ∃ a b, v = w • fun j => y b * deriv j (y a) - y a * deriv j (y b)}

namespace Parallelism

variable {y : ι → K} (P : Parallelism B ν g y)

def cofactor (E : Fin g → ν) (i j : Fin g) : K :=
  P.volume * ((Matrix.of fun i j => P.covector (E i) j).updateRow i (Pi.single j 1)).det

def field (E : Fin g → ν) (i : Fin g) : Derivation B K K := ∑ j, P.cofactor E i j • P.deriv j

def jacobian (c : ι) (I : Fin g → ι) : K := P.volume * (Matrix.of fun i j => P.deriv j (y (I i) / y c)).det

def Faithful (c : ι) : Prop :=
  ∀ (m : ℕ) (u v : Fin m → chart B y c), (∀ j, ∑ i, (u i : K) * P.deriv j (v i) = 0) →
    ∑ i, u i • KaehlerDifferential.D B (chart B y c) (v i) = 0

end Parallelism

end AbcNumberFields.Projective
