import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

namespace GaussianCohomology.Weil

open MvPolynomial

variable {k ι : Type} [Field k]

structure SmoothEquations (S : Set (MvPolynomial ι k)) (c : ℕ) : Prop where
  homogeneous : ∀ f ∈ S, ∃ n, f.IsHomogeneous n
  jacobian (x : ι → AlgebraicClosure k) : x ≠ 0 → (∀ f ∈ S, aeval x f = 0) →
    ∃ f : Fin c → MvPolynomial ι k, (∀ i, f i ∈ S) ∧
      LinearIndependent (AlgebraicClosure k) (fun i j => aeval x (pderiv j (f i))) ∧
      ∀ g ∈ S, ∃ u, aeval x u ≠ 0 ∧ u * g ∈ Ideal.span (.range f)

def points (S : Set (MvPolynomial ι k)) (K : Type) [Field K] [Algebra k K] : Set (Projectivization K (ι → K)) :=
  {x | ∀ f ∈ S, aeval x.rep f = 0}

def RiemannHypothesis : Prop :=
  ∀ (k : Type) [Field k] [Finite k] (d c : ℕ) (S : Set (MvPolynomial (Fin (d + c + 1)) k)), SmoothEquations S c →
    ∃ P : ℕ → Polynomial ℤ, (∀ j, (P j).Monic ∧ ∀ α ∈ (P j).aroots ℂ, ‖α‖ ^ 2 = Nat.card k ^ j) ∧
      ∀ (K : Type) [Field K] [Finite K] [Algebra k K], ((points S K).ncard : ℂ) =
        ∑ j ∈ .range (2 * d + 1), (-1) ^ j * (((P j).aroots ℂ).map (· ^ Module.finrank k K)).sum

variable (S : Set (MvPolynomial ι k))

abbrev ring := MvPolynomial ι k ⧸ Ideal.span S

structure Sheaf where
  M : Type
  [group : AddCommGroup M] [base : Module k M] [module : Module (ring S) M] [tower : IsScalarTower k (ring S) M] [finite : Module.Finite (ring S) M]
  part : ℤ → Submodule k M
  graded : DirectSum.IsInternal part
  shift (i : ι) {t : ℤ} {m : M} : m ∈ part t → (Ideal.Quotient.mk _ (X i) : ring S) • m ∈ part (t + 1)

attribute [instance] Sheaf.group Sheaf.base Sheaf.module Sheaf.tower Sheaf.finite

variable {S}

def Sheaf.IsBundle (E : Sheaf S) : Prop := ∀ i P, Ideal.Quotient.mk _ (X i) ∉ P.asIdeal → P ∈ Module.freeLocus (ring S) E.M

noncomputable def hilbert (E F : Sheaf S) (t : ℤ) : ℕ :=
  Module.finrank k (Submodule.span k {x | ∃ a b, ∃ m ∈ E.part a, ∃ n ∈ F.part b, a + b = t ∧ m ⊗ₜ[ring S] n = x})

structure Additive (μ : Sheaf S → ℤ → ℝ) : Prop where
  null (E a) : (∀ᶠ t in Filter.atTop, E.part t = ⊥) → μ E a = 0
  exact (E F G : Sheaf S) (a b c) (u : E.M →ₗ[ring S] F.M) (v : F.M →ₗ[ring S] G.M) : Function.Injective u → Function.Exact u v → Function.Surjective v →
    (∀ t, Set.MapsTo u (E.part (t + a)) (F.part (t + b)) ∧ Set.MapsTo v (F.part (t + b)) (G.part (t + c))) → μ F b = μ E a + μ G c

def HodgeSign : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (n m c : ℕ) (S : Set (MvPolynomial (Fin (n + 2 * m + c + 1)) k)), SmoothEquations S c →
    ∀ (r : ℕ) (E : Fin r → Sheaf S) (x : Fin r → ℝ), (∀ i, (E i).IsBundle) →
      (∀ μ, Additive μ → (fwdDiff 1)^[n + 1] (fun t => ∑ i, x i * μ (E i) t) 0 = 0) →
        ∀ᶠ t in Filter.atTop, 0 ≤ (-1) ^ m * (fwdDiff 1)^[n] (fun t => ∑ i, ∑ j, x i * x j * hilbert (E i) (E j) t) t

end GaussianCohomology.Weil
