import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Topology.Algebra.MvPolynomial
import Gln.GaussianModel.MaassForms.AdicConstants.Scale
import Gln.GaussianModel.Ramanujan.Variety.Koszul.Complex

noncomputable section
namespace Arakelov
open MvPolynomial Filter Finset

structure Locus (σ ι A : Type) [CommRing A] [Algebra ℂ A] where
  block : σ → ι
  points : Set (σ → ℂ)
  reduce : MvPolynomial σ ℂ →ₐ[ℂ] A
  surjective : Function.Surjective reduce
  reduce_eq_zero {f} : reduce f = 0 ↔ ∀ v ∈ points, eval v f = 0
  mem_points {v} : v ∈ points ↔ (∀ i, ∃ s, block s = i ∧ v s ≠ 0) ∧ ∀ f, reduce f = 0 → eval v f = 0
  smul_mem {v} {t : ι → ℂ} : v ∈ points → (∀ i, t i ≠ 0) → t ∘ block * v ∈ points

abbrev MetrisedLineBundle (σ ι : Type) := (ι → ℚ) × ((σ → ℂ) → ℝ)

namespace MetrisedLineBundle
variable {σ ι : Type}

@[simps -fullyApplied] def unit : MetrisedLineBundle σ ι := (fun _ => 1, fun _ => 0)

@[simps -fullyApplied] def const (c : ℝ) : MetrisedLineBundle σ ι := (0, fun _ => c)
end MetrisedLineBundle

namespace Locus
variable {σ ι A : Type} [Fintype σ] [DecidableEq ι] [CommRing A] [Algebra ℂ A] (Y : Locus σ ι A)

def square (v : σ → ℂ) (i : ι) : ℝ := ∑ s with Y.block s = i, ‖v s‖ ^ 2

def sphere : Set (σ → ℂ) := {v ∈ Y.points | ∀ i, Y.square v i = 1}

def value {v} (h : v ∈ Y.points) : A →ₐ[ℂ] ℂ := Y.reduce.liftOfSurjective Y.surjective (aeval v) fun _ m => Y.reduce_eq_zero.1 m v h

@[simp] theorem value_reduce {v} (h : v ∈ Y.points) (f) : Y.value h (Y.reduce f) = eval v f := AlgHom.liftOfSurjective_apply ..

def ev (v : Y.sphere) : A →ₐ[ℂ] ℂ := Y.value v.2.1

@[simp] theorem ev_reduce (v f) : Y.ev v (Y.reduce f) = eval v f := Y.value_reduce ..

abbrev forms (a : ι → ℚ) := weightedHomogeneousSubmodule ℂ (fun s => Pi.single (Y.block s) 1) a

def deg (a : ι → ℚ) : Submodule ℂ A := (Y.forms a).map Y.reduce.toLinearMap

structure Sec (D : MetrisedLineBundle σ ι) (f : A) : Prop where
  mem : f ∈ Y.deg D.1
  le (v) : ‖Y.ev v f‖ ≤ Real.exp (D.2 v)

structure IsBase {κ : Type} (D : MetrisedLineBundle σ ι) (e : ℝ) (s : κ → A) : Prop where
  sec (k) : Y.Sec D (s k)
  large (v) : ∃ k, Real.exp (D.2 v.1 - e) ≤ ‖Y.ev v (s k)‖

structure Positive (D : MetrisedLineBundle σ ι) : Prop where
  nonneg : 0 ≤ D.1
  base : ∀ ε > 0, ∃ m : ℕ, 0 < m ∧ ∃ (κ : Type) (_ : Finite κ) (s : κ → A), Y.IsBase (m • D) (m * ε) s

variable {τ : Maass.Scale} {r : ℕ}

def Small (D : MetrisedLineBundle σ ι) (f : τ → A) : Prop := ∀ ε > 0, ∀ᶠ i in τ.𝒰, Y.Sec (τ.N i • (D + .const ε)) (f i)

structure IsAxes (x : Fin (r + 1) → τ → A) : Prop where
  small (j) : Y.Small .unit (x j)
  exact {D} : Y.Positive (D - .unit) → ∀ ε > 0, ∀ᶠ i in τ.𝒰, ∀ c : Finset (Fin (r + 1)) → A,
    (∀ U, Y.Sec (τ.N i • (D + #U • .unit)) (c U)) → RamanujanBound.Koszul.d (x · i) c = 0 →
      ∃ b : Finset (Fin (r + 1)) → A, (∀ U, Y.Sec (τ.N i • (D + #U • .unit + .const ε)) (b U)) ∧ RamanujanBound.Koszul.d (x · i) b = c

end Locus
end Arakelov
