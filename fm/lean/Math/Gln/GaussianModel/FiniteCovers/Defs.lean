import Gln.GaussianModel.Foundations.Flow.LieNoSmallSubgroups
import Gln.GaussianModel.Foundations.Flow.HaarVolume
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.OpenSubgroup

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations Filter
open scoped ComplexConjugate

class Linear (Z : Flow) where
  d : ℕ
  π : Z →ₜ* Matrix.unitaryGroup (Fin d) ℂ
  π_real (t) : π (Z.real t) = 1
  dist_eq (x y : Z) : dist x y = max |Z.pos x - Z.pos y| √(∑ i, ∑ j, ‖(π x).1 i j - (π y).1 i j‖ ^ 2)

structure Local (Z : Flow) where
  good : Set Nat.Primes
  eventually_good : ∀ᶠ p in cofinite, p ∈ good
  cls : Nat.Primes → Z
  pos_cls (p) : Z.pos (cls p) = Real.log p
  ι : ℂˣ →ₜ* Z
  pos_ι (u) : Z.pos (ι u) = Real.log (‖u.1‖ ^ 2)

variable {Z : Flow}

def Local.IsPower (Λ : Local Z) (p : Nat.Primes) (z : Z) : Prop := ∃ r > 0, IsConj (Λ.cls p ^ (r : ℕ)) z

structure Rep (Z : Flow) where
  H : OpenSubgroup Z
  d : ℕ
  ρ : H →ₜ* Matrix.unitaryGroup (Fin d) ℂ
  ρ_real (t) (h : Z.real t ∈ H) : ρ ⟨_, h⟩ = 1
  a : ℕ

namespace Rep
variable (R : Rep Z) (Λ : Local Z)

open Classical in
def Θ (z : Z) : Matrix (Fin R.d) (Fin R.d) ℂ := if h : z ∈ R.H then (Real.exp (R.a * Z.pos z / 2) : ℂ) • (R.ρ ⟨z, h⟩).1 else 0

def tr (z : Z) : ℂ := (R.Θ z).trace

def IsAlgebraic (ι : ℂˣ →ₜ* Z) : Prop :=
  ∀ g, ∃ h : Fin R.d → ℕ, (∀ i, h i ≤ R.a) ∧ ∀ u, R.tr (g * ι u * g⁻¹) = ∑ i, u.1 ^ h i * conj u.1 ^ (R.a - h i)

structure IsReal : Prop where
  mem (z) : z ∈ R.H
  im (z) : (R.tr z).im = 0

def IsRational : Prop := ∃ E : Subfield ℂ, NumberField E ∧ ∀ p ∈ Λ.good, ∀ z, Λ.IsPower p z → R.tr z ∈ E

def IsIntegral : Prop := ∀ p ∈ Λ.good, ∀ z, Λ.IsPower p z → ∀ α ∈ (R.Θ z).charpoly.roots, _root_.IsIntegral ℤ α

def IsBounded : Prop := ∃ C : ℝ, ∀ᶠ p in cofinite, ∀ z, Λ.IsPower p z → ∀ α ∈ (R.Θ z).charpoly.roots,
  ∀ α' ∈ (minpoly ℚ α).aroots ℂ, ‖α'‖ ≤ Real.exp (C * Z.pos z)

def IsPure : Prop := ∀ᶠ p in cofinite, ∀ z, Λ.IsPower p z → ∀ α ∈ (R.Θ z).charpoly.roots, ∀ α' ∈ (minpoly ℚ α).aroots ℂ, ‖α'‖ = ‖α‖

structure IsWeil : Prop where
  rational : R.IsRational Λ
  integral : R.IsIntegral Λ
  pure : R.IsPure Λ

end Rep
end FiniteCoverTheory
