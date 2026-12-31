import Mathlib.Algebra.CharZero.Infinite
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.FieldTheory.KrullTopology
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

noncomputable section
namespace FiniteCoverTheory.Statement
open NumberField IsDedekindDomain Polynomial Filter

variable {F : Type} [Field F] [NumberField F]

variable (F) in
abbrev GaloisGroup := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F

def HasPolynomial {d : ℕ} {k : Type} [Field k] (r : GaloisGroup F → GL (Fin d) k) (v : HeightOneSpectrum (𝓞 F)) (P : k[X]) : Prop :=
  ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsPrime → 𝔓.LiesOver v.asIdeal → ∀ σ : GaloisGroup F,
    ((∀ x, σ • x - x ∈ 𝔓) → r σ = 1) ∧ ((∀ x, σ • x - x ^ v.asIdeal.absNorm ∈ 𝔓) → (r σ).1.charpoly = P)

def FrobeniusExists : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)),
  ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsPrime ∧ 𝔓.LiesOver v.asIdeal ∧
    ∃ σ : GaloisGroup F, ∀ x : 𝓞 (AlgebraicClosure F), σ • x - x ^ v.asIdeal.absNorm ∈ 𝔓

variable (α : HeightOneSpectrum (𝓞 F) → Multiset ℂ) (d a : ℕ)

def polynomial (v : HeightOneSpectrum (𝓞 F)) : ℂ[X] := ((α v).map fun z => X - C ((√(v.asIdeal.absNorm : ℝ) : ℂ) ^ a * z)).prod

def FromFiniteGroup : Prop := ∃ G : Subgroup (GL (Fin d) ℂ), Finite G ∧ ∀ᶠ v in cofinite, ∃ g ∈ G, g.1.charpoly = polynomial α 0 v

def IsWeil : Prop := ∃ E : Subfield ℂ, NumberField E ∧ ∀ᶠ v in cofinite, (∀ i, (polynomial α a v).coeff i ∈ E) ∧
  ∀ z ∈ (polynomial α a v).roots, IsIntegral ℤ z ∧ ∀ z' ∈ (minpoly ℚ z).aroots ℂ, ‖z'‖ = √(v.asIdeal.absNorm : ℝ) ^ a

def IsArtin : Prop :=
  ∃ r : GaloisGroup F →ₜ* GL (Fin d) ℂ, (Set.range r).Finite ∧ ∀ᶠ v in cofinite, HasPolynomial r v (polynomial α 0 v)

def IsCompatible : Prop := ∃ (E : Subfield ℂ) (P : HeightOneSpectrum (𝓞 F) → E[X]), NumberField E ∧
  (∀ᶠ v in cofinite, (P v).map E.subtype = polynomial α a v) ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime] (μ : E →+* PadicAlgCl ℓ),
    ∃ r : GaloisGroup F →ₜ* GL (Fin d) (PadicAlgCl ℓ), ∀ᶠ v in cofinite, HasPolynomial r v ((P v).map μ)

end FiniteCoverTheory.Statement
