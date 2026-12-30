import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.Statement

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def WhittakerFiniteValuesAtDivisor (d : AD l ka K) : Prop :=
  ∀ D : B.HDiv ka K, ∃ S : Finset (PadicAlgCl l), ∀ ξ : B.HPlace ka K → K, WhittakerSum d D ξ ∈ S

def WhittakerVanishesHighDegree (d : AD l ka K) : Prop :=
  ∀ (D : B.HDiv ka K) (ξ : B.HPlace ka K → K), 2 * d.g - 2 < D.deg → WhittakerSum d D ξ = 0

def WhittakerFiniteValuesAboveDegree (d : AD l ka K) : Prop :=
  ∀ lo : ℤ, ∃ S : Finset (PadicAlgCl l), ∀ (D : B.HDiv ka K) (ξ : B.HPlace ka K → K),
    lo ≤ D.deg → WhittakerSum d D ξ ∈ S

def WhittakerLowDegreeReduction (d : AD l ka K) : Prop :=
  ∀ (D : B.HDiv ka K), ∀ ξ ∈ PadicSections.K.RepartitionSpace ka K, D.deg < -(2 * d.g) →
    ∃ (D' : B.HDiv ka K) (ξ' : B.HPlace ka K → K), -(2 * d.g) ≤ D'.deg ∧ WhittakerSum d D ξ = WhittakerSum d D' ξ'

def BallRationalApproximation (d : AD l ka K) : Prop :=
  ∀ (D : B.HDiv ka K), ∀ ξ ∈ PadicSections.K.RepartitionSpace ka K, ∀ j : ℤ, D.deg + j < 0 → 2 * d.g - 2 - D.deg < 2 * j →
    ∃ a : K, a ≠ 0 ∧ a ∈ B.LSp (Finsupp.single d.x0 j) ∧
      ∃ b : K, a • ξ - PadicSections.K.PrincipalRepartition ka b ∈ PadicSections.K.RrA (D + Finsupp.single d.x0 j)

theorem phFin_of_lowDegreeReduction (d : AD l ka K) (hb : WhittakerFiniteValuesAboveDegree d) (hl : WhittakerLowDegreeReduction d) : PhFin d := by
  obtain ⟨S, hS⟩ := hb (-(2 * d.g))
  refine ⟨S, fun D ξ hξ => ?_⟩
  by_cases h : D.deg < -(2 * d.g)
  · obtain ⟨D', ξ', h1, h2⟩ := hl D ξ hξ h
    rw [h2]; exact hS D' ξ' h1
  · exact hS D ξ (not_lt.1 h)

end FunctionFieldLFunctionRoots
end G
end PadicSections
