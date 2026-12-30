import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.Statement


noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots
namespace IdeleDivisorFiniteness

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]
def IsBasicWhittakerData (d : AD l ka K) : Prop :=
  d.p.Prime ∧ l ≠ d.p ∧ d.v (d.p : PadicAlgCl l) < 1 ∧ Finite ka ∧ CharP ka d.p ∧
    B.IsFunField ka K ∧ WeilDifferentialData ka K d.g d.K0 d.om ∧ d.ψ ≠ 1 ∧ (∀ V, B.IsUnif V (d.pi V : K)) ∧
    d.x0.deg = 1 ∧ True ∧ True ∧ DivisorPlaceFiniteness ka K ∧ FunctionFieldBasicProperties ka K

variable (ka) in
def A0L : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K]
  (d : AD l ka K), IsBasicWhittakerData d → A0P d
def WeylRelationForBasicData : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K]
  (d : AD l ka K), IsBasicWhittakerData d → WeylRelatesIdeleBalls d
def SvL : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K]
  (d : AD l ka K), IsBasicWhittakerData d → SvP d
def A4L : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K]
  (d : AD l ka K), IsBasicWhittakerData d → WhittakerInversionFormula d
end IdeleDivisorFiniteness
end FunctionFieldLFunctionRoots
end G
end PadicSections
