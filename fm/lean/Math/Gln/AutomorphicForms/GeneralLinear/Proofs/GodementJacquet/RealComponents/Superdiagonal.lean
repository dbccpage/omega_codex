import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.RealComponents.AdditiveCharacterProduct

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.WhittakerCharacterFactorisation
open GeneralLinearForms.Proofs₂
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def realComponentRingHom [IsTotallyReal k] (τ : k →+* ℂ) : Ad k →+* ℝ :=
  (Pi.evalRingHom _ ⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩).comp ((RingHom.fst _ _).comp pinf)

theorem gr_def [IsTotallyReal k] (τ : k →+* ℂ) : (gr τ : G k n →* GL (Fin n) ℝ) = GeneralLinearGroup.map (realComponentRingHom τ) := rfl

theorem gr_uni [IsTotallyReal k] (τ : k →+* ℂ) {y : G k n} (hy : Uni y) : Uni (gr τ y) := by
  rw [gr_def]; exact UnipotentFamily.uni_map _ hy

theorem gr_sup [IsTotallyReal k] (τ : k →+* ℂ) (y : G k n) :
    sup 0 (gr τ y) = (pinf (sup 0 y)).1 ⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩ := by
  rw [gr_def, sup_map]; rfl

end
