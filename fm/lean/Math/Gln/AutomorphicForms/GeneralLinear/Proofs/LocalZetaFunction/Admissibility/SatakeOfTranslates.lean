import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.InducedModel.LevelOfTranslates
import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassAdmissibility.ClosureUnderAction
import Gln.AutomorphicForms.GeneralLinear.Proofs.SymmetricFunctions.HeckeCosets

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaSatakeTranslateSums
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.LocalZetaLinearCombination GeneralLinearForms.Proofs₂.LocalModelTranslateLevel GeneralLinearForms.Proofs₂.ClassClosureUnderAction

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem aJE (v : Pl k) (m : GL (Fin n) (v.adicCompletion k) →₀ ℂ) (Φ : G k n → ℂ) (g : G k n) : aJ v m Φ g = ∑ x ∈ m.support, m x * Φ (g * finitePlaceEmbedding v x) := by
  unfold aJ; rw [act_mapDomain_eq_linearCombination, Finsupp.linearCombination_apply, Finsupp.sum]; rfl

theorem satake_localMeasureAction (hcmp : AdelicAnalysis.St_cmp) (v u : Pl k) (huv : u ≠ v) (m : GL (Fin n) (v.adicCompletion k) →₀ ℂ) (Φ : G k n → ℂ) (a : Multiset ℂ) (ha : Sat u Φ a) : Sat u (aJ v m Φ) a := by
  have C := hcmp k n
  have hOn : ∀ y : GL (Fin n) (v.adicCompletion k), IsTrivialOffPlaces {v} (finitePlaceEmbedding v y) := fun y => ⟨(C.jF v y).1, fun w hw => (C.jF v y).2.2 w (by simpa using hw)⟩
  have hu : u ∉ ({v} : Finset (Pl k)) := by simpa using huv
  refine ⟨ha.1, fun κ hκ g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · rw [aJE, aJE]
    exact Finset.sum_congr rfl fun y _ => by rw [mul_assoc, ← comm_off C (hOn y) hu, ← mul_assoc, ha.2.1 κ hκ]
  · have fin := orbit_fin GeneralLinearForms.Proofs₂.SymmetricHeckeCosets.main u i ϖ hϖ hi
    have e : ∀ F : G k n → ℂ, ∀ g, hecke u (blockScalarDiagonal i ϖ) F g = ∑ h ∈ fin.toFinset, F (g * finitePlaceEmbedding u h.out) := fun F g => finsum_mem_eq_finite_toFinset_sum _ fin
    rw [e]
    simp only [aJE]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have := ha.2.2 ϖ hϖ i hi (g * finitePlaceEmbedding v y)
    rw [e] at this
    rw [← Finset.mul_sum, Finset.sum_congr rfl fun h _ => by rw [mul_assoc, ← comm_off C (hOn y) hu, ← mul_assoc], this]
    ring

end GeneralLinearForms.Proofs₂.LocalZetaSatakeTranslateSums
