import Gln.AutomorphicForms.GeneralLinear.WeightedTestVectors.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.PairIntegral.UnequalRankTower
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.ScalarMatrices

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestVectorConstantForm
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.WeightedTestVectors GeneralLinearForms.Proofs₂.PairIntegralUnequalRank

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k]

def constantOneGLOne (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] : AdelicBoundedContinuous k 1 := BoundedContinuousFunction.const _ 1

theorem constantOneGLOne_apply (g : G k 1) : constantOneGLOne k g = 1 := rfl

theorem in_constantOneGLOne (hpl : TwistsAndConjugates.UniformiserAndDetCompatibility) (S : Set (Pl k)) : In 1 S (fun _ => {1}) (constantOneGLOne k) := by
  refine ⟨⟨fun γ g _ => rfl, fun i h0 h1 => by omega⟩, fun z g => by simp [constantOneGLOne_apply], fun v _ => ?_⟩
  refine ⟨Multiset.card_singleton _, fun x _ g => rfl, fun ϖ _ i hi g => ?_⟩
  have hp := (hpl k 1 v).2.2.2.2.2 (constantOneGLOne k) ϖ (fun x _ g => rfl) g
  interval_cases i
  · rw [hp.2, GeneralLinearForms.Proofs₂.TwistCentralCharacter.esymm_zero']; simp
  · rw [hp.1, GeneralLinearForms.Proofs₂.TwistCentralCharacter.esymm_single]; simp [constantOneGLOne_apply]

theorem ten_singleton_one (a : Multiset ℂ) : ten a {1} = a := by
  simp only [ten, Multiset.map_singleton, mul_one]
  rw [Multiset.bind_singleton, Multiset.map_id']

end GeneralLinearForms.Proofs₂.TestVectorConstantForm
