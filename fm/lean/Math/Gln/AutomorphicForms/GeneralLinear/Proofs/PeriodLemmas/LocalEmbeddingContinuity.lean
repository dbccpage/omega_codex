import Gln.AutomorphicForms.GeneralLinear.PeriodLemmas.FactorizableFunctions
import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.InvariantSpace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalEmbeddingContinuity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup GeneralLinearForms.LocalSphericalIntegrals GeneralLinearForms.PeriodLemmas GeneralLinearForms.Proofs₂.SmoothVectorInvariantSpace

variable {k : Type} [Field k] [NumberField k] {m n : ℕ} {d : Bool} {v : Pl k}

theorem jFin_cont (B : AdeleComponentProperties k) (v : Pl k) : Continuous (finitePlaceEmbedding (n := m) v) := by
  have hc : Continuous fun x : GL (Fin m) (v.adicCompletion k) => ((finitePlaceEmbedding v x).val : Matrix _ _ (Ad k)) := by
    refine continuous_matrix fun a b => ?_
    have : ∀ x : GL (Fin m) (v.adicCompletion k),
        (finitePlaceEmbedding v x).val a b = (1 : Matrix _ _ (Ad k)) a b + ev v (x.val a b - (1 : Matrix _ _ _) a b) := fun x => rfl
    simp only [this]
    refine continuous_const.add (((B.cont.2.2 v).2).comp ?_)
    exact (Units.continuous_val.matrix_elem a b).sub continuous_const
  refine Units.continuous_iff.2 ⟨hc, ?_⟩
  have : (fun x : GL (Fin m) (v.adicCompletion k) => ((finitePlaceEmbedding v x)⁻¹ : G k m).val) = fun x => (finitePlaceEmbedding v x⁻¹ : G k m).val := by
    ext1 x; rw [map_inv]
  rw [this]
  exact hc.comp continuous_inv

end GeneralLinearForms.Proofs₂.LocalEmbeddingContinuity
