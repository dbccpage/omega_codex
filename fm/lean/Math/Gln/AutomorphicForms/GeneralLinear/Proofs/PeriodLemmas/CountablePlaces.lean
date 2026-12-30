import Gln.AutomorphicForms.GeneralLinear.PeriodLemmas.FactorizableFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.CountablePlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.PeriodLemmas

theorem countable_places (k : Type) [Field k] [NumberField k] : Countable (Pl k) := by
  have h : Function.Injective (fun v : Pl k => v.asIdeal) := fun a b e => HeightOneSpectrum.ext e
  have hc : Countable (Ideal (𝓞 k)) := by
    rw [← Set.countable_univ_iff]
    have : (Set.univ : Set (Ideal (𝓞 k))) = ⋃ n : ℕ, {I | Ideal.absNorm I = n} := by ext; simp
    rw [this]
    exact Set.countable_iUnion fun n => (Ideal.finite_setOfPred_absNorm_eq n).countable
  exact h.countable

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {ι : Type} [Fintype ι]

end GeneralLinearForms.Proofs₂.CountablePlaces
