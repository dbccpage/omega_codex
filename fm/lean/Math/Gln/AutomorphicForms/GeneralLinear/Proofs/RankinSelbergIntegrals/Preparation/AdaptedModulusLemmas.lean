import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.Integrals
import Gln.AutomorphicForms.GeneralLinear.TwistsAndConjugates.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.BasePointTorusElement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergAdaptedModulus
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.Proofs₂.WhittakerBasePoint

theorem integral_natCast_adele {k : Type} [Field k] [NumberField k] (hb : AdeleComponentProperties k) (m : ℕ) : IsIntegralAdele₂ (m : Ad k) := by
  have := (hb.alg (m : k)).2.2.2 ⟨m, by simp⟩
  simpa using this

theorem sum_le_of_supp {α : Type} (S T : Finset α) (f : α → ℝ) (h0 : ∀ v, 0 ≤ f v) (h1 : ∀ v ∉ T, f v = 0) :
    ∑ v ∈ S, f v ≤ ∑ v ∈ T, f v := by
  rw [← Finset.sum_filter_of_ne (p := fun v => v ∈ T) (fun v _ hv => by by_contra h; exact hv (h1 v h))]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => (Finset.mem_filter.1 hv).2) (fun v _ _ => h0 v)

theorem mul_mul_le_one_of_le_one (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ha1 : a ≤ 1) (hb1 : b ≤ 1) (hc1 : c ≤ 1) :
    a * b * c ≤ 1 :=
  mul_le_one₀ (mul_le_one₀ ha1 hb hb1) hc hc1

theorem neg_log_nonneg_of_le_one (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ -Real.log x :=
  neg_nonneg.2 (Real.log_nonpos h0 h1)

end GeneralLinearForms.Proofs₂.RankinSelbergAdaptedModulus
