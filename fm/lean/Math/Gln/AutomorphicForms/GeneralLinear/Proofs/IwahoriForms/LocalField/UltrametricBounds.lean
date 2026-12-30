import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.LocalField.ValuationNorm

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalUltrametricBounds
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.IwahoriForms
open GeneralLinearForms.Proofs₂.IwahoriBlockMatrices (mk mk_cc mk_cl mk_lc blockMatrix_last_last col_val vlt)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {m : ℕ}

theorem add_lt (Bs : AdeleComponentProperties k) {s t : v.adicCompletion k} (hs : ‖s‖ < 1) (ht : ‖t‖ < 1) : ‖s + t‖ < 1 :=
  lt_of_le_of_lt (((Bs.nrm v s).2.2 t).2) (max_lt hs ht)
theorem norm_sum_lt_one_adicCompletion (Bs : AdeleComponentProperties k) {ι : Type} (s : Finset ι) (f : ι → v.adicCompletion k) (h : ∀ i ∈ s, ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ < 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add_lt Bs (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem mul_lt {s t : v.adicCompletion k} (hs : ‖s‖ ≤ 1) (ht : ‖t‖ < 1) : ‖s * t‖ < 1 := by
  rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs) ht

end GeneralLinearForms.Proofs₂.LocalUltrametricBounds
