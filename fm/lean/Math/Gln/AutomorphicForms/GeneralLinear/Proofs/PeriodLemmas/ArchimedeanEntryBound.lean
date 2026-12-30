import Gln.AutomorphicForms.GeneralLinear.PeriodLemmas.FactorizableFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanEntryBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.SpinorDefinitions

variable {k : Type} [Field k] [NumberField k] {m : ℕ} {v : Pl k}

def mb (A : Matrix (Fin m) (Fin m) (v.adicCompletion k)) (r : ℝ) : Prop := ∀ a b, ‖A a b‖ ≤ r
theorem mb.add {A B : Matrix (Fin m) (Fin m) (v.adicCompletion k)} {r} (h : mb A r) (h' : mb B r) : mb (A + B) r := fun a b =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h a b) (h' a b))
theorem mb.mul {A B : Matrix (Fin m) (Fin m) (v.adicCompletion k)} {r s} (h : mb A r) (h' : mb B s) : mb (A * B) (r * s) := fun a b =>
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ((norm_nonneg _).trans (h a b)) ((norm_nonneg _).trans (h' a b)))
    fun c _ => norm_mul_le_of_le (h a c) (h' c b)
theorem entryBound_one_one : mb (1 : Matrix (Fin m) (Fin m) (v.adicCompletion k)) 1 := fun a b => by rw [Matrix.one_apply]; split_ifs <;> simp

theorem norm_one_EE_le_one : ‖(1 : EE k)‖ ≤ 1 := by
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp
  · exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp

theorem mat_one_le : ‖(1 : Matrix (Fin m) (Fin m) (EE k))‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.linfty_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => norm_one_EE_le_one

theorem ent_le (A : Matrix (Fin m) (Fin m) (EE k)) (i j : Fin m) : ‖A i j‖ ≤ ‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h1 : ‖A i j‖₊ ≤ ∑ j', ‖A i j'‖₊ :=
    Finset.single_le_sum (f := fun j' => ‖A i j'‖₊) (fun _ _ => zero_le) (Finset.mem_univ j)
  have h2 : ∑ j', ‖A i j'‖₊ ≤ Finset.univ.sup fun i => ∑ j', ‖A i j'‖₊ :=
    Finset.le_sup (f := fun i => ∑ j', ‖A i j'‖₊) (Finset.mem_univ i)
  exact_mod_cast h1.trans h2

theorem bd (y : GL (Fin m) (EE k)) (hy : ‖y.val - 1‖ ≤ 1 / 2) (a b : Fin m) : ‖y.val a b‖ ≤ 2 ∧ ‖y.inv a b‖ ≤ 2 := by
  have h1 := mat_one_le (k := k) (m := m)
  refine ⟨(ent_le _ a b).trans ?_, (ent_le _ a b).trans ?_⟩
  · calc ‖y.val‖ = ‖(y.val - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖y.val - 1‖ + ‖(1 : Matrix (Fin m) (Fin m) (EE k))‖ := norm_add_le _ _
      _ ≤ 2 := by linarith
  · have e : y.inv = 1 - (y.val - 1) * y.inv := by rw [sub_mul, y.val_inv, one_mul, sub_sub_cancel]
    have h2 : ‖y.inv‖ ≤ ‖(1 : Matrix (Fin m) (Fin m) (EE k))‖ + ‖y.val - 1‖ * ‖y.inv‖ :=
      calc ‖y.inv‖ = ‖1 - (y.val - 1) * y.inv‖ := congrArg _ e
        _ ≤ ‖(1 : Matrix (Fin m) (Fin m) (EE k))‖ + ‖(y.val - 1) * y.inv‖ := norm_sub_le _ _
        _ ≤ _ := by gcongr; exact Matrix.linfty_opNorm_mul _ _
    nlinarith [norm_nonneg y.inv, norm_nonneg (y.val - 1)]

end GeneralLinearForms.Proofs₂.ArchimedeanEntryBound
