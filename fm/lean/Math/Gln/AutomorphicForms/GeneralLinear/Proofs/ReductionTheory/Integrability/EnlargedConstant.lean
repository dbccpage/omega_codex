import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Integrability.BoundedTorusElements

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ReductionIntegrability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def cE (n : ℕ) (C : ℝ) : ℝ := C * (2 * Real.exp (n * Real.log 2))

theorem reduced_mul_boundedTorusElement (hl : IdeleLogNormProperties k) (C : ℝ) (p : ℕ) (t c : Fin n → (Ad k)ˣ) (h : IsBoundedTorusElement c) (ht : Rd k n C p t) :
    Rd k n (cE n C) p (t * c) := by
  intro j hj
  have h1 := ht j hj
  set s : Finset (Fin n) := Finset.univ.filter fun i => i ≤ j with hs
  have e : -((∑ i ∈ s, ln ((t * c) i)) / ((j.val : ℝ) + 1)) =
      -((∑ i ∈ s, ln (t i)) / ((j.val : ℝ) + 1)) + (∑ i ∈ s, -ln (c i)) / ((j.val : ℝ) + 1) := by
    simp only [Pi.mul_apply, hl.mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]; ring
  rw [e, hl.zr'.2]
  have e2 : ((t * c) j * (zr k (-((∑ i ∈ s, ln (t i)) / ((j.val : ℝ) + 1))) * zr k ((∑ i ∈ s, -ln (c i)) / ((j.val : ℝ) + 1)))).val =
      (t j * zr k (-((∑ i ∈ s, ln (t i)) / ((j.val : ℝ) + 1)))).val * ((c j).val * (zr k ((∑ i ∈ s, -ln (c i)) / ((j.val : ℝ) + 1))).val) := by
    simp only [Pi.mul_apply, Units.val_mul]; ring
  rw [e2]
  refine box_mul h1 (box_mul (h j).1 (box_mono ?_ (realIdele_mem_box hl _)))
  have hd : (0 : ℝ) < Module.finrank ℚ k := by exact_mod_cast Module.finrank_pos
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have b1 : ∑ i ∈ s, -ln (c i) ≤ n * (Module.finrank ℚ k * Real.log 2) := by
    calc ∑ i ∈ s, -ln (c i) ≤ ∑ i ∈ s, (Module.finrank ℚ k * Real.log 2 : ℝ) := Finset.sum_le_sum fun i _ => neg_ln_le_finrank_mul_log_two_of_Sml hl c h i
      _ = s.card * (Module.finrank ℚ k * Real.log 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ n * (Module.finrank ℚ k * Real.log 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (Finset.card_le_univ s).trans (by simp)
  have b2 : (∑ i ∈ s, -ln (c i)) / ((j.val : ℝ) + 1) ≤ n * (Module.finrank ℚ k * Real.log 2) := by
    rw [div_le_iff₀ (by positivity)]
    refine b1.trans ?_
    have : 0 ≤ (n : ℝ) * (Module.finrank ℚ k * Real.log 2) := by positivity
    nlinarith [(Nat.cast_nonneg j.val : (0 : ℝ) ≤ j.val)]
  rw [Real.exp_le_exp, div_le_iff₀ hd]
  linarith

theorem prod_decayWeight_rootCoordinate_le (N : ℕ) (M : (Ad k)ˣ) (s : Finset (Fin n)) (t c : Fin n → (Ad k)ˣ) (h : IsBoundedTorusElement c) :
    ∏ i ∈ s, gz N M (rt t i).val ≤ (4 ^ N) ^ s.card * ∏ i ∈ s, gz N M (rt (t * c) i).val := by
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => zero_le_decayWeight _ _ _) fun i _ => ?_
  rw [rootCoordinate_mul_apply, Units.val_mul]
  exact decayWeight_le_mul_of_mem_box N M _ _ (rootCoordinate_mem_box c h i)

theorem box_closed (hb : AdeleComponentProperties k) (C : ℝ) : IsClosed (box (k := k) C) := by
  have : box (k := k) C = {x | ‖pinf x‖ ≤ C} ∩ {x | IsIntegralAdele₂ x} := rfl
  rw [this]
  exact (isClosed_le (continuous_norm.comp hb.cont.1) continuous_const).inter hb.opn.1

theorem continuous_rootCoordinate (i : Fin n) : Continuous fun t : Fin n → (Ad k)ˣ => rt t i := by
  unfold rt
  split_ifs
  · exact (continuous_apply _).mul (continuous_apply _).inv
  · exact (continuous_apply _).mul continuous_const

variable [AdeleTopologyProperties k]

theorem measurableSet_reduced (hb : AdeleComponentProperties k) (hl : IdeleLogNormProperties k) (C : ℝ) (p : ℕ) : MeasurableSet {t : Fin n → (Ad k)ˣ | Rd k n C p t} := by
  apply IsClosed.measurableSet
  have : {t : Fin n → (Ad k)ˣ | Rd k n C p t} = ⋂ j : Fin n, ⋂ _ : j.val < p,
      {t | (t j * zr k (-((∑ i with i ≤ j, ln (t i)) / (j.val + 1)))).val ∈ box C} := by
    ext t; simp [Rd]
  rw [this]
  refine isClosed_iInter fun j => isClosed_iInter fun _ => (box_closed hb C).preimage ?_
  refine Units.continuous_val.comp ((continuous_apply j).mul (hl.zr'.1.comp ?_))
  exact ((continuous_finsetSum _ fun i _ => hl.cont.comp (continuous_apply i)).div_const _).neg

theorem measurable_decayWeight_rootCoordinate (hb : AdeleComponentProperties k) (N : ℕ) (M : (Ad k)ˣ) (i : Fin n) : Measurable fun t : Fin n → (Ad k)ˣ => gz N M (rt t i).val := by
  have hc : Continuous fun t : Fin n → (Ad k)ˣ => (rt t i).val := Units.continuous_val.comp (continuous_rootCoordinate i)
  unfold gz
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (hb.opn.1.preimage (continuous_const.mul hc)).measurableSet
  · exact ((((continuous_norm.comp (hb.cont.1.comp hc)).const_add 1).pow N).measurable).inv

theorem measurable_sum_logNorm (hl : IdeleLogNormProperties k) : Measurable fun t : Fin n → (Ad k)ˣ => ∑ i, ln (t i) :=
  (continuous_finsetSum _ fun i _ => hl.cont.comp (continuous_apply i)).measurable

end GeneralLinearForms.Proofs₂.ReductionIntegrability
