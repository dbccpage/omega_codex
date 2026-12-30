import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.TorusIntegral.RootCoordinates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TorusIntegralRootProduct
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k]

theorem decayWeight_nonneg_adele (N : ℕ) (M : (Ad k)ˣ) (a : Ad k) : 0 ≤ gz N M a := by
  unfold gz; split
  · positivity
  · exact le_rfl
theorem gz_antitone_exponent {N N' : ℕ} (h : N ≤ N') (M : (Ad k)ˣ) (a : Ad k) : gz N' M a ≤ gz N M a := by
  unfold gz; split
  · exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith [norm_nonneg (pinf a)]) h)
  · exact le_rfl
theorem measurable_decayWeight_units (hb : AdeleComponentProperties k) (N : ℕ) (M : (Ad k)ˣ) : Measurable (fun a : (Ad k)ˣ => gz N M a.val) := by
  unfold gz
  refine Measurable.ite ?_ ?_ measurable_const
  · have : Continuous fun a : (Ad k)ˣ => M.val * a.val := continuous_const.mul Units.continuous_val
    exact (hb.opn.isOpen.preimage this).measurableSet
  · exact (((continuous_const.add (hb.cont.1.comp Units.continuous_val).norm).pow N).inv₀
      (fun a => (pow_pos (by linarith [norm_nonneg (pinf a.val)] : (0 : ℝ) < 1 + ‖pinf a.val‖) N).ne')).measurable
theorem logNorm_finset_prod (hl : IdeleLogNormProperties k) {ι : Type} (s : Finset ι) (b : ι → (Ad k)ˣ) : ln (∏ j ∈ s, b j) = ∑ j ∈ s, ln (b j) := by
  induction s using Finset.induction_on with
  | empty =>
    have := hl.mul 1 1
    simp at this; simpa using this
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, hl.mul, ih]

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_z1 → St_tor0 := by
  intro hb hl hz k _ _ _ n σ hσ
  let e : Fin n → ℝ := fun i => σ - ((n : ℝ) - 1 - 2 * i.val)
  let s : Fin n → ℝ := fun j => ∑ i : Fin n with i.val ≤ j.val, e i
  have he : ∀ i, 1 < e i := fun i => by
    have : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    simp only [e]; linarith
  have hs : ∀ j, 1 < s j := fun j => lt_of_lt_of_le (he j)
    (Finset.single_le_sum (f := e) (fun i _ => by linarith [he i]) (by simp))
  choose N hN using fun j => hz k (s j) (hs j)
  refine ⟨∑ j, N j, fun M => ?_⟩
  let f : Fin n → (Ad k)ˣ → ℝ≥0∞ := fun j a => ENNReal.ofReal (gz (∑ j, N j) M a.val * Real.exp (s j * ln a))
  have hfm : ∀ j, Measurable (f j) := fun j =>
    ((measurable_decayWeight_units (hb k) _ M).mul (Real.measurable_exp.comp (measurable_const.mul (hl k).cont.measurable))).ennreal_ofReal
  have hfin : ∀ j, ∫⁻ a, f j a ∂Measure.haar < ⊤ := fun j => lt_of_le_of_lt
    (lintegral_mono fun a => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (gz_antitone_exponent (Finset.single_le_sum (f := N) (fun i _ => Nat.zero_le _) (Finset.mem_univ j)) M a.val) (Real.exp_pos _).le)) (hN j M)
  have key : ∀ t : Fin n → (Ad k)ˣ, ENNReal.ofReal ((∏ i, gz (∑ j, N j) M (rt t i).val) *
      Real.exp (∑ i, (σ - ((n : ℝ) - 1 - 2 * i.val)) * ln (t i))) = ∏ i, f i (rt' t i) := by
    intro t
    have h0 : ∀ i : Fin n, ln (t i) = ∑ j : Fin n with i.val ≤ j.val, ln (rt' t j) := by
      intro i
      rw [← logNorm_finset_prod (hl k)]
      have := prod_rootCoordinate_eq t (n - i.val) i.val (by omega)
      unfold P at this; rw [this]; simp [T]
    have h1 : ∑ i, (σ - ((n : ℝ) - 1 - 2 * i.val)) * ln (t i) = ∑ j, s j * ln (rt' t j) := by
      simp only [s, e]
      simp_rw [h0, Finset.mul_sum, Finset.sum_mul, Finset.sum_filter]
      rw [Finset.sum_comm]
    rw [h1, Real.exp_sum, ← Finset.prod_mul_distrib, ENNReal.ofReal_prod_of_nonneg
      (fun i _ => mul_nonneg (decayWeight_nonneg_adele _ _ _) (Real.exp_pos _).le)]
    rfl
  simp_rw [key]
  exact core Measure.haar f hfm hfin

end GeneralLinearForms.Proofs₂.TorusIntegralRootProduct
