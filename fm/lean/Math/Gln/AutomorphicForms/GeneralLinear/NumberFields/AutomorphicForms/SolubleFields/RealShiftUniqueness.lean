import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.QuarticConverseTheorem.ExplicitFormulaSteps

open Filter Topology Complex MeasureTheory
open GaussianFoundations.Zeros QuaternionForms
open scoped ComplexConjugate

noncomputable section
namespace GeneralLinearForms.OneLevel.Gamma
open QuaternionForms.Factors GaussianFoundations.Lie
open GeneralLinearForms.Converse (dec)

instance instIsClosedElemQuaternionRealS3CoeSubgroupPin : IsClosed (Spin.pin : Set S3) := Spin.isClosed_pin
instance instCompactSpaceSubtypeElemQuaternionRealS3MemSubgroupPin : CompactSpace Spin.pin := isCompact_iff_compactSpace.1 Spin.isClosed_pin.isCompact

def pol (x : ℝ × Spin.pin) : WeilReal := polar (Multiplicative.ofAdd x.1, x.2)

theorem coe_pol (x : ℝ × Spin.pin) : (((pol x : WeilReal) : (Quaternion ℝ)ˣ) : Quaternion ℝ) = Real.exp (x.1 / 2) • ((x.2 : S3) : Quaternion ℝ) :=
  coe_polar _
theorem pos_pol (x : ℝ × Spin.pin) : WeilReal.pos (pol x) = x.1 := pos_eq (coe_pol x)

def hp : Measure Spin.pin := Measure.haarMeasure ⊤
instance : hp.IsHaarMeasure := by unfold hp; infer_instance
instance : IsProbabilityMeasure hp := ⟨by simpa [hp] using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts Spin.pin))⟩
theorem map_hp : hp.map Subtype.val = haarOn Spin.pin := by
  simpa using map_eq_haarOn hp Spin.pin.subtype continuous_subtype_val

theorem phase_pol (x : ℝ × Spin.pin) : WeilReal.phase (pol x) = ((x.2 : S3) : Quaternion ℝ).re + ((x.2 : S3) : Quaternion ℝ).imI * I := phase_eq (coe_pol x)

theorem pow_four (ξ : ℝ) : Real.exp (-ξ / 2) ^ 4 = Real.exp (-2 * ξ) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

def Mean (χ : WeilReal → ℂ) (μ : Multiset ℂ) : Prop := Continuous (fun x => χ (pol x)) ∧
  ∀ ξ > 0, ∫ q : Spin.pin, χ (pol (ξ, q)) * weight ξ q ∂hp = dec μ ξ * ((1 - Real.exp (-2 * ξ))⁻¹ : ℝ)

theorem mean_of {χ : WeilReal → ℂ} {μ : Multiset ℂ} (β : ℝ) {f : S3 → ℝ} (hf : Continuous f) (n : ℕ) (a b : ℝ)
    (h : ∀ x, χ (pol x) = exp (β * x.1 * I) * f x.2) (ha : ∀ z : Circle, f (Spin.ofCircle z) = a * ((z : ℂ) ^ n).re) (hb : ∀ z : Circle, f (S3.J * Spin.ofCircle z) = b)
    (hd : ∀ ξ > 0, dec μ ξ = exp (β * ξ * I) * ((a * Real.exp (-ξ / 2) ^ n * (1 + Real.exp (-ξ / 2) ^ 2) + b * (1 - Real.exp (-ξ / 2) ^ 2)) / 2 : ℝ)) : Mean χ μ := by
  refine ⟨?_, fun ξ hξ => ?_⟩
  · simp_rw [h]; fun_prop
  have m := mean_pin hξ hf ha hb
  dsimp only at m
  rw [← map_hp, integral_map continuous_subtype_val.measurable.aemeasurable (hf.fun_mul (continuous_weight hξ)).aestronglyMeasurable, pow_four] at m
  simp_rw [h, mul_assoc (exp _), ← ofReal_mul (f _)]
  rw [integral_const_mul, integral_complex_ofReal, m, hd ξ hξ]
  simp only [ofReal_mul, mul_assoc]

theorem circ (z : Circle) : ((Spin.ofCircle z : S3) : Quaternion ℝ).re + ((Spin.ofCircle z : S3) : Quaternion ℝ).imI * I = z := by
  rw [Spin.coe_ofCircle]; simp

theorem mean {χ μ} (h : FiniteCoverTheory.HasShifts χ μ) : Mean χ μ := by
  have cr : Continuous fun q : S3 => ((q : Quaternion ℝ).re : ℂ) + (q : Quaternion ℝ).imI * I :=
    (continuous_ofReal.comp (Quaternion.continuous_re.comp continuous_subtype_val)).add
      ((continuous_ofReal.comp (Quaternion.continuous_imI.comp continuous_subtype_val)).mul continuous_const)
  induction h with
  | zero => exact ⟨continuous_const, fun ξ _ => by simp [dec]⟩
  | one β =>
    refine mean_of β (f := fun _ => 1) continuous_const 0 1 1 (fun x => by simp [pos_pol]) (by simp) (by simp) fun ξ hξ => ?_
    rw [dec, Multiset.map_singleton, Multiset.sum_singleton, decay_eq hξ 0 β (by simp)]
    push_cast; ring
  | sign β =>
    refine mean_of β (f := fun q => 2 * ‖((q : Quaternion ℝ).re : ℂ) + (q : Quaternion ℝ).imI * I‖ - 1) (by fun_prop) 0 1 (-1) (fun x => ?_)
      (fun z => by simp only [circ]; simp; norm_num) (fun z => by simp) fun ξ hξ => ?_
    · simp only [pos_pol, phase_pol]
      congr 1
      obtain ⟨z, h | h⟩ := Spin.mem_pin'.1 x.2.2
      · rw [h, circ]; simp; norm_num
      · rw [h]; simp
    · rw [dec, Multiset.map_singleton, Multiset.sum_singleton, decay_eq hξ 2 β (by simp)]
      push_cast; ring
  | @induced β n hn =>
    refine mean_of β (f := fun q => 2 * ((((q : Quaternion ℝ).re : ℂ) + (q : Quaternion ℝ).imI * I) ^ n).re) (by fun_prop) n 2 0 (fun x => ?_)
      (fun z => by simp only [circ]) (fun z => by simp [hn.ne']) fun ξ hξ => ?_
    · simp only [pos_pol, phase_pol]; push_cast; rfl
    · simp only [dec, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton, Multiset.sum_singleton]
      rw [decay_eq hξ n β rfl, decay_eq hξ (n + 2) β (by push_cast; ring)]
      push_cast; ring
  | add _ _ h1 h2 =>
    refine ⟨h1.1.add h2.1, fun ξ hξ => ?_⟩
    have w : Continuous fun q : Spin.pin => (weight ξ q : ℂ) := continuous_ofReal.comp ((continuous_weight hξ).comp continuous_subtype_val)
    simp only [Pi.add_apply, add_mul]
    refine (integral_add (Factors.integrable hp ((h1.1.comp (Continuous.prodMk_right ξ)).mul w)) (Factors.integrable hp ((h2.1.comp (Continuous.prodMk_right ξ)).mul w))).trans
      ((congrArg₂ (· + ·) (h1.2 ξ hξ) (h2.2 ξ hξ)).trans ?_)
    simp [dec, add_mul]

theorem eq_of_dec {μ μ' : Multiset ℂ} (h : ∀ ξ > 0, dec μ ξ = dec μ' ξ) : μ = μ' := by
  obtain ⟨B, hB⟩ := ((μ + μ').finite_toSet.image fun m : ℂ => |m.im|).bddAbove
  have hB' (m) (hm : m ∈ μ + μ') : |m.im| ≤ |B| := (hB ⟨m, hm, rfl⟩).trans (le_abs_self B)
  set ξ : ℝ := (|B| + 1)⁻¹
  have hξ : 0 < ξ := by positivity
  have e := GeneralLinearForms.Main.Top.vandermonde_moment_uniqueness.2 (μ.map fun m => exp (-m * ξ)) (μ'.map fun m => exp (-m * ξ)) (by simp) fun j hj => by
    have hj' : 0 < j * ξ := by positivity
    have k (m : ℂ) : exp (-m * ξ) ^ j = LFun.decay m (j * ξ) := by
      rw [LFun.decay, abs_of_pos hj', ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    simpa only [Multiset.map_map, Function.comp_def, k, dec] using h _ hj'
  have l (m) (hm : m ∈ μ + μ') : -log (exp (-m * ξ)) / ξ = m := by
    have b : |m.im * ξ| ≤ 1 := by
      rw [abs_mul, abs_of_pos hξ, ← div_eq_mul_inv, div_le_one (by positivity)]; linarith [hB' m hm]
    have := abs_le.1 b
    have := Real.pi_gt_three
    have z : (ξ : ℂ) ≠ 0 := by exact_mod_cast hξ.ne'
    rw [log_exp (by simp; linarith) (by simp; linarith)]; field_simp
  have := congrArg (Multiset.map fun z : ℂ => -log z / ξ) e
  simp only [Multiset.map_map, Function.comp_def] at this
  rwa [Multiset.map_congr rfl fun m hm => l m (Multiset.mem_add.2 (.inl hm)), Multiset.map_congr rfl fun m hm => l m (Multiset.mem_add.2 (.inr hm)),
    Multiset.map_id', Multiset.map_id'] at this

theorem unique {χ μ μ'} (h : FiniteCoverTheory.HasShifts χ μ) (h' : FiniteCoverTheory.HasShifts χ μ') : μ = μ' := eq_of_dec fun ξ hξ => by
  have : Real.exp (-2 * ξ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  exact mul_right_cancel₀ (ofReal_ne_zero.2 (inv_ne_zero (by linarith))) (((mean h).2 ξ hξ).symm.trans ((mean h').2 ξ hξ))

end GeneralLinearForms.OneLevel.Gamma
