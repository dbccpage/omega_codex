import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSpecialUnitary.TorusMean
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open MeasureTheory Complex Matrix
noncomputable section
namespace ArtinGaloisProofs.SpecialUnitaryWeylMoments
variable {n : ℕ}

theorem integ1 (μ : Measure (GG n)) [IsFiniteMeasure μ] (Q : TracePolynomial) : Integrable (fun g => evM (gm g) Q) μ := by
  simpa using integ_ev μ Q 1

def GroupIntegralFunctional (μ : Measure (GG n)) (Q : TracePolynomial) : ℂ := ∫ g, evM (gm g) Q ∂μ
def ConstantTermFunctional (n : ℕ) (Q : TracePolynomial) : ℂ :=
  ((2 * n + 1).factorial : ℂ)⁻¹ * SpecialTorusConstantTerm (n := n) (evT (2 * n + 1) Q * (LaurentVandermonde (2 * n + 1) * iota (2 * n + 1) (LaurentVandermonde (2 * n + 1))))

theorem groupIntegralFunctional_add (μ : Measure (GG n)) [IsFiniteMeasure μ] (P Q : TracePolynomial) : GroupIntegralFunctional μ (P + Q) = GroupIntegralFunctional μ P + GroupIntegralFunctional μ Q := by
  simp only [GroupIntegralFunctional, map_add]; exact integral_add (integ1 μ P) (integ1 μ Q)
theorem groupIntegralFunctional_smul (μ : Measure (GG n)) (c : ℂ) (Q : TracePolynomial) : GroupIntegralFunctional μ (c • Q) = c * GroupIntegralFunctional μ Q := by
  simp only [GroupIntegralFunctional, map_smul, smul_eq_mul]; exact integral_const_mul c _
theorem groupIntegralFunctional_sum (μ : Measure (GG n)) [IsFiniteMeasure μ] {ι : Type} (s : Finset ι) (f : ι → TracePolynomial) :
    GroupIntegralFunctional μ (∑ i ∈ s, f i) = ∑ i ∈ s, GroupIntegralFunctional μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [GroupIntegralFunctional]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, groupIntegralFunctional_add, ih]
theorem constantTermFunctional_add (P Q : TracePolynomial) : ConstantTermFunctional n (P + Q) = ConstantTermFunctional n P + ConstantTermFunctional n Q := by
  simp only [ConstantTermFunctional, map_add, add_mul, constantTerm_add, mul_add]
theorem constantTermFunctional_smul (c : ℂ) (Q : TracePolynomial) : ConstantTermFunctional n (c • Q) = c * ConstantTermFunctional n Q := by
  simp only [ConstantTermFunctional, map_smul, smul_mul_assoc, constantTerm_smul]; ring
theorem constantTermFunctional_sum {ι : Type} (s : Finset ι) (f : ι → TracePolynomial) : ConstantTermFunctional n (∑ i ∈ s, f i) = ∑ i ∈ s, ConstantTermFunctional n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ConstantTermFunctional, specialTorusConstantTerm_eq_sum_coeff]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, constantTermFunctional_add, ih]

theorem gm_unit' (g : GG n) : gm g * star (gm g) = 1 ∧ star (gm g) * gm g = 1 :=
  ⟨Matrix.mem_unitaryGroup_iff.1 (gm_unit g), Matrix.mem_unitaryGroup_iff'.1 (gm_unit g)⟩

theorem groupIntegralFunctional_eq_zero_of_casimir (μ : Measure (GG n)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (Q Q' : TracePolynomial)
    (h : ∀ g : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ, g * star g = 1 → star g * g = 1 →
      ∑ x : UnitaryCasimirIndex (2 * n + 1), om x * SecondOrderCoefficient (XX x) g Q = evM g Q') : GroupIntegralFunctional μ Q' = 0 := by
  unfold GroupIntegralFunctional
  rw [integral_congr_ae (Filter.Eventually.of_forall fun g => (h (gm g) (gm_unit' g).1 (gm_unit' g).2).symm)]
  rw [integral_finset_sum]
  · refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : x.2.1 = x.2.2
    · simp [om, hx]
    · rw [integral_const_mul, (key μ x hx Q).2, mul_zero]
  · intro x _
    by_cases hx : x.2.1 = x.2.2
    · simp [om, hx]
    · exact (key μ x hx Q).1.const_mul _

theorem constantTermFunctional_eq_zero_of_vandermonde_mul_eq (Q Q' : TracePolynomial) (h : LaurentVandermonde (2 * n + 1) * evT (2 * n + 1) Q' = Mop (LaurentVandermonde (2 * n + 1) * evT (2 * n + 1) Q)) :
    ConstantTermFunctional n Q' = 0 := by
  unfold ConstantTermFunctional
  rw [← mul_assoc, mul_comm (evT _ Q'), h, constantTerm_Mop_mul_iota_Av_eq_zero, mul_zero]

theorem isConstantWeight_shift (v : Fin (2 * n + 1) → ℤ) (j : ℤ) : IsConstantWeight (v + cst j) ↔ IsConstantWeight v := by
  simp [IsConstantWeight, cst]

theorem constantTerm_mul_of_coeff_support_cst (f X : LL (2 * n + 1)) (hf : ∀ w, f.coeff w ≠ 0 → ∃ j, w = cst j) :
    SpecialTorusConstantTerm (f * X) = evalL (fun _ => 1) f * SpecialTorusConstantTerm X := by
  rw [evalL_expand, Finset.sum_mul]
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  rw [Finsupp.sum, Finset.sum_mul, constantTerm_sum₂]
  refine Finset.sum_congr rfl fun w hw => ?_
  obtain ⟨j, rfl⟩ := hf w (Finsupp.mem_support_iff.1 hw)
  rw [show AddMonoidAlgebra.single (cst j) (f.coeff (cst j)) = f.coeff (cst j) • mo (cst j) by
    simp [mo, AddMonoidAlgebra.smul_single'], smul_mul_assoc, constantTerm_smul, mul_comm (mo _), constantTerm_mul_mo, evalL_laurentMonomial]
  simp only [isConstantWeight_shift, _root_.one_zpow, Finset.prod_const_one, Units.val_one, mul_one]
  rfl

theorem groupIntegralFunctional_eq_eval_one_of_constant_weights (μ : Measure (GG n)) [IsProbabilityMeasure μ] (K : TracePolynomial)
    (hK : ∀ w, (evT (2 * n + 1) K).coeff w ≠ 0 → ∃ j, w = cst j) :
    GroupIntegralFunctional μ K = evalL (fun _ => 1) (evT (2 * n + 1) K) := by
  unfold GroupIntegralFunctional
  have : ∀ g : GG n, evM (gm g) K = evalL (fun _ => 1) (evT (2 * n + 1) K) := fun g => by
    obtain ⟨t, ht1, ht2⟩ := eig (gm g) (gm_unit' g).1 (gm_unit' g).2 (gm_det g)
    rw [eval_tracePolynomial_eq_evalL_of_tracePower_eq t _ ht2, evalL_cst t ht1 _ hK]
  simp only [this, integral_const, probReal_univ, one_smul]

theorem constantTermFunctional_eq_eval_one_of_constant_weights (K : TracePolynomial) (hK : ∀ w, (evT (2 * n + 1) K).coeff w ≠ 0 → ∃ j, w = cst j) :
    ConstantTermFunctional n K = evalL (fun _ => 1) (evT (2 * n + 1) K) := by
  unfold ConstantTermFunctional
  rw [constantTerm_mul_of_coeff_support_cst _ _ hK, constantTerm_Av_mul_iota_Av_eq_factorial]
  have : ((2 * n + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  field_simp
end ArtinGaloisProofs.SpecialUnitaryWeylMoments
