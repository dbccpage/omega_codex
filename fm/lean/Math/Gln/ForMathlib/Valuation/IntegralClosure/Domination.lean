import Gln.ForMathlib.CommutativeAlgebra.Submodule.Powers
import Gln.ForMathlib.Valuation.Basic
import Gln.ForMathlib.Valuation.Extension.Basic

open Filter MvPolynomial Set Submodule

variable {k K ι : Type*} [CommRing k] [Field K] [Algebra k K]

variable (k) in
def IsValuativelyDominated (a : K) (b : ι → K) : Prop :=
  ∀ O : ValuationSubring K, O.IsOver k → ∃ j, O.valuation a ≤ O.valuation (b j)

namespace IsValuativelyDominated

variable {a : K} {b : ι → K}

theorem exists_aeval_div_eq_one (h : IsValuativelyDominated k a b) (ha : a ≠ 0) :
    ∃ P : MvPolynomial ι k, constantCoeff P = 0 ∧ aeval (fun j ↦ b j / a) P = 1 := by
  let f : MvPolynomial ι k →+* K := (aeval fun j ↦ b j / a).toRingHom
  let I : Ideal f.range := (RingHom.ker constantCoeff).map f.rangeRestrict
  have I_eq_top : I = ⊤ := by
    by_contra hI
    obtain ⟨O, range_le, nonunit⟩ := I.image_subset_nonunits_valuationSubring hI
    obtain ⟨j, hj⟩ := h O fun c ↦ range_le ⟨C c, aeval_C _ c⟩
    have X_mem : f.rangeRestrict (X j) ∈ I := Ideal.mem_map_of_mem _ (constantCoeff_X k j)
    have lt_one : O.valuation (b j / a) < 1 := nonunit ⟨_, X_mem, aeval_X _ j⟩
    rw [map_div₀, div_lt_one₀ (O.valuation.pos_iff.2 ha)] at lt_one
    exact hj.not_gt lt_one
  obtain ⟨P, hP, eq_one⟩ :=
    (Ideal.mem_map_iff_of_surjective _ f.rangeRestrict_surjective).1 (I.eq_top_iff_one.1 I_eq_top)
  exact ⟨P, hP, congrArg Subtype.val eq_one⟩

theorem eventually_span_mul_pow_le (h : IsValuativelyDominated k a b) :
    ∀ᶠ t : Finset ι in atTop, ∃ n : ℕ, ∀ W : Submodule k K, (∀ j ∈ t, b j ∈ W) →
      (k ∙ a) * ((k ∙ a) ⊔ W) ^ n ≤ W * ((k ∙ a) ⊔ W) ^ n := by
  obtain rfl | ne := eq_or_ne a 0
  · simp
  obtain ⟨P, constant, one⟩ := h.exists_aeval_div_eq_one ne
  filter_upwards [eventually_ge_atTop P.vars] with t subset
  refine ⟨P.totalDegree, fun W mem ↦ ?_⟩
  set n := P.totalDegree
  let T := (k ∙ a⁻¹) * W
  let Z := 1 ⊔ T
  have pow_le {d e : ℕ} (le : d ≤ e) : Z ^ d ≤ Z ^ e := pow_le_pow_right' le_sup_left le
  have one_le : 1 ≤ T * Z ^ n := by
    rw [Submodule.one_le, ← one, aeval_def, eval₂_eq]
    refine sum_mem fun α hα ↦ ?_
    have nonconstant : α ≠ 0 := fun zero ↦ mem_support_iff.1 hα (zero ▸ constant)
    obtain ⟨d, degree : ∑ j ∈ α.support, α j = d + 1⟩ :=
      Nat.exists_eq_add_one_of_ne_zero (mt α.degree_eq_zero_iff.1 nonconstant)
    have factor (j) (hj : j ∈ α.support) : b j / a ∈ T := div_eq_inv_mul (b j) a ▸ mul_mem_mul
      (mem_span_singleton_self _) (mem j (subset ((mem_vars_iff_mem_support j).2 ⟨α, hα, hj⟩)))
    have le := calc T ^ (d + 1)
      _ ≤ T * Z ^ d := by grw [pow_succ', show T ^ d ≤ Z ^ d from pow_le_pow_left' le_sup_right d]
      _ ≤ T * Z ^ n := by grw [pow_le (show d ≤ n by linarith! [le_totalDegree hα])]
    have monomial : ∏ j ∈ α.support, (b j / a) ^ α j ∈ T ^ (d + 1) :=
      degree ▸ SetLike.prod_mem_graded (T ^ ·) _ _ fun j hj ↦ pow_mem_pow T (factor j hj) _
    simpa only [Algebra.smul_def] using smul_mem _ _ (le monomial)
  have expand (m) (le : m ≤ n) : Z ^ m ≤ T * Z ^ n := by
    induction m with
    | zero => simpa using one_le
    | succ m ih =>
      rw [pow_succ', Submodule.sup_mul, one_mul]
      exact sup_le (ih (by omega)) (mul_le_mul_right (pow_le (by omega)) T)
  have cancel : (k ∙ a) * T = W := by simp [T, ← mul_assoc, span_mul_span, ne, ← one_eq_span]
  have scale : (k ∙ a) ⊔ W = (k ∙ a) * Z := by rw [Submodule.mul_sup, mul_one, cancel]
  calc _ = (k ∙ a) * (k ∙ a) ^ n * Z ^ n := by rw [scale, mul_pow, mul_assoc]
    _ ≤ (k ∙ a) * (k ∙ a) ^ n * (T * Z ^ n) := mul_le_mul_right (expand n le_rfl) _
    _ = _ := by rw [mul_mul_mul_comm, cancel, scale, mul_pow]

theorem isIntegral {R : Type*} [CommRing R] [Algebra k R] [Algebra R K] [IsScalarTower k R K]
    {b : ι → R} (h : IsValuativelyDominated k a fun j ↦ algebraMap R K (b j)) : IsIntegral R a := by
  refine isIntegral_iff_forall_mem_valuationSubring.2 fun O hO ↦ ?_
  obtain ⟨j, le⟩ := h O fun c ↦ IsScalarTower.algebraMap_apply k R K c ▸ hO _
  exact O.mem_of_valuation_le_one a (le.trans (O.valuation_le_one ⟨_, hO (b j)⟩))

end IsValuativelyDominated
