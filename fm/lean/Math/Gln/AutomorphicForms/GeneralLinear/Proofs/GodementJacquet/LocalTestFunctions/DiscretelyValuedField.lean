import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.LocalMeasures

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.TateLocalIntegral

variable {F : Type} [NormedField F] [MeasurableSpace F] [BorelSpace F] {ι : Type} [Fintype ι]

structure Ctx (μ : Measure F) (ϖ : F) (r : ℝ) : Prop where
  r0 : 0 < r
  r1 : r < 1
  pi : ‖ϖ‖ = r
  um : ∀ a b : F, ‖a + b‖ ≤ max ‖a‖ ‖b‖
  disc : ∀ t : F, t ≠ 0 → ∃ i : ℤ, ‖t‖ = r ^ i
  zero : μ {0} = 0
  sc : ∀ a : F, a ≠ 0 → μ.map (a * ·) = ENNReal.ofReal ‖a‖⁻¹ • μ

def ScaleCoordinate (x : ι) (a : F) (b : ι → F) : ι → F := Function.update b x (a * b x)

theorem Da_apply_self (x : ι) (a : F) (b : ι → F) : ScaleCoordinate x a b x = a * b x := by simp [ScaleCoordinate]
theorem Da_apply_of_ne {x y : ι} (h : y ≠ x) (a : F) (b : ι → F) : ScaleCoordinate x a b y = b y := by simp [ScaleCoordinate, h]

theorem meas_D (x : ι) (a : F) : Measurable (ScaleCoordinate x a : (ι → F) → ι → F) := by
  refine measurable_pi_lambda fun y => ?_
  by_cases h : y = x
  · subst h; simp only [Da_apply_self]; exact (measurable_const_mul a).comp (measurable_pi_apply y)
  · simp only [Da_apply_of_ne h]; exact measurable_pi_apply y

theorem Da_Da_cancel_of_mul_eq_one (x : ι) {a a' : F} (h : a * a' = 1) (b : ι → F) : ScaleCoordinate x a (ScaleCoordinate x a' b) = b := by
  ext y
  by_cases hy : y = x
  · subst hy; rw [Da_apply_self, Da_apply_self, ← mul_assoc, h, one_mul]
  · rw [Da_apply_of_ne hy, Da_apply_of_ne hy]

def eD (x : ι) (a : F) (ha : a ≠ 0) : (ι → F) ≃ᵐ (ι → F) where
  toFun := ScaleCoordinate x a
  invFun := ScaleCoordinate x a⁻¹
  left_inv := Da_Da_cancel_of_mul_eq_one x (inv_mul_cancel₀ ha)
  right_inv := Da_Da_cancel_of_mul_eq_one x (mul_inv_cancel₀ ha)
  measurable_toFun := meas_D x a
  measurable_invFun := meas_D x a⁻¹

theorem mapD {μ : Measure F} [SigmaFinite μ] {ϖ : F} {r : ℝ} (hc : Ctx μ ϖ r) (x : ι) {a : F} (ha : a ≠ 0) :
    (Measure.pi fun _ : ι => μ).map (ScaleCoordinate x a) = ENNReal.ofReal ‖a‖⁻¹ • Measure.pi fun _ : ι => μ := by
  have hn : 0 < ‖a‖ := norm_pos_iff.2 ha
  have key : (Measure.pi fun _ : ι => μ) = ENNReal.ofReal ‖a‖ • (Measure.pi fun _ : ι => μ).map (ScaleCoordinate x a) := by
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.smul_apply, Measure.map_apply (meas_D x a) (MeasurableSet.univ_pi hs)]
    have h1 : ScaleCoordinate x a ⁻¹' Set.pi Set.univ s = Set.pi Set.univ (Function.update s x ((a * ·) ⁻¹' s x)) := by
      ext b
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
      refine forall_congr' fun y => ?_
      by_cases hy : y = x
      · subst hy; simp [Da_apply_self]
      · simp [Da_apply_of_ne hy, hy]
    rw [h1, Measure.pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x),
      ← Finset.mul_prod_erase Finset.univ (fun i => μ (s i)) (Finset.mem_univ x), Function.update_self,
      ← Measure.map_apply (measurable_const_mul a) (hs x), hc.sc a ha, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hn.le, mul_inv_cancel₀ hn.ne', ENNReal.ofReal_one, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun y hy => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
  conv_rhs => rw [key]
  rw [smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.2 hn.le), inv_mul_cancel₀ hn.ne', ENNReal.ofReal_one, one_smul]

theorem int_D {μ : Measure F} [SigmaFinite μ] {ϖ : F} {r : ℝ} (hc : Ctx μ ϖ r) (x : ι) {a : F} (ha : a ≠ 0) (f : (ι → F) → ℂ) :
    ∫ b, f (ScaleCoordinate x a b) ∂(Measure.pi fun _ : ι => μ) = (‖a‖⁻¹ : ℝ) * ∫ b, f b ∂(Measure.pi fun _ : ι => μ) := by
  have h := (eD x a ha).measurableEmbedding.integral_map (μ := Measure.pi fun _ : ι => μ) f
  have h2 : (Measure.pi fun _ : ι => μ).map (eD x a ha) = ENNReal.ofReal ‖a‖⁻¹ • Measure.pi fun _ : ι => μ := mapD hc x ha
  rw [h2, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 (norm_nonneg a))] at h
  rw [← Complex.real_smul, h]; rfl

end GeneralLinearForms.GodementJacquet.TateLocalIntegral
