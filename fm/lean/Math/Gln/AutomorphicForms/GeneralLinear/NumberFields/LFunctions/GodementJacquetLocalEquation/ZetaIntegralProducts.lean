import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetLocalEquation.BlockIntegration

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical NNReal ENNReal TensorProduct Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection.StepLc
open GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.Main.Top
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM ex0)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Pairs (Place extendByZero_val)
open WeightedShifting (mx)

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m m' : ℕ} {L : Place v} {β β' β₁ β₂ : Multiset ℂ} {Φ Φ' : Mx n (kv v) → ℂ} {c c' : GLv v n → ℂ} {F F' F₁ F₂ P : ℂ → ℂ}

theorem integrand_coe_generalLinear (s : ℂ) (g : GLv v n) : integrand Φ c s (mx g) = c g * Φ (mx g) * exp ((s - (n + 1) / 2) * Real.log ‖g.val.det‖) := by rw [integrand, extendByZero_val]; rfl
theorem i_zero (s : ℂ) {x : Mx n (kv v)} (h : (of x).det = 0) : integrand Φ c s x = 0 := by simp [integrand, ex0, WeightedShifting.isUnit_iff, h]
theorem det_pos (g : GLv v n) : 0 < ‖g.val.det‖ := norm_pos_iff.2 g.det_ne_zero
theorem zeta_lin {Ψ d} (h : IsZeta L.μ β Φ c F) (h' : IsZeta L.μ β Φ' c' F') (a : ℂ) (e : ∀ g, d g * Ψ (mx g) = a * (c g * Φ (mx g)) + c' g * Φ' (mx g)) : IsZeta L.μ β Ψ d (a • F + F') :=
  ⟨add_mem (Submodule.smul_mem _ a h.1) h'.1, (h.2.and h'.2).mono fun s ⟨⟨i, z⟩, i', z'⟩ => by
    have : integrand Ψ d s = fun x => a * integrand Φ c s x + integrand Φ' c' s x := funext fun x => by
      rcases WeightedShifting.det_eq_zero_or_exists_mx x with u | ⟨g, rfl⟩
      · simp [i_zero s u]
      · simp only [integrand_coe_generalLinear, e]; ring
    rw [this, integral_add (i.const_mul a) i', integral_const_mul]
    exact ⟨(i.const_mul a).add i', by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, z, z']; ring⟩⟩
theorem zeta_zero (e : ∀ g, c g * Φ (mx g) = 0) : IsZeta L.μ β Φ c 0 := ⟨zero_mem _, .of_forall fun s => by
  have : integrand Φ c s = fun _ => 0 := funext fun x => by
    rcases WeightedShifting.det_eq_zero_or_exists_mx x with u | ⟨g, rfl⟩
    · exact i_zero s u
    · rw [integrand_coe_generalLinear, e, zero_mul]
  simp [this]⟩
theorem zeta_smul (h : IsZeta L.μ β Φ c F) (a : ℂ) : IsZeta L.μ β (a • Φ) c (a • F) := by
  simpa using zeta_lin (Ψ := a • Φ) (d := c) h (zeta_zero (Φ := 0) (c := 0) (by simp)) a (by simp [mul_left_comm])
theorem powers (h : m + m' = n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℂ) : (√(a ^ m' / b ^ m) : ℝ) * exp ((s - (n + 1) / 2) * Real.log (a * b)) =
    exp ((s - (m + 1) / 2) * Real.log a) * exp ((s - (m' + 1) / 2) * Real.log b) / (b ^ m : ℝ) := by
  obtain ⟨a, rfl⟩ : ∃ x, a = Real.exp x := ⟨_, (Real.exp_log ha).symm⟩
  obtain ⟨b, rfl⟩ : ∃ x, b = Real.exp x := ⟨_, (Real.exp_log hb).symm⟩
  simp only [← Real.exp_nat_mul, ← Real.exp_sub, ← Real.exp_add, ← Real.exp_half, Real.log_exp, ofReal_exp, ← exp_add, ← exp_sub, ← h]
  congr 1; push_cast; ring

variable [AdeleTopologyProperties K]
section
variable (h : m + m' = n) {Φ₁ c₁ Φ₂ c₂} (h₁ : IsZeta (n := m) L.μ β₁ Φ₁ c₁ F₁) (h₂ : IsZeta (n := m') L.μ β₂ Φ₂ c₂ F₂) {X : (Fin m → Fin m' → kv v) → ℂ} {Z : (Fin m' → Fin m → kv v) → ℂ}
  (iX : Integrable X (muM L.μ m m')) (iZ : Integrable Z (muM L.μ m' m))
include h₁ h₂ iX iZ
theorem zeta_right (e : ∀ (a : GLv v m) x (b : GLv v m') z, c (bt h a (of x) b * lw h (of z)) * Φ (mx (bt h a (of x) b * lw h (of z))) =
      (√(‖a.val.det‖ ^ m' / ‖b.val.det‖ ^ m) : ℝ) * (c₁ a * Φ₁ (mx a)) * (c₂ b * Φ₂ (mx b)) * X x * Z z) :
    IsZeta L.μ (β₁ + β₂) Φ c (((∫ x, X x ∂muM L.μ m m') * ∫ z, Z z ∂muM L.μ m' m) • (F₁ * F₂)) :=
  ⟨Submodule.smul_mem _ _ (Laurent.mul h₁.1 h₂.1), (h₁.2.and h₂.2).mono fun s ⟨⟨i, z⟩, i', z'⟩ => by
    have := right_cell h L (W := integrand Φ c s) i iX iZ i' fun a x b z => by
      rw [integrand_coe_generalLinear, integrand_coe_generalLinear, integrand_coe_generalLinear, e, Units.val_mul, det_mul, det_lowerUnipotentBlock, mul_one, (blocks_blockTriangular h a _ b).det, norm_mul]
      linear_combination c₁ a * Φ₁ (mx a) * (c₂ b * Φ₂ (mx b)) * X x * Z z * powers h (det_pos a) (det_pos b) s
    exact ⟨this.1, by simp only [this.2, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, z, z', SatakeSystemBackground.eulerFactorPolynomial, Multiset.map_add, Multiset.prod_add]; ring⟩⟩
theorem zeta_left (e : ∀ (a : GLv v m) x (b : GLv v m') z, c (lw h (of z) * bt h a (of x) b) * Φ (mx (lw h (of z) * bt h a (of x) b)) =
      (√(‖b.val.det‖ ^ m / ‖a.val.det‖ ^ m') : ℝ) * (c₁ a * Φ₁ (mx a)) * (c₂ b * Φ₂ (mx b)) * X x * Z z) :
    IsZeta L.μ (β₁ + β₂) Φ c (((∫ x, X x ∂muM L.μ m m') * ∫ z, Z z ∂muM L.μ m' m) • (F₁ * F₂)) :=
  ⟨Submodule.smul_mem _ _ (Laurent.mul h₁.1 h₂.1), (h₁.2.and h₂.2).mono fun s ⟨⟨i, z⟩, i', z'⟩ => by
    have := left_cell h L (W := integrand Φ c s) i iX iZ i' fun a x b z => by
      rw [integrand_coe_generalLinear, integrand_coe_generalLinear, integrand_coe_generalLinear, e, Units.val_mul, det_mul, det_lowerUnipotentBlock, one_mul, (blocks_blockTriangular h a _ b).det, norm_mul, mul_comm ‖a.val.det‖]
      linear_combination c₁ a * Φ₁ (mx a) * (c₂ b * Φ₂ (mx b)) * X x * Z z * powers ((add_comm _ _).trans h) (det_pos b) (det_pos a) s
    exact ⟨this.1, by simp only [this.2, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, z, z', SatakeSystemBackground.eulerFactorPolynomial, Multiset.map_add, Multiset.prod_add]; ring⟩⟩
end

abbrev both (g h : GLv v n) (x : Mx n (kv v)) : Mx n (kv v) := WeightedShifting.mul (WeightedShifting.mul (mx g) x) (mx h)
variable (L) in
theorem change (g h : GLv v n) (f : Mx n (kv v) → ℂ) : (Integrable f (muM L.μ n n) → Integrable (fun x => f (both g h x)) (muM L.μ n n)) ∧
    ∫ x, f (both g h x) ∂muM L.μ n n = exp (-n * Real.log ‖(g * h).val.det‖) * ∫ x, f x ∂muM L.μ n n := by
  have := (s_GodementJacquet_St_lcF K v).1
  have r : Measurable (WeightedShifting.mul · (mx h)) := (WeightedShifting.continuous_mul continuous_id continuous_const).measurable
  have hL : (muM L.μ n n).map (WeightedShifting.twoSided (WeightedShifting.det_mx_ne_zero g) (WeightedShifting.det_mx_ne_zero h)) = ENNReal.ofReal (‖(g * h).val.det‖⁻¹ ^ n) • muM L.μ n n := by
    refine (Measure.map_map r (WeightedShifting.continuous_mul continuous_const continuous_id).measurable).symm.trans ?_
    refine (congrArg _ (WeightedShifting.MatrixNormsChangeOfVariables.left_map L.self _ (WeightedShifting.det_mx_ne_zero g))).trans ?_
    rw [WeightedShifting.map_smul' _ _ r, WeightedShifting.MatrixNormsChangeOfVariables.right_map L.self _ (WeightedShifting.det_mx_ne_zero h), smul_smul, ← ENNReal.ofReal_mul (by positivity), Units.val_mul, det_mul, norm_mul, mul_inv, mul_pow]
    rfl
  have e := (WeightedShifting.twoSided (WeightedShifting.det_mx_ne_zero g) (WeightedShifting.det_mx_ne_zero h)).measurableEmbedding
  refine ⟨fun hf => e.integrable_map_iff.1 (hL ▸ hf.smul_measure ENNReal.ofReal_ne_top), (e.integral_map f).symm.trans ?_⟩
  rw [hL, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), real_smul, ← Real.exp_log (pow_pos (inv_pos.2 (det_pos (g * h))) n), Real.log_pow, Real.log_inv, ofReal_exp]
  congr 2; push_cast; ring
theorem zeta_move (H : IsZeta L.μ β Φ c F) (g h : GLv v n) :
    IsZeta L.μ β (fun x => Φ (both g h x)) (fun y => c (g * y * h)) fun s => exp (-(s + (n - 1) / 2) * Real.log ‖(g * h).val.det‖) * F s := by
  refine ⟨Laurent.mul (F := fun s => exp (-(s + (n - 1) / 2) * Real.log ‖(g * h).val.det‖)) ?_ H.1, H.2.mono fun s hs => ?_⟩
  · obtain ⟨j, hj⟩ := Pairs.norm_zpow (GeneralLinearGroup.det (g * h))
    convert Laurent.const_mul_zpow_mem_laurent (v := v) (SatakeSystemBackground.qs v (((n : ℂ) - 1) / 2) ^ j) j using 2 with s
    rw [show ‖(g * h).val.det‖ = _ from hj, Real.log_zpow, EpsilonFactors₂.Loc.residueCpow_eq_exp, EpsilonFactors₂.Loc.residueCpow_eq_exp, ← exp_int_mul, ← exp_int_mul, ← exp_add]
    congr 1; push_cast; ring
  have : integrand (fun x => Φ (both g h x)) (fun y => c (g * y * h)) s = fun x => exp (-(s - (n + 1) / 2) * Real.log ‖(g * h).val.det‖) * integrand Φ c s (both g h x) := funext fun x => by
    rcases WeightedShifting.det_eq_zero_or_exists_mx x with u | ⟨y, rfl⟩
    · rw [i_zero s u, i_zero s (by simp [u]), mul_zero]
    · rw [integrand_coe_generalLinear, show both g h (mx y) = mx (g * y * h) from rfl, integrand_coe_generalLinear, mul_left_comm (exp _), ← exp_add,
        show (g * y * h).val.det = (g * h).val.det * y.val.det by simp [mul_right_comm], norm_mul, Real.log_mul (det_pos _).ne' (det_pos _).ne']
      congr 2; push_cast; ring
  beta_reduce
  rw [this, integral_const_mul, (change L g h _).2, hs.2, ← mul_assoc (exp _) (exp _), ← exp_add, mul_left_comm]
  exact ⟨((change L g h _).1 hs.1).const_mul _, by congr 3; ring⟩
theorem fourier_move (g h : GLv v n) : fourier L.μ L.ψ (fun x => Φ (both g h x)) = exp (-n * Real.log ‖(g * h).val.det‖) • fun y => fourier L.μ L.ψ Φ (both h⁻¹ g⁻¹ y) := funext fun y => by
  simp only [fourier, Pi.smul_apply, smul_eq_mul]
  rw [← (change L g h _).2]
  congr 1 with x
  congr 2
  change _ = (g.val * of x * h.val * (h⁻¹.val * of y * g⁻¹.val)).trace
  rw [← Matrix.mul_assoc, trace_mul_comm _ g⁻¹.val]
  simp [Matrix.mul_assoc]

variable (L β β' P Φ c) in
def Good : Prop := ∃ F F', IsZeta L.μ β Φ c F ∧ IsZeta L.μ β' (fourier L.μ L.ψ Φ) (fun h => c h⁻¹) F' ∧ ∀ s, F' (1 - s) = P s * F s
theorem Good.move (H : Good L β β' Φ c P) (g h : GLv v n) : Good L β β' (fun x => Φ (both g h x)) (fun y => c (g * y * h)) P := by
  obtain ⟨F, F', a, a', e⟩ := H
  refine ⟨_, _, zeta_move a g h, by simpa only [fourier_move, _root_.mul_inv_rev, inv_inv, ← mul_assoc] using zeta_smul (zeta_move a' h⁻¹ g⁻¹) _, fun s => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, e, ← _root_.mul_inv_rev]
  rw [show ‖(g * h)⁻¹.val.det‖ = ‖(g * h).val.det‖⁻¹ by simp, Real.log_inv, ← mul_assoc, ← exp_add, mul_left_comm]
  congr 3; push_cast; ring
theorem Good.back {g h : GLv v n} (H : Good L β β' (fun x => Φ (both g h x)) (fun y => c (g * y * h)) P) : Good L β β' Φ c P := by
  convert H.move g⁻¹ h⁻¹ using 2 with x y
  · simp [WeightedShifting.mul_assoc, ← WeightedShifting.toMatrix_mul_eq_mul, ← WeightedShifting.mul_assoc (mx g), WeightedShifting.toMatrix_one_eq_one]
  · congr 1; group
variable (L β β' P Φ) in
def localEquationCoefficients : Submodule ℂ (GLv v n → ℂ) := .ofLinearComb {c | Good L β β' Φ c P} ⟨0, 0, 0, zeta_zero (by simp), zeta_zero (by simp), by simp⟩ fun c ⟨F, F', a, a', e⟩ d ⟨G, G', b, b', f⟩ x y =>
  ⟨_, _, zeta_lin a (zeta_smul b y) x fun g => by simp; ring, zeta_lin a' (zeta_smul b' y) x fun g => by simp; ring, fun s => by simp [e, f]; ring⟩
variable (L β β' P) in
def localEquationTestFunctions (C : Set (GLv v n → ℂ)) : Submodule ℂ (Mx n (kv v) → ℂ) := .ofLinearComb {Φ | WeightedShifting.IsTest Φ ∧ ∀ c ∈ C, Good L β β' Φ c P}
  ⟨0, (WeightedShifting.matrixTestFunctions n _).zero_mem, fun _ _ => ⟨0, 0, zeta_zero (by simp), zeta_zero (by simp [fourier]), by simp⟩⟩ fun Φ ⟨t, H⟩ Ψ ⟨t', H'⟩ x y => by
    have := (s_GodementJacquet_St_lcF K v).1
    have u := (WeightedShifting.matrixTestFunctions n _).smul_mem x t
    have u' := (WeightedShifting.matrixTestFunctions n _).smul_mem y t'
    refine ⟨(WeightedShifting.matrixTestFunctions n _).add_mem u u', fun c hc => ?_⟩
    obtain ⟨F, F', a, a', e⟩ := H c hc
    obtain ⟨G, G', b, b', f⟩ := H' c hc
    have : fourier L.μ L.ψ (x • Φ + y • Ψ) = x • fourier L.μ L.ψ Φ + y • fourier L.μ L.ψ Ψ :=
      (WeightedShifting.TestFunctionsFourierInversion.transform_add L.self u u').trans (by rw [WeightedShifting.TestFunctionsFourierInversion.transform_smul, WeightedShifting.TestFunctionsFourierInversion.transform_smul]; rfl)
    exact ⟨_, _, zeta_lin a (zeta_smul b y) x fun g => by simp; ring, zeta_lin a' (zeta_smul b' y) x fun g => by simp [this]; ring, fun s => by simp [e, f]; ring⟩

end GeneralLinearForms.LocalBijection.StepLc
