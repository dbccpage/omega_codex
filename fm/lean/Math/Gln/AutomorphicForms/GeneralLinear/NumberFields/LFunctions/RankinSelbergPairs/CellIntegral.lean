import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.LocalLemmas

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Pairs
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.WhittakerRays
open GeneralLinearForms.GodementJacquet (Mx ex0 muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant SmN)

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m : ℕ} (L : Place v) {A B : GLv v m → ℂ} {l : Fin m → ℤ}
theorem exists_mean (m : ℕ) : ∃ (_ : MeasurableSpace (KO v m)) (_ : BorelSpace (KO v m)) (P : Measure (KO v m)), IsProbabilityMeasure P ∧ P.IsMulLeftInvariant ∧ P.IsMulRightInvariant ∧ P.IsOpenPosMeasure ∧
    ∀ (A : GLv v m → ℂ) l, cell L.μ L.ϖ A l = (q v : ℂ) ^ twoRhoPairing l * ∫ κ, A (dg (fun i => L.ϖ ^ l i) * κ.val) ∂P := by
  borelize ↥(KO v m)
  have : CompactSpace (KO v m) := isCompact_iff_compactSpace.1 isCompact_integralGL₇
  have hμ := L.self.haarMat m
  let e : KO v m → Mx m (kv v) := fun κ => WeightedShifting.mx κ.val
  have ec : Topology.IsClosedEmbedding e := (WeightedShifting.continuous_toMatrix₃.comp continuous_subtype_val).isClosedEmbedding fun a b h => Subtype.ext (Units.ext h)
  have em := ec.measurableEmbedding
  set S := {x : Mx m (kv v) | ‖x‖ ≤ 1 ∧ ‖(of x).det‖ = 1} with hS
  have er : Set.range e = S := by
    ext x
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨κ, rfl⟩
      exact ⟨(WeightedShifting.norm_le_iff zero_le_one).2 (mem_integralGL_iff_norm_det_eq_one.1 κ.2).1, (mem_integralGL_iff_norm_det_eq_one.1 κ.2).2⟩
    · have h0 : (of x).det ≠ 0 := fun e => by simpa [e] using h.2
      have e1 : (WeightedShifting.gl x).val = of x := WeightedShifting.mx_gl_of_det_ne_zero h0
      exact ⟨⟨WeightedShifting.gl x, mem_integralGL_iff_norm_det_eq_one.2 ⟨by rw [e1]; exact (WeightedShifting.norm_le_iff zero_le_one).1 h.1, by rw [e1]; exact h.2⟩⟩, e1⟩
  have S0 : WeightedShifting.mat L.μ m S ≠ 0 := by
    refine ((Metric.measure_ball_pos _ WeightedShifting.one one_pos).trans_le (measure_mono fun x hx => ?_)).ne'
    rw [mem_ball_iff_norm] at hx
    refine ⟨?_, (WeightedShifting.MatrixNormsChangeOfVariables.unit x hx).1⟩
    simpa using WeightedShifting.TestFunctionsFourierInversion.triMat hx.le (c := 0) (by simpa using WeightedShifting.norm_one_le)
  have S1 : WeightedShifting.mat L.μ m S ≠ ⊤ := by rw [← er]; exact (isCompact_range ec.continuous).measure_lt_top.ne
  have inv (f : KO v m → KO v m) (g : Mx m (kv v) → Mx m (kv v)) (hf : Continuous f) (hg : Continuous g) (h : (WeightedShifting.mat L.μ m).map g = WeightedShifting.mat L.μ m)
      (k : ∀ T, e '' (f ⁻¹' T) = g ⁻¹' (e '' T)) : ((WeightedShifting.mat L.μ m S)⁻¹ • (WeightedShifting.mat L.μ m).comap e).map f = (WeightedShifting.mat L.μ m S)⁻¹ • (WeightedShifting.mat L.μ m).comap e := by
    rw [WeightedShifting.map_smul' _ _ hf.measurable]
    congr 1
    ext T hT
    rw [Measure.map_apply hf.measurable hT, em.comap_apply, em.comap_apply, k, ← Measure.map_apply hg.measurable (em.measurableSet_image.2 hT), h]
  have P1 : IsProbabilityMeasure ((WeightedShifting.mat L.μ m S)⁻¹ • (WeightedShifting.mat L.μ m).comap e) := ⟨by
    rw [Measure.smul_apply, em.comap_apply, Set.image_univ, er, smul_eq_mul, ENNReal.inv_mul_cancel S0 S1]⟩
  have d (a : KO v m) : ‖(of (e a)).det‖ = 1 := (mem_integralGL_iff_norm_det_eq_one.1 a.2).2
  have P2 : ((WeightedShifting.mat L.μ m S)⁻¹ • (WeightedShifting.mat L.μ m).comap e).IsMulLeftInvariant := ⟨fun a => inv _ (WeightedShifting.mul (e a)) (by fun_prop) (WeightedShifting.continuous_mul continuous_const continuous_id)
    (by rw [WeightedShifting.MatrixNormsChangeOfVariables.left_map L.self _ (WeightedShifting.det_mx_ne_zero _), d]; simp) fun T => by
      ext x
      refine ⟨?_, ?_⟩
      · rintro ⟨κ, h, rfl⟩
        exact ⟨_, h, rfl⟩
      · rintro ⟨κ, h, hx⟩
        refine ⟨a⁻¹ * κ, by simpa using h, ?_⟩
        change WeightedShifting.mul (e a⁻¹) (e κ) = x
        rw [hx, ← WeightedShifting.mul_assoc]
        change WeightedShifting.mul (e (a⁻¹ * a)) x = x
        rw [inv_mul_cancel]
        exact Matrix.one_mul (of x)⟩
  refine ⟨_, inferInstance, _, P1, P2, ⟨fun a => inv _ (WeightedShifting.mul · (e a)) (by fun_prop) (WeightedShifting.continuous_mul continuous_id continuous_const)
    (by rw [WeightedShifting.MatrixNormsChangeOfVariables.right_map L.self _ (WeightedShifting.det_mx_ne_zero _), d]; simp) fun T => ?_⟩,
    isOpenPosMeasure_of_mulLeftInvariant_of_compact Set.univ isCompact_univ (by simp), fun A l => ?_⟩
  · ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨κ, h, rfl⟩
      exact ⟨_, h, rfl⟩
    · rintro ⟨κ, h, hx⟩
      refine ⟨κ * a⁻¹, by simpa using h, ?_⟩
      change WeightedShifting.mul (e κ) (e a⁻¹) = x
      rw [hx, WeightedShifting.mul_assoc]
      change WeightedShifting.mul x (e (a * a⁻¹)) = x
      rw [mul_inv_cancel]
      exact Matrix.mul_one (of x)
  · rw [cell, setAverage_eq, integral_smul_measure, ← hS, ← er, ← em.map_comap, em.integral_map, ENNReal.toReal_inv]
    congr 3
    ext κ
    exact extendByZero_val _ _
theorem cell_congr (h : ∀ κ ∈ KO v m, A (dg (fun i => L.ϖ ^ l i) * κ) = B (dg (fun i => L.ϖ ^ l i) * κ)) : cell L.μ L.ϖ A l = cell L.μ L.ϖ B l := by
  obtain ⟨_, _, P, -, -, -, -, H⟩ := exists_mean L m
  simp only [H, fun κ : KO v m => h κ κ.2]
theorem cell_const {a : ℂ} (h : ∀ κ ∈ KO v m, A (dg (fun i => L.ϖ ^ l i) * κ) = a) : cell L.μ L.ϖ A l = (q v : ℂ) ^ twoRhoPairing l * a := by
  obtain ⟨_, _, P, _, -, -, -, H⟩ := exists_mean L m
  simp [H, fun κ : KO v m => h κ κ.2]
theorem cell_smul (a : ℂ) (A : GLv v m → ℂ) (l) : cell L.μ L.ϖ (fun h => a * A h) l = a * cell L.μ L.ϖ A l := by
  obtain ⟨_, _, P, -, -, -, -, H⟩ := exists_mean L m
  rw [H, H, integral_const_mul]; ring
theorem Cell.int [MeasurableSpace (KO v m)] [BorelSpace (KO v m)] (P : Measure (KO v m)) [IsProbabilityMeasure P] {E : Type} [NormedAddCommGroup E] [SecondCountableTopology E]
    {A : GLv v m → E} (hA : Continuous A) (g : GLv v m) : Integrable (fun κ : KO v m => A (g * κ.val)) P := by
  have : CompactSpace (KO v m) := isCompact_iff_compactSpace.1 isCompact_integralGL₇
  borelize E
  exact (BoundedContinuousFunction.mkOfCompact ⟨fun κ : KO v m => A (g * κ.val), by fun_prop⟩).integrable P
theorem cell_add (hA : Continuous A) (hB : Continuous B) (l) : cell L.μ L.ϖ (A + B) l = cell L.μ L.ϖ A l + cell L.μ L.ϖ B l := by
  obtain ⟨_, _, P, _, -, -, -, H⟩ := exists_mean L m
  simp only [H, Pi.add_apply]
  rw [integral_add (Cell.int P hA _) (Cell.int P hB _), mul_add]
theorem cell_conj (A : GLv v m → ℂ) (l) : cell L.μ L.ϖ (fun h => conj (A h)) l = conj (cell L.μ L.ϖ A l) := by
  obtain ⟨_, _, P, -, -, -, -, H⟩ := exists_mean L m
  simp [H, integral_conj]
theorem cell_right (A : GLv v m → ℂ) {o : GLv v m} (ho : o ∈ KO v m) (l) : cell L.μ L.ϖ (fun h => A (h * o)) l = cell L.μ L.ϖ A l := by
  obtain ⟨_, _, P, -, -, _, -, H⟩ := exists_mean L m
  rw [H, H, ← integral_mul_right_eq_self (fun κ : KO v m => A (dg (fun i => L.ϖ ^ l i) * κ.val)) ⟨o, ho⟩]
  simp only [mul_assoc, Subgroup.coe_mul]
theorem Cell.q0 : (q v : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans one_lt_q).ne'
theorem Cell.norm_pow (j : ℤ) : ‖(L.ϖ ^ j).val‖ = q v ^ (-j) := by
  rw [Units.val_zpow_eq_zpow_val, _root_.norm_zpow, norm_unif L.unif, _root_.inv_zpow']
theorem Cell.diagonal_mem_KO {a : Fin m → (kv v)ˣ} (ha : ∀ i, ‖(a i).val‖ = 1) : dg a ∈ KO v m := mem_integralGL_iff_norm_det_eq_one.2 ⟨fun i k => by
  by_cases h : i = k
  · subst h; simp [dg, ha]
  · simp [dg, h], by simp [dg, ha]⟩
theorem Cell.twoRho_add₄ (j l : Fin m → ℤ) : twoRhoPairing (j + l) = twoRhoPairing j + twoRhoPairing l := by simp [twoRhoPairing, mul_add, Finset.sum_add_distrib]
theorem cell_left (A : GLv v m → ℂ) (a : Fin m → (kv v)ˣ) (j : Fin m → ℤ) (ha : ∀ i, ‖(a i).val‖ = q v ^ (-j i)) (l) :
    cell L.μ L.ϖ A (j + l) = (q v : ℂ) ^ twoRhoPairing j * cell L.μ L.ϖ (fun h => A (dg a * h)) l := by
  obtain ⟨_, _, P, -, _, -, -, H⟩ := exists_mean L m
  have ho : dg (fun i => a i / L.ϖ ^ j i) ∈ KO v m := Cell.diagonal_mem_KO fun i => by
    rw [Units.val_div_eq_div_val, norm_div, ha, Cell.norm_pow, div_self (zpow_pos (zero_lt_one.trans one_lt_q) _).ne']
  rw [H, H, ← integral_mul_left_eq_self _ ⟨_, ho⟩, Cell.twoRho_add₄, zpow_add₀ Cell.q0, mul_assoc]
  simp only [Subgroup.coe_mul, ← mul_assoc, diag_mul_diag₂]
  congr 6
  ext κ
  congr 3
  ext1 i
  simp only [Pi.mul_apply, Pi.add_apply, _root_.zpow_add]
  rw [mul_comm (L.ϖ ^ j i), mul_assoc, mul_div_cancel, mul_comm]
theorem Cell.norm_q (j : ℤ) : ‖(q v : ℂ) ^ j‖ = q v ^ j := by
  rw [_root_.norm_zpow, Complex.norm_real, Real.norm_of_nonneg (zero_lt_one.trans one_lt_q).le]
theorem norm_cell_le (A : GLv v m → ℂ) (l) : ‖cell L.μ L.ϖ A l‖ ≤ ‖cell L.μ L.ϖ (fun h => (‖A h‖ : ℂ)) l‖ := by
  obtain ⟨_, _, P, -, -, -, -, H⟩ := exists_mean L m
  rw [H, H, norm_mul, norm_mul, integral_complex_ofReal, Complex.norm_real]
  exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans (Real.le_norm_self _)) (norm_nonneg _)
theorem norm_cell_le' {C : ℝ} (h : ∀ κ ∈ KO v m, ‖A (dg (fun i => L.ϖ ^ l i) * κ)‖ ≤ C) : ‖cell L.μ L.ϖ A l‖ ≤ q v ^ twoRhoPairing l * C := by
  obtain ⟨_, _, P, _, -, -, -, H⟩ := exists_mean L m
  rw [H, norm_mul, ← Cell.norm_q]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  simpa using norm_integral_le_of_norm_le_const (μ := P) (.of_forall fun κ : KO v m => h κ κ.2)
theorem cell_nonneg {a : GLv v m → ℝ} (h : ∀ g, 0 ≤ a g) (l) : cell L.μ L.ϖ (fun g => (a g : ℂ)) l = (‖cell L.μ L.ϖ (fun g => (a g : ℂ)) l‖ : ℂ) := by
  obtain ⟨_, _, P, -, -, -, -, H⟩ := exists_mean L m
  rw [H, norm_mul, Cell.norm_q, integral_complex_ofReal, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ => h _)]
  push_cast; rfl
theorem cell_mono {b : GLv v m → ℝ} (hb : Continuous b) (h : ∀ g, ‖A g‖ ≤ b g) (l) : ‖cell L.μ L.ϖ A l‖ ≤ ‖cell L.μ L.ϖ (fun g => (b g : ℂ)) l‖ := by
  obtain ⟨_, _, P, _, -, -, -, H⟩ := exists_mean L m
  rw [H, H, norm_mul, norm_mul, integral_complex_ofReal, Complex.norm_real]
  exact mul_le_mul_of_nonneg_left ((norm_integral_le_of_norm_le (Cell.int P hb _) (.of_forall fun _ => h _)).trans (Real.le_norm_self _)) (norm_nonneg _)
theorem cell_pos {a : GLv v m → ℝ} (ha : Continuous a) (h : ∀ g, 0 ≤ a g) {κ} (hκ : κ ∈ KO v m) (h0 : a (dg (fun i => L.ϖ ^ l i) * κ) ≠ 0) : cell L.μ L.ϖ (fun g => (a g : ℂ)) l ≠ 0 := by
  obtain ⟨_, _, P, _, -, -, _, H⟩ := exists_mean L m
  rw [H, integral_complex_ofReal]
  refine mul_ne_zero (zpow_ne_zero _ Cell.q0) (Complex.ofReal_ne_zero.2 (ne_of_gt ?_))
  exact integral_pos_of_integrable_nonneg_nonzero (x := ⟨κ, hκ⟩) (by fun_prop) (Cell.int P ha _) (fun _ => h _) h0
theorem norm_det_cell {κ : GLv v m} (hκ : κ ∈ KO v m) (l : Fin m → ℤ) : ‖(dg (fun i => L.ϖ ^ l i) * κ).val.det‖ = q v ^ (-∑ i, l i) := by
  rw [Units.val_mul, det_mul, norm_mul, (mem_integralGL_iff_norm_det_eq_one.1 hκ).2, mul_one, ← Cell.norm_pow L]
  have (s : Finset (Fin m)) : L.ϖ ^ ∑ i ∈ s, l i = ∏ i ∈ s, L.ϖ ^ l i := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, _root_.zpow_add, ih]
  simp [dg, this]
theorem cell_power' (n : ℕ) (A : GLv v m → ℂ) (s : ℂ) (l) : cell L.μ L.ϖ (power n A s) l = cell L.μ L.ϖ A l * qs v (s - (n - m) / 2) ^ ∑ i, l i := by
  rw [mul_comm, ← cell_smul]
  refine cell_congr L fun κ hκ => ?_
  rw [power, norm_det_cell L hκ, mul_comm, qs, cpow_def_of_ne_zero Cell.q0, ← Complex.exp_int_mul, Real.log_zpow, ← Complex.ofReal_log (zero_lt_one.trans one_lt_q).le]
  congr 2
  push_cast; ring
theorem cell_power (n : ℕ) (A : GLv v m → ℂ) (s : ℂ) (l) : cell L.μ L.ϖ (power n A s) l = cell L.μ L.ϖ (power n A 0) l * qs v s ^ ∑ i, l i := by
  rw [cell_power', cell_power', mul_assoc, ← mul_zpow, qs, qs, qs, ← cpow_add _ _ Cell.q0]
  congr 3
  ring
theorem smoothUnipotentInvariant_power (n : ℕ) (h : SmN v A) (s : ℂ) : SmN v (power n A s) := by
  obtain ⟨h1, t, ht, h2⟩ := h
  refine ⟨fun y g hy => ?_, t, ht, fun κ hκ h g => ?_⟩
  · simp only [power, h1 y g hy, Units.val_mul, det_mul, uni_det hy, one_mul]
  · simp only [power, h2 κ hκ h, Units.val_mul, det_mul, norm_mul, (mem_integralGL_iff_norm_det_eq_one.1 hκ).2, mul_one]
theorem iwasawa (g : GLv v m) : ∃! l : Fin m → ℤ, ∃ u, Uni u ∧ ∃ κ ∈ KO v m, g = u * (dg (fun i => L.ϖ ^ l i) * κ) := by
  simpa only [mul_assoc, exists_and_left] using Main.Top.everyPlace_iwa_holds K v m L.ϖ L.unif g

theorem Cell.part {X : Type} [NormedAddCommGroup X] [IsUltrametricDist X] {S : Set X} (hS : IsCompact S) {r : ℝ} (hr : 0 < r) :
    ∃ T : Finset X, (∀ y ∈ T, y ∈ S) ∧ ∀ x ∈ S, ∃ y ∈ T, ‖x - y‖ ≤ r ∧ ∀ z ∈ T, ‖x - z‖ ≤ r → z = y := by
  let f : X → X := fun x => Classical.epsilon fun y => y ∈ S ∧ y ∈ Metric.closedBall x r
  have f1 {x y} (h : y ∈ Metric.closedBall x r) : f y = f x := by
    simp only [f, IsUltrametricDist.closedBall_eq_of_mem h]
  have f2 {x} (h : x ∈ S) : f x ∈ S ∧ f x ∈ Metric.closedBall x r := Classical.epsilon_spec (p := fun y => y ∈ S ∧ y ∈ Metric.closedBall x r) ⟨x, h, Metric.mem_closedBall_self hr.le⟩
  have f3 : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    filter_upwards [Metric.closedBall_mem_nhds x hr] with y hy using f1 hy
  have := isCompact_iff_compactSpace.1 hS
  have f4 := (f3.comp_continuous (continuous_subtype_val (p := (· ∈ S)))).range_finite
  refine ⟨f4.toFinset, fun y hy => ?_, fun x hx => ⟨f x, f4.mem_toFinset.2 ⟨⟨x, hx⟩, rfl⟩, mem_closedBall_iff_norm'.1 (f2 hx).2, fun z hz h => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := f4.mem_toFinset.1 hy
    exact (f2 x.2).1
  · obtain ⟨y, rfl⟩ := f4.mem_toFinset.1 hz
    exact (f1 (f2 y.2).2).symm.trans (f1 (mem_closedBall_iff_norm'.2 h))
theorem Cell.finsupp {X : Type} (T : Finset X) (c : X → ℂ) : ∃ ν : X →₀ ℂ, ν.support ⊆ T ∧ ∀ {M : Type} [AddCommMonoid M] (f : X → ℂ → M), (∀ x, f x 0 = 0) → ν.sum f = ∑ x ∈ T, f x (c x) :=
  ⟨Finsupp.onFinset T (fun x => if x ∈ T then c x else 0) fun x h => by_contra fun h' => h (ite_eq_right h'), Finsupp.support_onFinset_subset, fun f hf => by
    rw [Finsupp.onFinset_sum _ hf]
    exact Finset.sum_congr rfl fun x hx => by rw [ite_eq_left hx]⟩

def ballTruncatedRowCharacter (ψ : AddChar (kv v) ℂ) (a : (kv v)ˣ) (b c x : Fin m → kv v) : ℂ := if ‖x - b‖ ≤ ‖a.val‖ then ψ (x ⬝ᵥ c) else 0
theorem Cell.char (c : Fin m → kv v) : IsLocallyConstant fun x : Fin m → kv v => L.ψ (x ⬝ᵥ c) :=
  L.self.locallyConstant.comp_continuous (by fun_prop)
theorem isLocallyConstant_hasCompactSupport_wave (a : (kv v)ˣ) (b c : Fin m → kv v) : IsLocallyConstant (ballTruncatedRowCharacter L.ψ a b c) ∧ HasCompactSupport (ballTruncatedRowCharacter L.ψ a b c) := by
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, HasCompactSupport.intro (isCompact_closedBall b ‖a.val‖) fun x hx => ite_eq_right (mt mem_closedBall_iff_norm.2 hx)⟩
  filter_upwards [Metric.closedBall_mem_nhds x (norm_pos_iff.2 a.ne_zero), (Cell.char L c).eventually_eq x] with y hy e
  rw [mem_closedBall_iff_norm] at hy
  exact if_congr ⟨WeightedShifting.TestFunctionsFourierInversion.triVec (by rwa [norm_sub_rev]), WeightedShifting.TestFunctionsFourierInversion.triVec hy⟩ e rfl
theorem fourier_wave₂ (a : (kv v)ˣ) (b c y : Fin m → kv v) :
    hat L.μ L.ψ (ballTruncatedRowCharacter L.ψ a b c) y = ((‖a.val‖ / √‖L.δ.val‖ : ℝ) : ℂ) ^ m * L.ψ (b ⬝ᵥ c) * ballTruncatedRowCharacter L.ψ (L.δ / a) (-c) b y := by
  have := L.self.haar
  have e (x : Fin m → kv v) : ballTruncatedRowCharacter L.ψ a b c x * L.ψ (x ⬝ᵥ y) = ∏ k, if ‖x k - b k‖ ≤ ‖a.val‖ then L.ψ (x k * (y + c) k) else 0 := by
    rw [ballTruncatedRowCharacter, ite_mul, zero_mul, ← AddChar.map_add_eq_mul, ← dotProduct_add, add_comm c, Fintype.prod_ite_zero, ← WeightedShifting.TestFunctionsFourierInversion.map_sum]
    congr 1
    simp [pi_norm_le_iff_of_nonneg (norm_nonneg a.val)]
  simp only [hat, e]
  rw [WeightedShifting.vec, integral_fintype_prod_eq_prod fun k (z : kv v) => if ‖z - b k‖ ≤ ‖a.val‖ then L.ψ (z * (y + c) k) else 0]
  simp only [WeightedShifting.TestFunctionsFourierInversion.ball' L.self]
  rw [ballTruncatedRowCharacter, mul_ite, mul_zero, Fintype.prod_ite_zero, sub_neg_eq_add, mul_assoc, ← AddChar.map_add_eq_mul, dotProduct_comm y, ← dotProduct_add, add_comm c,
    Finset.prod_mul_distrib, ← WeightedShifting.TestFunctionsFourierInversion.map_sum]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  simp only [Units.val_div_eq_div_val, norm_div, norm_mul, le_div_iff₀' (norm_pos_iff.2 a.ne_zero), Finset.mem_univ, forall_const]
theorem test_span {Φ : (Fin m → kv v) → ℂ} (h : IsLocallyConstant Φ) (h' : HasCompactSupport Φ) :
    ∃ ε > (0 : ℝ), ∀ a : (kv v)ˣ, ‖a.val‖ ≤ ε → ∃ ν : (Fin m → kv v) →₀ ℂ, Φ = ν.sum fun b z => z • ballTruncatedRowCharacter L.ψ a b 0 := by
  obtain ⟨R, hR⟩ := h'.isCompact.isBounded.subset_closedBall 0
  obtain ⟨ε, h0, hε⟩ := WeightedShifting.TestFunctionsFourierInversion.lebesgue h R
  refine ⟨ε / 2, by positivity, fun a ha => ?_⟩
  obtain ⟨T, T1, T2⟩ := Cell.part (isCompact_closedBall (0 : Fin m → kv v) R) (norm_pos_iff.2 a.ne_zero)
  obtain ⟨ν, -, hν⟩ := Cell.finsupp T Φ
  refine ⟨ν, funext fun x => ?_⟩
  have k (y) (hy : y ∈ T) (hx : ‖x - y‖ ≤ ‖a.val‖) : Φ x = Φ y := hε y x (by simpa using T1 y hy) (by linarith)
  rw [hν _ (by simp), Finset.sum_apply]
  simp only [Pi.smul_apply, ballTruncatedRowCharacter, dotProduct_zero, AddChar.map_zero_eq_one, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hx : Φ x = 0
  · exact hx.trans (Finset.sum_eq_zero fun y hy => ite_eq_right_iff.2 fun e => (k y hy e).symm.trans hx).symm
  · obtain ⟨y, hy, y1, y2⟩ := T2 x (hR (subset_tsupport _ hx))
    rw [Finset.sum_eq_single_of_mem y hy fun z hz e => ite_eq_right fun e' => e (y2 z hz e'), ite_eq_left y1, k y hy y1]
theorem hat_smul (z : ℂ) (Φ : (Fin m → kv v) → ℂ) : hat L.μ L.ψ (z • Φ) = z • hat L.μ L.ψ Φ := by
  ext y
  simp only [hat, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
theorem hat_add {Φ Ψ : (Fin m → kv v) → ℂ} (h : IsLocallyConstant Φ) (h' : HasCompactSupport Φ) (k : IsLocallyConstant Ψ) (k' : HasCompactSupport Ψ) :
    hat L.μ L.ψ (Φ + Ψ) = hat L.μ L.ψ Φ + hat L.μ L.ψ Ψ := by
  have := L.self.haarVec m
  ext y
  simp only [hat, Pi.add_apply, add_mul]
  exact integral_add ((h.continuous.mul (Cell.char L y).continuous).integrable_of_hasCompactSupport h'.mul_right)
    ((k.continuous.mul (Cell.char L y).continuous).integrable_of_hasCompactSupport k'.mul_right)
variable (v m) in
def Cell.rowTestFunctions : Submodule ℂ ((Fin m → kv v) → ℂ) where
  carrier := {Φ | IsLocallyConstant Φ ∧ HasCompactSupport Φ}
  zero_mem' := ⟨IsLocallyConstant.zero, HasCompactSupport.zero⟩
  add_mem' h h' := ⟨h.1.add h'.1, h.2.add h'.2⟩
  smul_mem' a _ h := ⟨h.1.comp (a * ·), h.2.comp_left (g := (a * ·)) (mul_zero a)⟩
theorem Cell.ind (p : ((Fin m → kv v) → ℂ) → Prop) (w : ∀ a b, p (ballTruncatedRowCharacter L.ψ a b 0)) (s : ∀ (z : ℂ) Φ, p Φ → p (z • Φ))
    (ad : ∀ Φ ∈ Cell.rowTestFunctions v m, ∀ Ψ ∈ Cell.rowTestFunctions v m, p Φ → p Ψ → p (Φ + Ψ)) {Φ} (h : Φ ∈ Cell.rowTestFunctions v m) : p Φ := by
  obtain ⟨ε, h0, hε⟩ := test_span L h.1 h.2
  obtain ⟨a, ha⟩ := L.self.exists_small h0
  obtain ⟨ν, rfl⟩ := hε a ha.le
  refine (Finset.sum_induction _ (fun Φ => Φ ∈ Cell.rowTestFunctions v m ∧ p Φ) (fun Φ Ψ k k' => ⟨add_mem k.1 k'.1, ad _ k.1 _ k'.1 k.2 k'.2⟩)
    ⟨zero_mem _, by simpa using s 0 _ (w a 0)⟩ fun b _ => ⟨Submodule.smul_mem _ _ (isLocallyConstant_hasCompactSupport_wave L a b 0), s _ _ (w a b)⟩).2
theorem Cell.fourier_wave_zero (a : (kv v)ˣ) (b : Fin m → kv v) : hat L.μ L.ψ (ballTruncatedRowCharacter L.ψ a b 0) = ((‖a.val‖ / √‖L.δ.val‖ : ℝ) : ℂ) ^ m • ballTruncatedRowCharacter L.ψ (L.δ / a) 0 b := by
  ext y
  simp [fourier_wave₂]
theorem Cell.hat_mem {Φ} (h : Φ ∈ Cell.rowTestFunctions v m) : hat L.μ L.ψ Φ ∈ Cell.rowTestFunctions v m :=
  Cell.ind L (fun Φ => hat L.μ L.ψ Φ ∈ Cell.rowTestFunctions v m) (fun a b => by rw [Cell.fourier_wave_zero]; exact Submodule.smul_mem _ _ (isLocallyConstant_hasCompactSupport_wave L ..))
    (fun z Φ k => by rw [hat_smul]; exact Submodule.smul_mem _ _ k) (fun Φ h Ψ h' k k' => by rw [hat_add L h.1 h.2 h'.1 h'.2]; exact add_mem k k') h
theorem test_hat {Φ : (Fin m → kv v) → ℂ} (h : IsLocallyConstant Φ) (h' : HasCompactSupport Φ) :
    IsLocallyConstant (hat L.μ L.ψ Φ) ∧ HasCompactSupport (hat L.μ L.ψ Φ) ∧ hat L.μ L.ψ (hat L.μ L.ψ⁻¹ Φ) = Φ := by
  refine ⟨(Cell.hat_mem L ⟨h, h'⟩).1, (Cell.hat_mem L ⟨h, h'⟩).2, Cell.ind L.inv (fun Φ => hat L.μ L.ψ (hat L.inv.μ L.inv.ψ Φ) = Φ) (fun a b => ?_) (fun z Φ k => ?_) (fun Φ h Ψ h' k k' => ?_) ⟨h, h'⟩⟩
  · have e : ballTruncatedRowCharacter L.inv.ψ (L.inv.δ / a) 0 b = ballTruncatedRowCharacter L.ψ (L.δ / a) 0 (-b) := by
      ext x
      simp [ballTruncatedRowCharacter, Place.inv, AddChar.inv_apply]
    have v : ‖a.val‖ / √‖L.inv.δ.val‖ * (‖(L.δ / a).val‖ / √‖L.δ.val‖) = 1 := by
      have ha := norm_pos_iff.2 a.ne_zero
      have hδ := norm_pos_iff.2 L.δ.ne_zero
      change ‖a.val‖ / √‖L.δ.val‖ * _ = _
      rw [Units.val_div_eq_div_val, norm_div, div_mul_div_comm, Real.mul_self_sqrt hδ.le]
      field_simp
    ext x
    rw [Cell.fourier_wave_zero, hat_smul, e, Pi.smul_apply, fourier_wave₂, smul_eq_mul, ← mul_assoc, ← mul_assoc, ← mul_pow, ← Complex.ofReal_mul, v, div_div_cancel]
    simp [ballTruncatedRowCharacter]
  · rw [hat_smul, hat_smul, k]
  · have a := Cell.hat_mem L.inv h
    have b := Cell.hat_mem L.inv h'
    rw [hat_add _ h.1 h.2 h'.1 h'.2, hat_add _ a.1 a.2 b.1 b.2, k, k']
theorem Cell.haar (j m : ℕ) : (muM L.μ j m).IsAddHaarMeasure := by
  have := L.self.haarVec m
  exact Measure.pi.isAddHaarMeasure fun _ : Fin j => WeightedShifting.vec L.μ m
theorem integral_ball (j : ℕ) (B : ℝ) (t : kv v) (ht : t ≠ 0) : ∃ ν : (Fin j → Fin m → kv v) →₀ ℂ, (∀ x ∈ ν.support, ‖x‖ ≤ B) ∧ ∀ F : (Fin j → Fin m → kv v) → ℂ,
    (∀ x y, ‖x‖ ≤ B → ‖y‖ ≤ B → ‖x - y‖ ≤ ‖t‖ → F x = F y) → ∫ x in {x | ‖x‖ ≤ B}, F x ∂muM L.μ j m = ν.sum fun x z => z * F x := by
  have := Cell.haar L j m
  have hS : IsCompact {x : Fin j → Fin m → kv v | ‖x‖ ≤ B} := by simpa [Metric.closedBall] using isCompact_closedBall (0 : Fin j → Fin m → kv v) B
  obtain ⟨T, T1, T2⟩ := Cell.part hS (norm_pos_iff.2 ht)
  have : IsFiniteMeasure ((muM L.μ j m).restrict {x | ‖x‖ ≤ B}) := isFiniteMeasure_restrict.2 hS.measure_lt_top.ne
  obtain ⟨ν, h1, hν⟩ := Cell.finsupp T fun y => ((muM L.μ j m).restrict {x | ‖x‖ ≤ B}).real (Metric.closedBall y ‖t‖)
  refine ⟨ν, fun x hx => T1 x (h1 hx), fun F hF => ?_⟩
  rw [hν _ (by simp), setIntegral_congr_fun hS.measurableSet (g := fun x => ∑ y ∈ T, (Metric.closedBall y ‖t‖).indicator (fun _ => F y) x) fun x hx => ?_,
    integral_finsetSum _ fun y _ => (integrable_const _).indicator measurableSet_closedBall]
  · simp only [integral_indicator_const _ measurableSet_closedBall, Complex.real_smul]
  · obtain ⟨y, hy, y1, y2⟩ := T2 x hx
    simp only [Set.indicator_apply, mem_closedBall_iff_norm]
    rw [Finset.sum_eq_single_of_mem y hy fun z hz e => ite_eq_right fun e' => e (y2 z hz e'), ite_eq_left y1, hF x y hx (T1 y hy) y1]
theorem volume_ball (j : ℕ) (a : (kv v)ˣ) : (muM L.μ j m).real {x | ‖x‖ ≤ ‖a.val‖} = (‖a.val‖ / √‖L.δ.val‖) ^ (j * m) := by
  have := L.self.haar
  have e : {x : Fin j → Fin m → kv v | ‖x‖ ≤ ‖a.val‖} = Set.univ.pi fun _ => Set.univ.pi fun _ => {x | ‖x‖ ≤ ‖a.val‖} := by
    ext x
    simp [pi_norm_le_iff_of_nonneg (norm_nonneg a.val)]
  rw [← L.self.ball, e, Measure.real, muM, Measure.pi_pi]
  simp only [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow, Measure.real, ← pow_mul, mul_comm]

end GeneralLinearForms.Pairs
