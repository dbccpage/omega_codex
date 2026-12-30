import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.CellIntegral

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Pairs.Twists
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top
open GeneralLinearForms.GodementJacquet (Mx ex0 muM TsF)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n : ℕ} (L : Place v)

theorem ball_const (a : (kv v)ˣ) (b : Mx n (kv v)) (z : ℂ) {F : Mx n (kv v) → ℂ} (h : ∀ x, F x = if ∀ i k, ‖x i k - b i k‖ ≤ ‖a.val‖ then z else 0) :
    ∫ x, F x ∂muM L.μ n n = ((‖a.val‖ / √‖L.δ.val‖ : ℝ) : ℂ) ^ (n * n) * z := by
  have : ProperSpace (kv v) := (s_GodementJacquet_St_lcF K v).1
  have := L.self.haar
  have : (muM L.μ n n).IsAddHaarMeasure := by
    have : (Measure.pi fun _ : Fin n => L.μ).IsAddHaarMeasure := inferInstance
    have : SigmaFinite (Measure.pi fun _ : Fin n => L.μ) := inferInstance
    exact Measure.pi.isAddHaarMeasure _
  rw [← integral_add_left_eq_self F b, show (fun x => F (b + x)) = {x | ‖x‖ ≤ ‖a.val‖}.indicator fun _ => z from funext fun x => by
    simp [h, Set.indicator_apply, pi_norm_le_iff_of_nonneg], integral_indicator_const _ (measurableSet_le (by fun_prop) measurable_const), volume_ball]
  simp

def test (c e : (kv v)ˣ) (x : Mx n (kv v)) : ℂ := ∏ i, ballTruncatedRowCharacter L.ψ e (Pi.single i 1) (Pi.single i (-c.val)) (x i)

theorem prod_wave_eq_ite_trace (a : (kv v)ˣ) (b c : kv v) (x : Mx n (kv v)) :
    ∏ i, ballTruncatedRowCharacter L.ψ a (Pi.single i b) (Pi.single i c) (x i) = if ∀ i k, ‖x i k - (b • (1 : Matrix (Fin n) (Fin n) (kv v))) i k‖ ≤ ‖a.val‖ then L.ψ (c * (of x).trace) else 0 := by
  have e : ∀ i, ‖x i - Pi.single i b‖ ≤ ‖a.val‖ ↔ ∀ k, ‖x i k - (b • (1 : Matrix (Fin n) (Fin n) (kv v))) i k‖ ≤ ‖a.val‖ := fun i => by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    refine forall_congr' fun k => ?_
    by_cases h : i = k
    · subst h; simp
    · simp [h, Ne.symm h]
  simp only [ballTruncatedRowCharacter, e, Fintype.prod_ite_zero, dotProduct_single]
  congr 1
  rw [trace, Finset.mul_sum]
  simp only [mul_comm c]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert i s h ih => simp_all [AddChar.map_add_eq_mul]

theorem test_mem (c e : (kv v)ˣ) : test L c e ∈ TsF (kv v) n := by
  have : ProperSpace (kv v) := (s_GodementJacquet_St_lcF K v).1
  refine ⟨?_, HasCompactSupport.intro (isCompact_closedBall (of.symm (1 : Matrix (Fin n) (Fin n) (kv v))) ‖e.val‖) fun x hx => ?_⟩
  · unfold test
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => exact IsLocallyConstant.const _
    | insert i s h ih =>
      simp only [Finset.prod_insert h]
      exact ((isLocallyConstant_hasCompactSupport_wave L e _ _).1.comp_continuous (continuous_apply i)).mul ih
  · rw [test, prod_wave_eq_ite_trace, ite_eq_right fun h => hx ?_]
    simpa [dist_eq_norm, pi_norm_le_iff_of_nonneg] using h

theorem transform_test (h : IsStandard L.μ L.ψ) (c e : (kv v)ˣ) (y : Mx n (kv v)) : transform L.μ (test L c e) y =
    if ∀ i k, ‖y i k - (c.val • (1 : Matrix (Fin n) (Fin n) (kv v))) i k‖ ≤ ‖(L.δ / e).val‖ then ((‖e.val‖ / √‖L.δ.val‖ : ℝ) : ℂ) ^ (n * n) * L.ψ (-c.val) ^ n * L.ψ (of y).trace else 0 := by
  have : ProperSpace (kv v) := (s_GodementJacquet_St_lcF K v).1
  have := L.self.haar
  have e1 : transform L.μ (test L c e) y = ∏ i, hat L.μ L.ψ (ballTruncatedRowCharacter L.ψ e (Pi.single i 1) (Pi.single i (-c.val))) (fun k => y k i) := by
    unfold hat WeightedShifting.vec
    rw [← integral_fintype_prod_eq_prod]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [test, Finset.prod_mul_distrib, ← h.1]
    congr 1
    rw [trace]
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert i s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, AddChar.map_add_eq_mul, ih]; rfl
  simp only [e1, fourier_wave₂, Finset.prod_mul_distrib, ← Pi.single_neg, neg_neg]
  rw [prod_wave_eq_ite_trace L _ _ _ fun i k => y k i]
  have sy : ∀ i k, (c.val • (1 : Matrix (Fin n) (Fin n) (kv v))) i k = (c.val • (1 : Matrix (Fin n) (Fin n) (kv v))) k i := fun i k => by simp [one_apply, eq_comm]
  split_ifs with h1 h2 h2
  · simp [pow_mul, trace]
  · exact (h2 fun i k => sy i k ▸ h1 k i).elim
  · exact (h1 fun i k => sy i k ▸ h2 k i).elim
  · simp

variable [AdeleTopologyProperties K]
theorem gamma (h : IsStandard L.μ L.ψ) {D} (hD : IsDif D) {C : Set (GLv v n → ℂ)} {β a w} (E : IsEpsilon C β a w) {c e : (kv v)ˣ} (S : L.Scale c e) {φ} (hφ : φ ∈ C) (φ1 : φ 1 ≠ 0)
    (ty : ∀ k ∈ PrincipalCongruenceSubgroup₉ v n e.val, ∀ g, φ (g * k) = L.ψ (c * (k.val - 1).trace) * φ g) {Ω : ℂ} (Ω0 : Ω ≠ 0) (ce : ∀ g, φ (g * blockScalarDiagonal n c) = Ω * φ g) (s : ℂ) :
    w * ((q v ^ a * ‖pv v D.val‖ ^ n : ℝ) : ℂ) ^ (1 / 2 - s) * eulerFactorPolynomial β (qs v s) = L.stable n Ω c s * EpsilonFactors₂.eul' v β (qs v s) := by
  have := L.self.haar
  have La := s_laurent K v
  obtain ⟨F, F', ⟨m, i⟩, ⟨m', i'⟩, H⟩ := E L.μ D hD _ (test_mem L c e) φ hφ
  have δ0 : 0 < √‖L.δ.val‖ := by have := L.δ.ne_zero; positivity
  have c0 : 0 < ‖c.val‖ := by have := c.ne_zero; positivity
  have e0 : 0 < ‖e.val‖ := by have := e.ne_zero; positivity
  have o : overSelfDual L.μ D n = 1 := by
    have := L.self.ball 1
    simp only [Units.val_one, norm_one] at this
    rw [overSelfDual, this, ← Place.norm_δ h hD, div_mul_cancel₀ _ δ0.ne', one_pow]
  set V : ℂ := ((‖e.val‖ / √‖L.δ.val‖ : ℝ) : ℂ) ^ (n * n) with hV
  have V0 : V ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 (by positivity))
  have tr : ∀ k : GLv v n, L.ψ (c * (k.val - 1).trace) = L.ψ (-c.val) ^ n * L.ψ (c * k.val.trace) := fun k => by
    rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul]; congr 1; simp; ring
  have Z : ∀ s, ∫ x, integrand (test L c e) φ s x ∂muM L.μ n n = V * (L.ψ (-c.val) ^ n * φ 1) := fun s => ball_const L e (of.symm 1) _ fun x => by
    rw [integrand, test, prod_wave_eq_ite_trace, one_smul]
    split_ifs with h1 h2 h2
    · obtain ⟨k, hk, ek⟩ := exists_Kl S.1 (x := of x) h1
      obtain rfl : x = of.symm k.val := by rw [ek]; rfl
      have := ty k hk 1
      rw [one_mul] at this
      rw [extendByZero_val, this, tr, Equiv.apply_symm_apply, EpsilonFactors₂.DeepTwists.det_kl hk, neg_mul, AddChar.map_neg_eq_inv L.ψ (_ * _)]
      have : L.ψ (c * k.val.trace) ≠ 0 := norm_ne_zero_iff.1 (by simp [L.self.norm])
      simp; field_simp
    · exact (h2 h1).elim
    · exact (h1 h2).elim
    · simp
  have ne : ‖(L.δ / e).val‖ = ‖c.val‖ * ‖e.val‖ := by rw [Units.val_div_eq_div_val, norm_div, ← S.2]; field_simp
  have Z' : ∀ s, ∫ x, integrand (transform L.μ (test L c e)) (fun h => φ h⁻¹) s x ∂muM L.μ n n = V * Ω⁻¹ * φ 1 * exp (n * (s - 1 / 2) * Real.log ‖c.val‖) := fun s => by
    rw [ball_const L (L.δ / e) (of.symm (c.val • 1)) (V * Ω⁻¹ * φ 1 * exp ((s - (n + 1) / 2) * (n * Real.log ‖c.val‖))) fun x => ?_]
    · have : ‖(L.δ / e).val‖ / √‖L.δ.val‖ = Real.exp (Real.log ‖c.val‖ / 2) := by
        rw [ne, mul_div_assoc, S.vol, Real.exp_half, Real.exp_log c0, ← div_eq_mul_inv, Real.div_sqrt]
      rw [this, ofReal_exp, ← exp_nat_mul, mul_left_comm, ← exp_add]
      congr 2; push_cast; ring
    rw [integrand, transform_test L h]
    split_ifs with h1 h2 h2
    · obtain ⟨k, hk, ek⟩ := exists_Kl S.1 (x := (c.val)⁻¹ • of x) fun i j => by
        have := h1 i j
        rw [ne, ← inv_mul_le_iff₀ c0, ← norm_inv, ← norm_mul] at this
        convert this using 2
        simp [mul_sub]
      have dv : (blockScalarDiagonal n c : GLv v n).val = c.val • 1 := by ext i j; simp [blockScalarDiagonal, diagonal_apply, one_apply]
      have ev : (blockScalarDiagonal n c * k).val = c.val • k.val := by rw [Units.val_mul, dv, smul_mul_assoc, one_mul]
      obtain rfl : x = of.symm (blockScalarDiagonal n c * k).val := by rw [ev, ek, smul_smul, mul_inv_cancel₀ c.ne_zero, one_smul]; rfl
      have t1 := ty k hk k⁻¹
      have t2 := ce (blockScalarDiagonal n c * k)⁻¹
      rw [inv_mul_cancel, tr] at t1
      rw [_root_.mul_inv_rev, inv_mul_cancel_right, ← _root_.mul_inv_rev] at t2
      rw [extendByZero_val, Equiv.apply_symm_apply, ev, det_smul, norm_mul, EpsilonFactors₂.DeepTwists.det_kl hk, trace_smul, smul_eq_mul, t1, t2, ← hV]
      simp; field_simp
    · exact (h2 h1).elim
    · exact (h1 h2).elim
    · simp
  obtain ⟨j, hj⟩ := norm_zpow c
  have e1 := La.same ((n + 1) / 2) F m _ ((laurent v).smul_mem (V * (L.ψ (-c.val) ^ n * φ 1)) (La.euler β).1) fun s hs => by
    rw [(i s hs.le).2, Z, mul_comm]; rfl
  have e2 := La.same ((n + 1) / 2) F' m' (fun s => eulerFactorPolynomial (β.map conj) (qs v s) * (V * Ω⁻¹ * φ 1 * exp (n * (s - 1 / 2) * Real.log ‖c.val‖)))
    (La.mul _ (La.euler _).1 _ (by
      convert (laurent v).smul_mem (V * Ω⁻¹ * φ 1 * exp (n * (- 1 / 2) * Real.log ‖c.val‖)) (Submodule.subset_span ⟨-(j * n), rfl⟩) using 1
      funext s
      simp only [Pi.smul_apply, smul_eq_mul, EpsilonFactors₂.Loc.residueCpow_eq_exp, ← exp_int_mul, hj, Real.log_zpow, mul_assoc _ (exp _), ← exp_add]
      congr 2; push_cast; ring)) fun s hs => by rw [(i' s hs.le).2, Z']
  have := H s
  rw [e1, e2, o] at this
  have q' : qs v (1 - s) = (q v : ℂ)⁻¹ * (qs v s)⁻¹ := by
    rw [qs, qs, neg_sub, cpow_sub _ _ (EpsilonFactors₂.Loc.q0 v), cpow_neg, cpow_one, inv_inv, div_eq_inv_mul]
  have p : L.ψ (n * c.val) * L.ψ (-c.val) ^ n = 1 := by rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul]; simp
  simp only [Pi.smul_apply, smul_eq_mul, q', ← EpsilonFactors₂.Loc.eul'_eq] at this
  rw [Place.stable, cpow_def_of_ne_zero (x := (‖c.val‖ : ℝ)) (ofReal_ne_zero.2 c0.ne'), ← ofReal_log c0.le, show (Real.log ‖c.val‖ : ℂ) * (n * (1 / 2 - s)) = n * (1 - s - 1 / 2) * Real.log ‖c.val‖ by ring]
  refine mul_left_cancel₀ (mul_ne_zero V0 φ1) ?_
  rw [ofReal_one] at this
  generalize ((_ : ℝ) : ℂ) ^ (1 / 2 - s) = P at *
  linear_combination -L.ψ (n * c.val) * this - V * φ 1 * w * P * eulerFactorPolynomial β (qs v s) * p

end GeneralLinearForms.Pairs.Twists
