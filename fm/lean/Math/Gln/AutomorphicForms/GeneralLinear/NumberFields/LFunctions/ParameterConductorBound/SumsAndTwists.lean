import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.Steps

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Zeros QuaternionForms QuaternionForms.Cone LanglandsGroupTheory
open GaussianFoundations.SlidingFunctions.Consequences (transform)
open scoped Classical ComplexConjugate ContDiff

noncomputable section
namespace GeneralLinearForms.B
open GeneralLinearForms.SatakeSystemBackground
namespace closed

theorem order {f : ℂ → ℂ} {K c : ℝ} (d : Differentiable ℂ f) (hK : 0 ≤ K) (hc : 0 ≤ c)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C, ∀ s, ‖f s‖ ≤ C * Real.exp (K * (‖s‖ + c) ^ (1 + ε))) : LFun.IsEntireOfOrderOne f := by
  refine ⟨d, fun ε hε => ?_⟩
  obtain ⟨C, hC⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨R, hR⟩ := eventually_atTop.1 (((tendsto_rpow_atTop (half_pos hε)).eventually_ge_atTop (K * 2 ^ (1 + ε / 2))).and
    ((eventually_ge_atTop c).and (eventually_gt_atTop 0)))
  refine ⟨|C| * Real.exp (K * (|R| + c) ^ (1 + ε / 2)), fun s => (hC s).trans ?_⟩
  rw [mul_assoc, ← Real.exp_add]
  gcongr
  · exact le_abs_self C
  rcases le_total ‖s‖ |R| with l | l
  · refine le_add_of_le_of_nonneg (by gcongr) (by positivity)
  · obtain ⟨h1, h2, h3⟩ := hR ‖s‖ ((le_abs_self R).trans l)
    refine le_add_of_nonneg_of_le (by positivity) ?_
    calc K * (‖s‖ + c) ^ (1 + ε / 2) ≤ K * (2 * ‖s‖) ^ (1 + ε / 2) := by gcongr; linarith
      _ = K * 2 ^ (1 + ε / 2) * ‖s‖ ^ (1 + ε / 2) := by rw [Real.mul_rpow zero_le_two h3.le, mul_assoc]
      _ ≤ ‖s‖ ^ (ε / 2) * ‖s‖ ^ (1 + ε / 2) := by gcongr
      _ = _ := by rw [← Real.rpow_add h3]; congr 1; ring

theorem zero : LFunctionData.zero.Ok 0 where
  roots := by simp [LFunctionData.zero]
  gamma := by simp [LFunctionData.zero]
  poles := by simp [LFunctionData.zero]
  QPositive := one_pos
  order := ⟨differentiable_const _, fun ε _ => ⟨1, fun s => by simp [LFunctionData.zero]; positivity⟩⟩
  zeros := by simp [LFunctionData.zero]
  eqn := ⟨1, by simp [LFunctionData.zero]⟩
  euler := by simp [LFunctionData.zero, LFunctionData.L, eulerFactorPolynomial, SelbergMembership.ig]
  sparse := by simp [LFunctionData.zero, summable_zero]
  ratio := by simp [LFunctionData.zero, hasSum_zero]

theorem add {A B : LFunctionData} {D E : ℕ} (a : A.Ok D) (b : B.Ok E) : (A.add B).Ok (D + E) where
  roots p := ⟨by simpa [LFunctionData.add] using add_le_add (a.roots p).1 (b.roots p).1,
    fun z hz => (Multiset.mem_add.1 hz).elim ((a.roots p).2 z) ((b.roots p).2 z)⟩
  gamma := ⟨by simp [LFunctionData.add, a.gamma.1, b.gamma.1], fun z hz => (Multiset.mem_add.1 hz).elim (a.gamma.2 z) (b.gamma.2 z)⟩
  poles := by simpa [LFunctionData.add] using add_le_add a.poles b.poles
  QPositive := mul_pos a.QPositive b.QPositive
  order := order (K := 2) (a.order.1.mul b.order.1) zero_le_two le_rfl fun ε hε => by
    obtain ⟨C, hC⟩ := a.order.2 ε hε
    obtain ⟨C', hC'⟩ := b.order.2 ε hε
    refine ⟨C * C', fun s => ?_⟩
    rw [add_zero, two_mul, Real.exp_add, mul_mul_mul_comm]
    exact (norm_mul_le _ _).trans (mul_le_mul (hC s) (hC' s) (norm_nonneg _) ((norm_nonneg _).trans (hC s)))
  zeros s h := (mul_eq_zero.1 h).elim (a.zeros s) (b.zeros s)
  eqn := by
    obtain ⟨η, h, e⟩ := a.eqn
    obtain ⟨η', h', e'⟩ := b.eqn
    refine ⟨η * η', by simp [h, h'], fun s => ?_⟩
    simp only [LFunctionData.add, Pi.mul_apply, map_mul]
    rw [e s, e' s]; ring
  euler s hs := by
    convert (a.euler s hs).mul (b.euler s hs) using 1
    · simp [LFunctionData.add, eulerFactorPolynomial, mul_comm]
    · simp only [LFunctionData.add, LFunctionData.L, SelbergMembership.ig, Multiset.map_add, Multiset.prod_add, Pi.mul_apply, ofReal_mul,
        mul_cpow_ofReal_nonneg a.QPositive.le b.QPositive.le, div_mul_div_comm]
      congr 1 <;> ring
  sparse t := by simpa [LFunctionData.add, add_div] using (a.sparse t).add (b.sparse t)
  ratio t := by
    have n {s : ℂ} (hs : s.re ≠ 1 / 2) : Real.log ‖A.Ξ s * B.Ξ s‖ = Real.log ‖A.Ξ s‖ + Real.log ‖B.Ξ s‖ := by
      rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 (mt (a.zeros s) hs)) (norm_ne_zero_iff.2 (mt (b.zeros s) hs))]
    convert (a.ratio t).add (b.ratio t) using 1
    · simp [LFunctionData.add, add_mul]
    · simp only [LFunctionData.add, Pi.mul_apply]
      rw [n (by norm_num), n (by norm_num)]; ring

theorem twist {A : LFunctionData} {D : ℕ} (τ : ℝ) (a : A.Ok D) : (A.twist τ).Ok D := by
  have q : ‖(A.Q : ℂ) ^ (τ * I)‖ = 1 := by simp [norm_cpow_eq_rpow_re_of_pos a.QPositive]
  have q0 : (A.Q : ℂ) ^ (τ * I) ≠ 0 := norm_ne_zero_iff.1 (q ▸ one_ne_zero)
  have Q0 : (A.Q : ℂ) ≠ 0 := by exact_mod_cast a.QPositive.ne'
  refine ⟨fun p => ⟨by simpa [LFunctionData.twist] using (a.roots p).1, fun z hz => ?_⟩, ⟨by simp [LFunctionData.twist, a.gamma.1], fun z hz => ?_⟩,
    by simpa [LFunctionData.twist] using a.poles, a.QPositive, order (K := 1) ((a.order.1.comp (differentiable_id.sub_const _)).const_mul _) zero_le_one (abs_nonneg τ) fun ε hε => ?_,
    fun s h => by simpa using a.zeros _ ((mul_eq_zero.1 h).resolve_left q0), ?_, fun s hs => ?_, fun t => ?_, fun t => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
    have n : ‖((p : ℕ) : ℂ) ^ (τ * I)‖ = 1 := by simp [norm_natCast_cpow_of_pos p.2.pos]
    exact ⟨mul_ne_zero (norm_ne_zero_iff.1 (n ▸ one_ne_zero)) ((a.roots p).2 w hw).1, by rw [norm_mul, n, one_mul]; exact ((a.roots p).2 w hw).2⟩
  · obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
    simpa using a.gamma.2 w hw
  · obtain ⟨C, hC⟩ := a.order.2 ε hε
    refine ⟨|C|, fun s => ?_⟩
    simp only [LFunctionData.twist, norm_mul, q, one_mul]
    refine (hC _).trans ?_
    gcongr
    · exact le_abs_self C
    · simpa using norm_sub_le s (τ * I)
  · obtain ⟨η, h, e⟩ := a.eqn
    refine ⟨η * ((A.Q : ℂ) ^ (τ * I)) ^ 2, by simp [h, q], fun s => ?_⟩
    simp only [LFunctionData.twist, map_mul]
    rw [e (s - τ * I), show 1 - conj (s - τ * I) = 1 - conj s - τ * I by simp; ring, ← inv_eq_conj q]
    field_simp
  · have e (p : Nat.Primes) (a : Multiset ℂ) : eulerFactorPolynomial (a.map (((p : ℕ) : ℂ) ^ (τ * I) * ·)) (((p : ℕ) : ℂ) ^ (-s)) = eulerFactorPolynomial a (((p : ℕ) : ℂ) ^ (-(s - τ * I))) := by
      rw [neg_sub, sub_eq_add_neg, cpow_add _ _ (by exact_mod_cast p.2.ne_zero)]
      simp only [eulerFactorPolynomial, Multiset.map_map, Function.comp, mul_assoc, mul_left_comm]
    convert a.euler (s - τ * I) (by simpa using hs) using 1
    · simp only [LFunctionData.twist, e]
    · simp only [LFunctionData.twist, LFunctionData.L, SelbergMembership.ig, Multiset.map_map, Function.comp, cpow_sub _ _ Q0]
      rw [div_mul_eq_mul_div, div_div_eq_mul_div, mul_assoc, mul_comm]
      congr 4
      · congr 1; ext; congr 2; ring
      · ext; push_cast; ring
  · rw [← (Equiv.addRight τ).summable_iff]
    convert a.sparse (t - τ) using 2 with γ
    simp only [LFunctionData.twist, Function.comp, Equiv.coe_addRight, add_sub_cancel_right]
    congr 3; ring
  · rw [← (Equiv.addRight τ).hasSum_iff]
    convert a.ratio (t - τ) using 2 with γ
    · simp only [LFunctionData.twist, Function.comp, Equiv.coe_addRight, add_sub_cancel_right]
      congr 2; ring
    all_goals
      simp only [LFunctionData.twist, norm_mul, q, one_mul]
      congr 3; push_cast; ring

end closed

theorem s_closed : St_closed := ⟨closed.zero, fun _ _ _ _ => closed.add, fun _ _ => closed.twist⟩

end GeneralLinearForms.B
