import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.Steps

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.EpsilonFactors₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Link GeneralLinearForms.Main.Top
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction
namespace Loc
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {β : Multiset ℂ} {P Q : ℂ[X]}

theorem q1 (v : Pl K) : 1 < q v := one_lt_two.trans_le ((numberFieldPlaces_residueCard_holds K).1 v)
theorem q0 (v : Pl K) : (q v : ℂ) ≠ 0 := ofReal_ne_zero.2 (one_pos.trans (q1 v)).ne'
theorem residueCpow_eq_exp (s : ℂ) : qs v s = exp (Real.log (q v) * -s) := by rw [qs, cpow_def_of_ne_zero (q0 v), ofReal_log (one_pos.trans (q1 v)).le]
theorem residueCpow_ne_zero (s : ℂ) : qs v s ≠ 0 := residueCpow_eq_exp (v := v) s ▸ exp_ne_zero _
theorem residueCpow_conj (s : ℂ) : qs v (conj s) = conj (qs v s) := by rw [residueCpow_eq_exp, residueCpow_eq_exp, ← exp_conj, map_mul, conj_ofReal, map_neg]
theorem cpow_neg_eq_residueCpow_zpow (N : ℤ) (s : ℂ) : ((q v ^ N : ℝ) : ℂ) ^ (-s) = qs v s ^ N := by
  have := zpow_pos (one_pos.trans (q1 v)) N
  rw [residueCpow_eq_exp, ← exp_int_mul, cpow_def_of_ne_zero (ofReal_ne_zero.2 this.ne'), ← ofReal_log this.le, Real.log_zpow]
  congr 1; push_cast; ring
theorem conj_euler_residueCpow_reflect (s : ℂ) : conj (eulerFactorPolynomial β (qs v (1 - conj s))) = eul' v β (qs v s) := by
  have : qs v (1 - s) = 1 / (q v * qs v s) := by
    rw [eq_div_iff (mul_ne_zero (q0 v) (residueCpow_ne_zero s)), qs, qs, mul_left_comm, ← cpow_add _ _ (q0 v), show -(1 - s) + -s = -1 by ring, cpow_neg_one, mul_inv_cancel₀ (q0 v)]
  rw [eul', ← this, ← residueCpow_conj, map_sub, map_one]
theorem eul_conj (X : ℂ) : eulerFactorPolynomial (β.map conj) (conj X) = conj (eulerFactorPolynomial β X) := by simp [eulerFactorPolynomial, map_multiset_prod]
theorem eul'_eq (X : ℂ) : eul' v β X = eulerFactorPolynomial (β.map conj) ((q v : ℂ)⁻¹ * X⁻¹) := by rw [eul', ← eul_conj, conj_conj, one_div, mul_inv]
theorem eul'_conj (X : ℂ) : eul' v (β.map conj) (conj X) = conj (eul' v β X) := by rw [eul'_eq, eul'_eq, ← eul_conj]; simp
theorem eul_diff (β : Multiset ℂ) : Differentiable ℂ (eulerFactorPolynomial β) := by
  induction β using Multiset.induction_on with
  | empty => simp [show eulerFactorPolynomial 0 = fun _ => 1 from funext fun _ => by simp [eulerFactorPolynomial]]
  | cons z β ih => rw [show eulerFactorPolynomial (z ::ₘ β) = fun X => (1 - z * X) * eulerFactorPolynomial β X from funext fun _ => by simp [eulerFactorPolynomial]]; fun_prop
theorem eul_lim (β : Multiset ℂ) (t : ℂ) : Tendsto (fun X => eulerFactorPolynomial β (t * X⁻¹)) (Bornology.cobounded ℂ) (𝓝 1) := by
  simpa [eulerFactorPolynomial, Function.comp_def] using ((eul_diff β).continuous.tendsto _).comp ((tendsto_inv₀_cobounded (α := ℂ)).const_mul t)

def Rel (v : Pl K) (P Q : ℂ[X]) (β : Multiset ℂ) (j : ℤ) (C : ℂ) : Prop := ∀ X ≠ 0, P.eval X * eulerFactorPolynomial β X = C * X ^ j * Q.eval X * eul' v β X

theorem eq_of_eq_on_residueCpow {A B : ℂ → ℂ} {σ : ℝ} (hA : ∀ X ≠ 0, DifferentiableAt ℂ A X) (hB : ∀ X ≠ 0, DifferentiableAt ℂ B X) (h : ∀ s : ℂ, σ < s.re → A (qs v s) = B (qs v s)) : ∀ X ≠ 0, A X = B X := fun X hX => by
  have d : Differentiable ℂ (qs v) := by rw [_root_.funext residueCpow_eq_exp]; fun_prop
  have e := AnalyticOnNhd.eq_of_eventuallyEq (f := A ∘ qs v) (g := B ∘ qs v) (z₀ := σ + 1)
    (analyticOnNhd_univ_iff_differentiable.2 fun s => (hA _ (residueCpow_ne_zero s)).comp s (d s)) (analyticOnNhd_univ_iff_differentiable.2 fun s => (hB _ (residueCpow_ne_zero s)).comp s (d s))
    (((isOpen_lt continuous_const continuous_re).eventually_mem (by simp)).mono h)
  have l : (Real.log (q v) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.log_pos (q1 v)).ne'
  have := congrFun e (-(log X / Real.log (q v)))
  rwa [Function.comp, Function.comp, residueCpow_eq_exp, neg_neg, mul_div_cancel₀ _ l, exp_log hX] at this

theorem far (v : Pl K) (hQ : Q ≠ 0) : ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → Q.eval (qs v s) ≠ 0 := by
  have : Tendsto (qs v) (comap re atTop) (𝓝[≠] 0) := by
    rw [_root_.funext residueCpow_eq_exp]
    refine tendsto_exp_comap_re_atBot_nhdsNE.comp (tendsto_comap_iff.2 ?_)
    simpa [Function.comp_def, -ofReal_log] using (tendsto_neg_atTop_atBot.comp (tendsto_comap (f := re))).const_mul_atBot (Real.log_pos (q1 v))
  obtain ⟨σ, h⟩ := eventually_atTop.1 (eventually_comap.1 ((this.mono_right (nhdsNE_le_cofinite 0)).eventually (eventually_eval_ne_zero_cofinite hQ)))
  exact ⟨σ, fun s hs => h _ hs.le s rfl⟩

theorem lead {c c' : ℂ} {j j' : ℤ} {F F' : ℂ → ℂ} (hc : c ≠ 0) (hc' : c' ≠ 0) (hF : Tendsto F (Bornology.cobounded ℂ) (𝓝 1)) (hF' : Tendsto F' (Bornology.cobounded ℂ) (𝓝 1))
    (hQ : Q ≠ 0) (h : ∀ X ≠ 0, Q.eval X * (c * X ^ j * F X) = Q.eval X * (c' * X ^ j' * F' X)) : j = j' ∧ c = c' := by
  have t : Tendsto (fun X : ℂ => X ^ (j - j')) (Bornology.cobounded ℂ) (𝓝 (c' * 1 / (c * 1))) := by
    refine ((hF'.const_mul c').div (hF.const_mul c) (by simpa)).congr' ?_
    filter_upwards [hF.eventually_ne one_ne_zero, Bornology.eventually_ne_cobounded 0, Bornology.le_cofinite ℂ (eventually_eval_ne_zero_cofinite hQ)] with X h1 h2 h3
    have := zpow_ne_zero j' h2
    rw [Pi.div_apply, zpow_sub₀ h2, div_eq_div_iff (mul_ne_zero hc h1) this]
    linear_combination -mul_left_cancel₀ h3 (h X h2)
  have t2 := t.comp (tendsto_mul_left_cobounded (two_ne_zero' ℂ))
  simp only [Function.comp_def, mul_zpow] at t2
  have e := left_eq_mul₀ (by simp [hc, hc']) |>.1 ((tendsto_nhds_unique t2 (t.const_mul _)).trans (mul_comm _ _))
  have e' : j - j' = 0 := zpow_right_injective₀ (a := (2 : ℝ)) two_pos (by norm_num) (by simpa using congrArg norm e)
  simp only [e', zpow_zero, tendsto_const_nhds_iff, mul_one] at t
  exact ⟨by omega, by rw [eq_div_iff hc] at t; simpa using t⟩

theorem Rel.uniq {c c' : ℂ} {j j' : ℤ} (h : Rel v P Q β j c) (h' : Rel v P Q β j' c') (hc : c ≠ 0) (hc' : c' ≠ 0) (hQ : Q ≠ 0) : j = j' ∧ c = c' :=
  lead hc hc' (eul_lim (β.map conj) (q v : ℂ)⁻¹) (eul_lim _ _) hQ fun X hX => by rw [← eul'_eq]; linear_combination h' X hX - h X hX

theorem Rel.poles {c : ℂ} {j : ℤ} {o : ℂ → ℤ} (h : Rel v P Q β j c) (hP : P ≠ 0) (hβ : ∀ z ∈ β, z ≠ 0 ∧ ‖z‖ ^ 2 < q v)
    (ho : ∀ z ≠ 0, o z = (Q.rootMultiplicity z⁻¹ : ℤ) - P.rootMultiplicity z⁻¹) : Poles v o β := fun z => by
  split_ifs with hz
  swap
  · rw [Multiset.count_eq_zero.2 fun m => hz (hβ z m)]; rfl
  obtain ⟨γ, rfl⟩ : ∃ γ : Multiset ℂ, β = γ.map (·⁻¹) := ⟨β.map (·⁻¹), by simp⟩
  have g0 : ∀ w ∈ γ, w ≠ 0 := fun w m => by simpa using (hβ _ (Multiset.mem_map_of_mem _ m)).1
  have e : P * (γ.map fun r => X - C r).prod * (C (γ.map fun w => -w⁻¹).prod * X ^ (γ.card + (-j).toNat)) =
      Q * (((γ.map fun w : ℂ => conj (1 / (q v * w))).map fun r => X - C r).prod * (C c * X ^ j.toNat)) := by
    refine eq_of_infinite_eval_eq _ _ ((Set.finite_singleton 0).infinite_compl.mono fun x hx => ?_)
    have ea : x ^ j * x ^ (-j).toNat = x ^ j.toNat := by rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hx]; congr 1; omega
    have := h x hx
    rw [Proofs₂.SelbergMembership_loc.eulerFactor_map_inv_eq_prod_mul_eval γ g0, eul'] at this
    simp only [Set.mem_setOf_eq, eval_mul, eval_C, eval_pow, eval_X, ← Proofs₂.SelbergMembership_loc.conj_eulerFactor_map_inv_mul_pow γ _ x hx, ← ea, pow_add]
    linear_combination x ^ γ.card * x ^ (-j).toNat * this
  have n1 : ¬ (C (γ.map fun w => -w⁻¹).prod * X ^ (γ.card + (-j).toNat) : ℂ[X]).IsRoot z⁻¹ := by simpa [hz.1] using fun m => g0 0 m rfl
  have n0 := mul_ne_zero (mul_ne_zero hP (monic_multisetProd_X_sub_C γ).ne_zero) (mt (fun e0 => (congrArg (eval z⁻¹) e0).trans eval_zero) n1)
  have n2 := right_ne_zero_of_mul (e ▸ n0)
  have r := congrArg (rootMultiplicity z⁻¹) e
  rw [rootMultiplicity_mul n0, rootMultiplicity_mul (left_ne_zero_of_mul n0), rootMultiplicity_mul (p := Q) (e ▸ n0), rootMultiplicity_mul n2, rootMultiplicity_eq_zero n1,
    rootMultiplicity_eq_zero (p := C c * _) (by simpa [hz.1] using fun c0 => n2 (by simp [c0])), ← count_roots (Multiset.prod _), ← count_roots (Multiset.prod _),
    roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C, Multiset.count_eq_zero_of_notMem (s := γ.map _) fun m => ?_] at r
  · rw [ho z hz.1, ← inv_inv z, Multiset.count_map_eq_count' _ γ inv_injective, inv_inv]
    omega
  · obtain ⟨w, m, e⟩ := Multiset.mem_map.1 m
    have h1 := (hβ _ (Multiset.mem_map_of_mem _ m)).2
    have h2 : ‖z‖ * ‖w⁻¹‖ = q v := by
      have := congrArg (‖·⁻¹‖) e
      simp only [one_div, map_inv₀, inv_inv, norm_conj, norm_mul, norm_real, Real.norm_of_nonneg (one_pos.trans (q1 v)).le] at this
      rw [← this, norm_inv, mul_inv_cancel_right₀ (norm_ne_zero_iff.2 (g0 w m))]
    nlinarith [hz.2, sq_nonneg (‖z‖ - ‖w⁻¹‖)]

end Loc
end GeneralLinearForms.EpsilonFactors₂
