import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreTheta.ParameterDerivative

open Complex
open scoped Real
noncomputable section
namespace MumfordTateTateForms.LG

open Matrix
variable {τ : ℂ} {l : ℕ}
theorem th_sum (f : Fin (1 + 1) → ℂ) : ∑ i, f i = f (0 : Fin 2) + f (1 : Fin 2) := Fin.sum_univ_two f
theorem SigFam.per_eq (F : SigFam) (y j) : (F.raw l).per y 0 j = (2 * π * I)⁻¹ * F.P y j ∧ (F.raw l).per y 1 j = (2 * π * I)⁻¹ * F.η y j :=
  ⟨rfl, rfl⟩
theorem th_conn {y} (h : y ∈ (thFam.raw l).T) (i j) : partialDerivAt 0 (fun ξ => (thFam.raw l).per ((thFam.raw l).sec y ξ) i j) 0 =
    (2 * thT (y 0) * (thT (y 0) - 1))⁻¹ * (!![-thT (y 0), -1; thT (y 0), thT (y 0)] * (thFam.raw l).per y : Mx 1 ℂ) i j := by
  obtain ⟨a, b⟩ := hasDerivAt_theta_periods h j
  have e := thFam.per_eq (l := l) y j
  fin_cases i
  · refine partial_deriv_local_inverse_parameter (g := fun τ => (2 * π * I)⁻¹ * thP τ j) h ?_
    convert a.const_mul (2 * π * I)⁻¹ using 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, e]
    simp [thFam]; ring
  · refine partial_deriv_local_inverse_parameter (g := fun τ => (2 * π * I)⁻¹ * thE τ j) h ?_
    convert b.const_mul (2 * π * I)⁻¹ using 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, e]
    simp [thFam]; ring
theorem th_psi (i : Fin 4) (x : Fin 2 → ℂ) {y} (h : y ∈ (thFam.raw l).T) (z) : (thFam.raw l).Ψ i x y z =
    exp (-(π * I * x 1 * (x 0 + 2 * thB i))) * thC (y 0) i * exp (thK (y 0) * (z 0 / thW (y 0)) ^ 2) *
      ThetaCharDeriv 0 (thA i + x 1) (z 0 / thW (y 0) + (x 0 + thB i)) (y 0) := by
  have ω := thetaPeriod_ne_zero h
  have e : ∀ a b c d e p q : ℂ, a + b = c + d + e → exp a * (p * exp b * q) = exp c * p * exp d * (exp e * q) := fun a b c d e p q h => by
    have := congrArg exp h
    simp only [exp_add] at this
    linear_combination p * q * this
  simp only [Raw.Ψ, SigFam.raw, thFam, thS, tH, theta_characteristic_add, dotProduct, Matrix.mulVec, th_sum, Fin.sum_univ_one, of_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, thP, thE, Matrix.cons_val]
  rw [show (thW (y 0) * x 0 + thW (y 0) * y 0 * x 1 + z 0) / thW (y 0) + thB i = z 0 / thW (y 0) + (x 0 + thB i) + x 1 * y 0 by
    field_simp; ring]
  apply e
  field_simp; ring
theorem theta_family_heat_equation (i : Fin 4) (x : Fin 2 → ℂ) {y} (h : y ∈ (thFam.raw l).T) :
    partialDerivAt 0 (fun ξ => (thFam.raw l).Ψ i x ((thFam.raw l).sec y ξ) 0) 0 = (2 * thT (y 0) * (thT (y 0) - 1))⁻¹ *
      ((thV (thT (y 0)) i * (thFam.raw l).Ψ i x y 0 + pd 0 (pd 0 ((thFam.raw l).Ψ i x y)) 0) / 2) := by
  have ω := thetaPeriod_ne_zero h
  refine partial_deriv_local_inverse_parameter (g := fun τ => (thFam.raw l).Ψ i x (fun _ => τ) 0) h ?_
  have ch : IsThetaFunctionSequence fun k u => ThetaCharDeriv k (thA i + x 1) (u + (x 0 + thB i)) (y 0) := fun _ u => (hasDerivAt_thetaDeriv_succ h).comp_add_const u _
  obtain ⟨s, hs, -, hs'⟩ := ch.gauss (exp (-(π * I * x 1 * (x 0 + 2 * thB i))) * thC (y 0) i) (thK (y 0)) (thW (y 0))
  have e1 : pd 0 ((thFam.raw l).Ψ i x y) = fun z => s (z 0) := by
    rw [funext (th_psi i x h)]; exact funext fun z => fderiv_single_of_hasDerivAt (hs _)
  have d := (((hasDerivAt_theta_parameter h).2.2.2 i).const_mul (exp (-(π * I * x 1 * (x 0 + 2 * thB i))))).fun_mul
    (thetaDeriv_heat_equation (k := 0) (a := thA i + x 1) (u := x 0 + thB i) h)
  rw [e1, pd, fderiv_single_of_hasDerivAt (hs' _), th_psi i x h]
  refine (d.congr_of_eventuallyEq ((th_ev h).mono fun t ht => ?_)).congr_deriv ?_
  · simpa using th_psi (l := l) i x (y := fun _ => t) ht 0
  · simp only [Pi.zero_apply, zero_div, zero_add, div_eq_mul_inv _ (4 * π * I)]
    simp; field_simp; ring
theorem th_reg (hl : l ≠ 0) : ∃ t w v : (thFam.raw l).Reg, ∀ y, t.1 y = thT (y 0) ∧ w.1 y = (2 * thT (y 0) * (thT (y 0) - 1))⁻¹ ∧ v.1 y = 2⁻¹ := by
  let c : IntegersAwayFrom₂ BaseSubfield₂ (thFam.raw l).b := ⟨_, Subring.subset_closure (Set.mem_insert _ _)⟩
  let v : (thFam.raw l).Reg := l * algebraMap _ _ c
  have hv : ∀ y, v.1 y = 2⁻¹ := fun y => by
    show (l : ℂ) * ((2 * l : ℕ) : ℂ)⁻¹ = _
    have : (l : ℂ) ≠ 0 := by exact_mod_cast hl
    push_cast; field_simp
  refine ⟨⟨_, Algebra.subset_adjoin (.inr (.inr ⟨0, rfl⟩))⟩, -(v * ⟨_, Algebra.subset_adjoin (.inr (.inl rfl))⟩), v, fun y => ⟨rfl, ?_, hv y⟩⟩
  show -(v.1 y * (MvPolynomial.aeval (R := IntegersAwayFrom₂ BaseSubfield₂ (2 * l)) (fun _ : Fin 1 => thT (y 0)) (MvPolynomial.X 0 * (1 - MvPolynomial.X 0)))⁻¹) = _
  rw [hv, map_mul, map_sub, map_one, MvPolynomial.aeval_X, ← mul_inv, ← inv_neg]
  congr 1
  ring
theorem analyticAt_theta_sigma {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (i) {a b : E → ℂ} {q : E} (ha : AnalyticAt ℂ a q) (hb : AnalyticAt ℂ b q)
    (h : 0 < (a q).im) : AnalyticAt ℂ (fun w => thS (a w) i (b w)) q := by
  have u : AnalyticAt ℂ (fun w => b w / thW (a w)) q := hb.div ((function_is_analytic (fun _ h => (hasDerivAt_theta_parameter h).2.1) h).comp ha) (thetaPeriod_ne_zero h)
  have c : AnalyticAt ℂ (fun w => thC (a w) i) q := (function_is_analytic (fun _ h => (hasDerivAt_theta_parameter h).2.2.2 i) h).comp ha
  have k : AnalyticAt ℂ (fun w => thK (a w)) q := (function_is_analytic (fun _ h => (hasDerivAt_theta_parameter h).2.2.1) h).comp ha
  have v : AnalyticAt ℂ (fun w => (b w / thW (a w) + thB i, a w)) q := (u.add analyticAt_const).prod ha
  have j := (analyticAt_thetaDeriv (k := 0) (a := thA i) (u := b q / thW (a q) + thB i) h).comp_of_eq v rfl
  simp only [Function.comp_def] at j
  simp only [thS, tH]
  exact (c.fun_mul (k.fun_mul (u.fun_pow 2)).cexp').fun_mul j
theorem thetaFamily_raw_moving (hl : l ≠ 0) : (thFam.raw l).Mov := by
  obtain ⟨t, w, v, r⟩ := th_reg hl
  have p : ∀ y : Fin 1 → ℂ, AnalyticAt ℂ (fun y : Fin 1 → ℂ => y 0) y := fun y => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).analyticAt y
  refine ⟨⟨isOpen_lt continuous_const (by fun_prop), ?_⟩, ⟨fun y h => ?_, fun y h => ?_⟩, ⟨analyticOnNhd_const, fun i j y h => ?_, fun i q h => ?_⟩,
    fun ν => ⟨!![-(w * t), -w; w * t, w * t], fun y h i j => ?_⟩, fun ν i => ⟨fun _ => w * v, w * v * ![1 - t, 0, 1, t] i, fun y h x => ?_⟩⟩
  · refine Convex.isConnected ((convex_halfSpace_im_gt 0).linear_preimage (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0)) ⟨fun _ => I, ?_⟩
    simp [SigFam.raw, thFam]
  · exact analyticAt_pi_iff.2 fun _ => (function_is_analytic (fun _ h => (hasDerivAt_theta_parameter h).1) h).comp_of_eq (p y) rfl
  · obtain ⟨a, b, -, c⟩ := (th_loc (y 0)).choose_spec h
    refine ⟨analyticAt_pi_iff.2 fun _ => a.comp_of_eq (p 0) rfl, funext fun k => ?_, ((p 0).continuousAt.eventually c).mono fun ξ e => funext fun k => ?_⟩
    · rw [Subsingleton.elim k 0]; exact b
    · rw [Subsingleton.elim k 0]; exact e
  · fin_cases i
    · exact analyticAt_const.mul ((function_is_analytic (fun _ h => (hasDerivAt_theta_periods h j).1) h).comp_of_eq (p y) rfl)
    · exact analyticAt_const.mul ((function_is_analytic (fun _ h => (hasDerivAt_theta_periods h j).2) h).comp_of_eq (p y) rfl)
  · exact analyticAt_theta_sigma i (a := fun w : (Fin 1 → ℂ) × (Fin 1 → ℂ) => w.1 0) (b := fun w => w.2 0) ((p q.1).comp_of_eq analyticAt_fst rfl)
      ((p q.2).comp_of_eq analyticAt_snd rfl) h.1
  · rw [Subsingleton.elim ν 0, th_conn h, ← (r y).2.1, ← (r y).1]
    fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
  · rw [Subsingleton.elim ν 0, theta_family_heat_equation i x h, ← (r y).2.1, ← (r y).1, div_eq_mul_inv, ← (r y).2.2, Fintype.sum_subsingleton _ (0, 0)]
    have : (![1 - t, 0, 1, t] i).1 y = thV (t.1 y) i := by fin_cases i <;> rfl
    show _ = w.1 y * v.1 y * (![1 - t, 0, 1, t] i).1 y * _ + w.1 y * v.1 y * pd 0 (pd 0 _) 0
    rw [this]; ring

end MumfordTateTateForms.LG
