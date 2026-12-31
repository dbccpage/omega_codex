import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CyclicBaseChange.EulerFactorQuotients

open NumberField Filter Topology Complex RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Cyclic
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top Automorphic
open GaussianFoundations.Ideles (pnorm)

namespace Line
variable {D : ℕ} {B B' : Sys ℚ} {L L' : ℂ → ℂ}

theorem q1 (v : Pl ℚ) : 1 < q v := one_lt_two.trans_le ((numberFieldPlaces_residueCard_holds ℚ).1 v)
theorem q0 (v : Pl ℚ) : 0 < q v := one_pos.trans (q1 v)
theorem nX (v : Pl ℚ) (w : ℂ) : ‖qs v (w / 2)‖ = q v ^ (-(w.re / 2)) := by rw [qs, norm_cpow_eq_rpow_re_of_pos (q0 v)]; simp
theorem nX2 (v : Pl ℚ) (w : ℂ) : ‖qs v (w / 2)‖ ^ 2 = q v ^ (-w.re) := by rw [nX, ← Real.rpow_natCast, ← Real.rpow_mul (q0 v).le]; congr 1; push_cast; ring
theorem sqX (g : Pl ℚ → ℂ) (v : Pl ℚ) (w : ℂ) : onPrimes g v / pnorm v ^ w = g v * qs v (w / 2) ^ 2 := by
  rw [onPrimes, ite_eq_left (prime v), qs, ← cpow_nat_mul, div_eq_mul_inv, ← cpow_neg]
  congr 2
  push_cast
  ring

theorem left (h : IsStandard D B L) : ∀ᶠ σ : ℝ in 𝓝 1, ∀ v, ∀ z ∈ B v, ‖z‖ * q v ^ (-(σ / 2)) < 1 := by
  have : ∀ᶠ σ : ℝ in 𝓝 1, ∀ v ∈ {v | ¬ ∀ z ∈ B v, ‖z‖ ≤ 1}, ∀ z ∈ {z | z ∈ B v}, ‖z‖ * q v ^ (-(σ / 2)) < 1 :=
    (eventually_all_finite h.unit).2 fun v _ => (eventually_all_finite (B v).finite_toSet).2 fun z hz => by
      have c : Continuous fun σ : ℝ => ‖z‖ * q v ^ (-(σ / 2)) := continuous_const.mul (continuous_const.rpow (by fun_prop) fun _ => .inl (q0 v).ne')
      refine (c.tendsto 1).eventually_lt_const ?_
      rw [Real.rpow_neg (q0 v).le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, div_lt_one (Real.sqrt_pos.2 (q0 v))]
      exact Real.lt_sqrt_of_sq_lt ((h.roots v).2 z hz).2
  filter_upwards [this, lt_mem_nhds one_pos] with σ H p v z hz
  by_cases c : ∀ z ∈ B v, ‖z‖ ≤ 1
  · exact (mul_le_of_le_one_left (Real.rpow_nonneg (q0 v).le _) (c z hz)).trans_lt (Real.rpow_lt_one_of_one_lt_of_neg (q1 v) (by linarith))
  · exact H v c z hz

theorem factor (v : Pl ℚ) {x : ℝ} (hx : 1 < x) (n : ℕ) : 1 + n * q v ^ (-x) ≤ ‖(1 - qs v x)⁻¹‖ ^ n := by
  have p := Real.rpow_pos_of_pos (q0 v) (-x)
  have l := Real.rpow_lt_one_of_one_lt_of_neg (q1 v) (show -x < 0 by linarith)
  refine (one_add_mul_le_pow (by linarith) n).trans (pow_le_pow_left₀ (by linarith) ?_ n)
  rw [qs, ← ofReal_neg, ← ofReal_cpow (q0 v).le, ← ofReal_one, ← ofReal_sub, norm_inv, Complex.norm_of_nonneg (by linarith), ← one_div, le_div_iff₀ (by linarith)]
  nlinarith

theorem core (h : IsStandard D B L) (h' : IsStandard D B' L') (e : tr B =ᶠ[cofinite] tr B') : ∃ (F : ℂ → ℂ) (g : Pl ℚ → ℂ) (C : ℝ) (N : ℕ), Bd g ∧ Euler g F ∧ 0 ≤ C ∧
    ∀ w : ℂ, 1 < w.re → AnalyticAt ℂ F w ∧ L (w / 2) = L' (w / 2) * F w ∧ ‖F w‖ ≤ C * (1 + (w.re - 1)⁻¹) ^ N := by
  obtain ⟨N, hN⟩ := ratio D
  choose g hg G using fun v => hN (B v) (B' v)
  obtain ⟨σ, ⟨⟨r, r'⟩, s0⟩, s1⟩ := (((((left h).and (left h')).and (lt_mem_nhds (by norm_num : (2 / 3 : ℝ) < 1))).filter_mono
    (nhdsWithin_le_nhds (s := Set.Iio 1))).and eventually_mem_nhdsWithin).exists
  replace s1 : σ < 1 := s1
  let E : Pl ℚ → ℂ → ℂ := fun v w => eulerFactorPolynomial (B' v) (qs v (w / 2)) / eulerFactorPolynomial (B v) (qs v (w / 2))
  have t : ∀ (v : Pl ℚ) (w : ℂ), σ < w.re → ‖qs v (w / 2)‖ ≤ q v ^ (-(σ / 2)) := fun v w hw => nX v w ▸ Real.rpow_le_rpow_of_exponent_le (q1 v).le (by linarith)
  have t3 : Summable fun v : Pl ℚ => (q v ^ (-(σ / 2))) ^ 3 := (number_field_places_second_quadratic_statement ℚ (3 * σ / 2) (by linarith)).congr fun v => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (q0 v).le]; congr 1; push_cast; ring
  have G1 : ∀ᶠ v in cofinite, ∀ w : ℂ, σ < w.re → ‖qs v (w / 2)‖ ≤ 1 ∧ ‖E v w - 1 - g v * qs v (w / 2) ^ 2‖ ≤ N * ‖qs v (w / 2)‖ ^ 3 := by
    filter_upwards [h.unit, h'.unit, e, t3.tendsto_cofinite_zero.eventually_lt_const (by norm_num : (0 : ℝ) < (1 / 2) ^ 3)] with v u u' ev s w hw
    have := (t v w hw).trans (lt_of_pow_lt_pow_left₀ 3 (by norm_num) s).le
    exact ⟨by linarith, G v (h.roots v).1 (h'.roots v).1 u u' ev _ this⟩
  have G2 : ∀ᶠ v in cofinite, ∀ w : ℂ, σ < w.re → ‖E v w - 1‖ ≤ (2 * N : ℕ) * q v ^ (-w.re) := G1.mono fun v H w hw => by
    obtain ⟨a, b⟩ := H w hw
    rw [← nX2, ← sub_add_cancel (E v w - 1) (g v * qs v (w / 2) ^ 2), two_mul, Nat.cast_add, add_mul]
    grw [norm_add_le, b, norm_mul, norm_pow, hg v, pow_le_pow_of_le_one (norm_nonneg _) a (show 2 ≤ 3 by norm_num)]
  have P : ∀ w : ℂ, 1 < w.re → HasProd (E · w) (∏' v, E v w) := fun w hw => by
    have := Complex.multipliable_one_add_of_summable (((number_field_places_second_quadratic_statement ℚ _ hw).mul_left _).of_norm_bounded_eventually (G2.mono fun v H => H w (s1.trans hw)))
    simp only [add_sub_cancel] at this
    exact this.hasProd
  have S : ∀ x > 1, Summable fun v => ‖onPrimes g v‖ / (pnorm v : ℝ) ^ (x : ℝ) := fun x hx => by
    refine .of_nonneg_of_le (fun v => by positivity) (fun v => ?_) ((number_field_places_second_quadratic_statement ℚ _ hx).mul_left (N : ℝ))
    rw [onPrimes, ite_eq_left (prime v), Real.rpow_neg (q0 v).le]
    exact mul_le_mul_of_nonneg_right (hg v) (by positivity)
  have dX : ∀ (v : Pl ℚ) a, Differentiable ℂ fun w => eulerFactorPolynomial a (qs v (w / 2)) := fun v a =>
    (eul_diff a).comp (Differentiable.const_cpow (by fun_prop) (.inl (ofReal_ne_zero.2 (q0 v).ne')))
  have U : Euler g fun w => ∏' v, E v w := by
    refine .of_factors (E := E) (by linarith) s1 S (t3.mul_left (N + N ^ 2 : ℝ)) (fun v w hw => ⟨(dX v _ w).div (dX v _ w) (eul_ne (r v) (t v w hw)),
      div_ne_zero (eul_ne (r' v) (t v w hw)) (eul_ne (r v) (t v w hw))⟩) (G1.mono fun v H w hw => ?_) P
    obtain ⟨a, b⟩ := H w hw
    rw [sqX, norm_mul, mul_pow, norm_pow, ← pow_mul, add_mul]
    have := Real.rpow_pos_of_pos (q0 v) (-(σ / 2))
    refine ⟨le_add_of_le_of_nonneg ?_ (by positivity), le_add_of_nonneg_of_le (by positivity) ?_⟩
    · grw [b, t v w hw]
    · grw [hg v, pow_le_pow_of_le_one (norm_nonneg _) a (show 3 ≤ 2 * 2 by norm_num), t v w hw]
  have op : ∀ x : ℝ, IsOpen {s : ℂ | x < s.re} := fun x => isOpen_lt continuous_const continuous_re
  have A : ∀ w : ℂ, 1 < w.re → AnalyticAt ℂ (fun w => ∏' v, E v w) w := fun w hw => by
    obtain ⟨H, aH, eH⟩ := U.2
    obtain ⟨x, h1, h2⟩ := exists_between hw
    exact ((aH w hw.le).1.mul (dirichlet_deriv (S x h1) (by linarith) h2).1.cexp').congr (mem_of_superset ((op 1).mem_nhds hw) fun s hs => (eH s hs).symm)
  have id : Set.EqOn (fun w => L (w / 2)) (fun w => L' (w / 2) * ∏' v, E v w) {s : ℂ | 1 < s.re} := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) (z₀ := 5) (fun s _ => (h.euler.1.comp (by fun_prop)).analyticAt s)
      (fun s hs => ((h'.euler.1.comp (f := (· / 2)) (by fun_prop)).analyticAt s).mul (A s hs)) (convex_halfSpace_re_gt 1).isPreconnected (by norm_num) ?_
    filter_upwards [(op 4).mem_nhds (show (4 : ℝ) < (5 : ℂ).re by norm_num)] with s (hs : 4 < s.re)
    have s2 : 2 < (s / 2).re := by simp; linarith
    refine (h.euler.2 _ s2).unique ?_
    convert (h'.euler.2 _ s2).mul ((Equiv.subtypeUnivEquiv Finset.notMem_empty).hasProd_iff.2 (P s (by linarith))) using 2 with v
    exact (inv_mul_cancel_left₀ (eul_ne (r' v) (t v s (by linarith))) _).symm
  choose c hc using fun v : Pl ℚ => (isCompact_closedBall (0 : ℂ) (q v ^ (-(σ / 2)))).exists_bound_of_continuousOn
    ((eul_diff (B' v)).continuous.continuousOn.div (eul_diff (B v)).continuous.continuousOn fun X hX => eul_ne (r v) (mem_closedBall_zero_iff.1 hX))
  have c1 : ∀ v (w : ℂ), σ < w.re → ‖E v w‖ ≤ c v := fun v w hw => hc v _ (mem_closedBall_zero_iff.2 (t v w hw))
  obtain ⟨T, hT⟩ := (eventually_cofinite.1 G2).exists_finset
  let d : Pl ℚ → ℝ := fun v => if v ∈ T then c v else 1
  have d0 : 0 ≤ ∏ v ∈ T, d v := Finset.prod_nonneg fun v hv => by simpa [d, hv] using (norm_nonneg _).trans (c1 v 1 s1)
  refine ⟨_, g, ∏ v ∈ T, d v, 2 * N, ⟨N, hg⟩, U, d0, fun w hw => ⟨A w hw, id hw, ?_⟩⟩
  obtain ⟨Z, hZ, z⟩ := zeta hw
  have Z0 : 0 ≤ Z := ge_of_tendsto' z fun _ => Finset.prod_nonneg fun _ _ => norm_nonneg _
  refine (le_of_tendsto_of_tendsto' (P w hw).norm ((hasProd_prod_of_ne_finset_one (f := d) (s := T) fun v hv => ite_eq_right hv).mul (z.pow (2 * N))) fun s =>
    Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => ?_).trans (by gcongr)
  have f := factor v hw (2 * N)
  have p := Real.rpow_pos_of_pos (q0 v) (-w.re)
  have k := c1 v w (s1.trans hw)
  simp only [d]
  split_ifs with hv
  · exact k.trans (le_mul_of_one_le_right ((norm_nonneg _).trans k) ((le_add_of_nonneg_right (by positivity)).trans f))
  · linarith [not_not.1 (mt (hT v).2 hv) w (s1.trans hw), norm_sub_norm_le (E v w) 1, norm_one (α := ℂ)]

theorem top (h : IsStandard D B L) (h' : IsStandard D B' L') (e : tr B =ᶠ[cofinite] tr B') {ρ : ℂ} (o : analyticOrderAt L' ρ = ⊤) : analyticOrderAt L ρ = ⊤ := by
  obtain ⟨F, _, _, _, -, -, -, H⟩ := core h h' e
  have z : L' = 0 := AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (fun s _ => h'.euler.1.analyticAt s) analyticOnNhd_const (analyticOrderAt_eq_top.1 o)
  have : L = 0 := AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := 1) (fun s _ => h.euler.1.analyticAt s) analyticOnNhd_const <|
    (eventually_re (σ := 1 / 2) (by norm_num)).mono fun s hs => by simpa [z] using (H (2 * s) (by simp; linarith)).2.1
  exact analyticOrderAt_eq_top.2 (by simp [this])
end Line

theorem s_line : St_line := fun D B B' L L' h h' e => by
  obtain ⟨F, g, C, N, b, U, C0, H⟩ := Line.core h h' e
  have r : ∀ s : ℂ, 1 / 2 < s.re → 1 < (2 * s).re := fun s hs => by simp; linarith
  refine ⟨⟨fun s => F (2 * s), C, N, fun s hs => ((H _ (r s hs)).1.differentiableAt.comp s (by fun_prop)).differentiableWithinAt, fun s hs => ?_⟩, ?_⟩
  · obtain ⟨-, a, c⟩ := H _ (r s hs)
    have := inv_pos.2 (sub_pos.2 (r s hs))
    have : ((2 * s).re - 1)⁻¹ ≤ (s.re - 1 / 2)⁻¹ := inv_anti₀ (by linarith) (by simp; linarith)
    exact ⟨by simpa [mul_comm] using a, c.trans (by gcongr)⟩
  have o : ∀ (Λ : ℂ → ℂ) (y : ℝ), analyticOrderAt (Λ ∘ fun w => w / 2) (1 + (2 * y : ℝ) * I) = analyticOrderAt Λ (1 / 2 + y * I) := fun Λ y => by
    refine (analyticOrderAt_comp_of_deriv_ne_zero (f := Λ) (g := (· / 2)) (by fun_prop) (by simp)).trans ?_
    congr 1
    push_cast
    ring
  by_cases z : ∃ ρ, analyticOrderAt L' ρ = ⊤
  · obtain ⟨ρ, z⟩ := z
    have z : L' = 0 := AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (fun s _ => h'.euler.1.analyticAt s) analyticOnNhd_const (analyticOrderAt_eq_top.1 z)
    have t : ∀ ρ, analyticOrderAt L' ρ = ⊤ := fun ρ => analyticOrderAt_eq_top.2 (by simp [z])
    exact .of_forall fun y => (Line.top h h' e (t _)).trans (t _).symm
  refine (Line.eventually_eq_of_integral_residues b fun y => U.residue (t := 2 * y) ((h'.euler.1.comp (f := (· / 2)) (by fun_prop)).analyticAt _) ((o L' y).trans_ne fun c => z ⟨_, c⟩)
    ((h.euler.1.comp (f := (· / 2)) (by fun_prop)).analyticAt _) fun s hs => (H s hs).2.1).mono fun y hy => ?_
  have k := congrArg (Nat.cast : ℕ → ℕ∞) hy
  rw [Nat.cast_analyticOrderNatAt ((o L' y).trans_ne fun c => z ⟨_, c⟩), Nat.cast_analyticOrderNatAt ((o L y).trans_ne fun c => z ⟨_, Line.top h' h e.symm c⟩)] at k
  exact (o L y).symm.trans (k.symm.trans (o L' y))

end GeneralLinearForms.Cyclic
