import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.EulerFactorisation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EulerProductConvergenceBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ArchimedeanConverse

theorem bd (t : ℝ) (ht : t ≤ 1 / 2) (a : Multiset ℂ) (h : ∀ w ∈ a, ‖w‖ ≤ t) :
    (a.map fun w => 1 - w).prod ≠ 0 ∧ ‖((a.map fun w => 1 - w).prod)⁻¹ - 1‖ ≤ (3 ^ a.card - 1) * t := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons w a ih =>
    obtain ⟨i1, i2⟩ := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    have hw := h w (Multiset.mem_cons_self w a)
    have t0 : 0 ≤ t := (norm_nonneg w).trans hw
    have l1 : 1 / 2 ≤ ‖1 - w‖ := by
      have := norm_sub_norm_le (1 : ℂ) w
      rw [norm_one] at this; linarith
    have n1 : (1 - w) ≠ 0 := fun e => by rw [e, norm_zero] at l1; linarith
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    refine ⟨mul_ne_zero n1 i1, ?_⟩
    set p := ((a.map fun w => 1 - w).prod)⁻¹
    have e : ((1 - w) * (a.map fun w => 1 - w).prod)⁻¹ - 1 = (p - 1) * (1 + w * (1 - w)⁻¹) + w * (1 - w)⁻¹ := by
      have hx : (1 - w)⁻¹ = 1 + w * (1 - w)⁻¹ := by field_simp; ring
      rw [mul_inv]; linear_combination p * hx
    have he : ‖w * (1 - w)⁻¹‖ ≤ 2 * t := by
      rw [norm_mul, norm_inv]
      have : ‖1 - w‖⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      calc ‖w‖ * ‖1 - w‖⁻¹ ≤ t * 2 := mul_le_mul hw this (by positivity) t0
        _ = 2 * t := mul_comm _ _
    have h3 : (1 : ℝ) ≤ 3 ^ a.card := one_le_pow₀ (by norm_num)
    rw [e]
    calc ‖(p - 1) * (1 + w * (1 - w)⁻¹) + w * (1 - w)⁻¹‖ ≤ ‖p - 1‖ * (1 + ‖w * (1 - w)⁻¹‖) + ‖w * (1 - w)⁻¹‖ := by
          refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by rw [norm_one])) (norm_nonneg _)
      _ ≤ (3 ^ a.card - 1) * t * 2 + 2 * t := by
          refine add_le_add (mul_le_mul i2 (by linarith) (by positivity) (mul_nonneg (by linarith) t0)) he
      _ ≤ (3 ^ (a.card + 1) - 1) * t := by
          rw [pow_succ]; nlinarith

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q2 → EulerProductConvergesRightHalfPlane := by
  intro q1 q2 k _ _ S c N C hc
  have hq : ∀ v : Pl k, 2 ≤ q v := (q1 k).1
  have nq : ∀ (v : Pl k) (s : ℂ), ‖qs v s‖ = q v ^ (-s.re) := fun v s => by
    unfold qs; rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hq v])]; simp
  have key : ∀ (u : {u // u ∉ S}) (s : ℂ), C + 2 < s.re → eulerFactorPolynomial (c u) (qs u.1 s) ≠ 0 ∧ ‖(eulerFactorPolynomial (c u) (qs u.1 s))⁻¹ - 1‖ ≤ 3 ^ N * q u.1 ^ (-2 : ℝ) := by
    intro u s hs
    have q0 : 0 < q u.1 := by linarith [hq u.1]
    have t2 : q u.1 ^ (-2 : ℝ) ≤ 1 / 2 := by
      have : q u.1 ^ (-2 : ℝ) ≤ 2 ^ (-2 : ℝ) := Real.rpow_le_rpow_of_nonpos (by norm_num) (hq u.1) (by norm_num)
      refine this.trans ?_
      rw [Real.rpow_neg (by norm_num)]; norm_num
    have := bd (q u.1 ^ (-2 : ℝ)) t2 ((c u).map fun z => z * qs u.1 s) (fun w hw => by
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hw
      rw [norm_mul, nq]
      calc ‖z‖ * q u.1 ^ (-s.re) ≤ q u.1 ^ C * q u.1 ^ (-s.re) := mul_le_mul_of_nonneg_right ((hc u.1 u.2).2 z hz) (by positivity)
        _ = q u.1 ^ (C - s.re) := by rw [← Real.rpow_add q0]; rfl
        _ ≤ q u.1 ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [hq u.1]) (by linarith))
    rw [Multiset.map_map, Multiset.card_map] at this
    refine ⟨this.1, this.2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
    have : (3 : ℝ) ^ (c u).card ≤ 3 ^ N := pow_le_pow_right₀ (by norm_num) (hc u.1 u.2).1
    linarith
  have su : Summable fun u : {u // u ∉ S} => 3 ^ N * q u.1 ^ (-2 : ℝ) :=
    ((q2 k 2 (by norm_num)).subtype _).mul_left _
  have e1 : ∀ (u : {u // u ∉ S}) (s : ℂ), (eulerFactorPolynomial (c u) (qs u.1 s))⁻¹ = 1 + ((eulerFactorPolynomial (c u) (qs u.1 s))⁻¹ - 1) := fun u s => by ring
  have ce : ∀ u : {u // u ∉ S}, Continuous fun s : ℂ => eulerFactorPolynomial (c u) (qs u.1 s) := fun u => by
    unfold eulerFactorPolynomial
    refine continuous_multiset_prod _ fun z _ => continuous_const.sub (continuous_const.mul ?_)
    unfold qs
    exact Continuous.const_cpow continuous_neg (Or.inl (by have := hq u.1; exact_mod_cast (by linarith : q u.1 ≠ 0)))
  refine ⟨C + 2, fun s hs => ?_, ?_⟩
  · have := multipliable_one_add_of_summable (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun u => (key u s hs).2) su)
    simpa using this
  · refine ContinuousOn.congr (f := fun s : ℂ => ∏' u : {u // u ∉ S}, (1 + ((eulerFactorPolynomial (c u) (qs u.1 s))⁻¹ - 1))) ?_ (fun s _ => tprod_congr fun u => e1 u s)
    have op : IsOpen {s : ℂ | C + 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hcts : ∀ u : {u // u ∉ S}, ContinuousOn (fun s : ℂ => (eulerFactorPolynomial (c u) (qs u.1 s))⁻¹ - 1) {s : ℂ | C + 2 < s.re} := fun u =>
      ((ce u).continuousOn.inv₀ fun s hs => (key u s hs).1).sub continuousOn_const
    have H := Summable.hasProdLocallyUniformlyOn_one_add op su (Eventually.of_forall fun u s hs => (key u s hs).2) hcts
    rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at H
    refine H.continuousOn (Eventually.frequently (Eventually.of_forall fun T => ?_))
    exact continuousOn_finsetProd _ fun u _ => continuousOn_const.add (hcts u)

end GeneralLinearForms.Proofs₂.EulerProductConvergenceBound
