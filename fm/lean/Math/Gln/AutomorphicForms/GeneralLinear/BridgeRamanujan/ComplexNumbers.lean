import Gln.AutomorphicForms.GeneralLinear.BridgeRamanujan.ComplexBoxes

open Filter Topology

noncomputable section
namespace GeneralLinearForms.RamanujanBridge.ComplexFieldCharacterization

theorem top : IsTop ℂ where
  add_assoc := add_assoc
  zero_add := zero_add
  neg_add := neg_add_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  distrib := mul_add
  unit m := ⟨_, mul_inv_cancel₀ (by rw [nat_eq]; exact Nat.cast_ne_zero.2 m.succ_ne_zero)⟩
  add := continuous_add
  mul := continuous_mul
  t2 := inferInstance
  lc := inferInstance

theorem dense : Dense {x : ℂ | Box ![1, Complex.I] 0 x} := by
  refine Metric.dense_iff.2 fun z ε hε => ?_
  obtain ⟨p, hp⟩ := exists_rat_near z.re (half_pos hε)
  obtain ⟨q, hq⟩ := exists_rat_near z.im (half_pos hε)
  refine ⟨⟨p, q⟩, ?_, (box_complex_iff _ _).2 ⟨p, q, by simp, rfl, rfl⟩⟩
  rw [Metric.mem_ball', dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  simp only [Complex.sub_re, Complex.sub_im]
  linarith

theorem nhd (S : Set ℂ) : (∃ U ∈ 𝓝 (0 : ℂ), ∀ x ∈ U, Box ![1, Complex.I] 0 x → x ∈ S) ↔ ∃ N, ∀ x, Box ![1, Complex.I] N x → x ∈ S := by
  constructor
  · rintro ⟨U, hU, h⟩
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    refine ⟨N, fun x hx => ?_⟩
    obtain ⟨p, q, ⟨h0, h1⟩, e⟩ := (box_complex_iff _ _).1 hx
    refine h x (hb ?_) ((box_complex_iff _ _).2 ⟨p, q, by simp, e⟩)
    rw [mem_ball_zero_iff]
    rw [div_lt_iff₀ hε] at hN
    have := Complex.norm_le_abs_re_add_abs_im x
    by_contra k
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith [mul_le_mul_of_nonneg_left ((not_lt.1 k).trans this) hN0]
  · rintro ⟨N, h⟩
    have hN : (0 : ℝ) < N + 1 := by positivity
    refine ⟨_, Metric.ball_mem_nhds 0 (inv_pos.2 hN), fun x hx hb => ?_⟩
    obtain ⟨p, q, -, e⟩ := (box_complex_iff _ _).1 hb
    rw [mem_ball_zero_iff, inv_eq_one_div, lt_div_iff₀ hN] at hx
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    refine h x ((box_complex_iff _ _).2 ⟨p, q, ⟨?_, ?_⟩, e⟩)
    · nlinarith [mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm x) hN0, norm_nonneg x]
    · nlinarith [mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm x) hN0, norm_nonneg x]

theorem mem_closure_nonneg_rationals_iff (s : ℂ) : s ∈ closure {x : ℂ | ∃ M m, nat (M + 1) * x = nat m} ↔ s.im = 0 ∧ 0 ≤ s.re := by
  constructor
  · refine fun h => closure_minimal (t := {s : ℂ | s.im = 0} ∩ {s | 0 ≤ s.re}) ?_ ?_ h
    · rintro x ⟨M, m, h⟩
      rw [nat_eq, nat_eq] at h
      have hM : (0 : ℝ) < M + 1 := by positivity
      have h0 : ((M : ℝ) + 1) * x.re = m := by simpa using congrArg Complex.re h
      have h1 : ((M : ℝ) + 1) * x.im = 0 := by simpa using congrArg Complex.im h
      exact ⟨(mul_eq_zero.1 h1).resolve_left hM.ne', nonneg_of_mul_nonneg_right (h0 ▸ Nat.cast_nonneg m) hM⟩
    · exact (isClosed_eq Complex.continuous_im continuous_const).inter (isClosed_le continuous_const Complex.continuous_re)
  · rintro ⟨h0, h1⟩
    obtain ⟨a, rfl⟩ : ∃ a : ℝ, s = a := ⟨s.re, Complex.ext rfl h0⟩
    have t := ((Complex.continuous_ofReal.tendsto a).comp (tendsto_nat_floor_mul_div_atTop (show 0 ≤ a from h1))).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    refine mem_closure_of_tendsto t (Eventually.of_forall fun M => ⟨M, ⌊a * (M + 1 : ℕ)⌋₊, ?_⟩)
    rw [nat_eq, nat_eq]
    simp only [Function.comp, Complex.ofReal_div, Complex.ofReal_natCast]
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.2 M.succ_ne_zero)

theorem root (q : ℕ) (s : ℂ) : (s * s = nat q ∧ s ∈ closure {x | ∃ M m, nat (M + 1) * x = nat m}) ↔ s = (√(q : ℝ) : ℝ) := by
  rw [mem_closure_nonneg_rationals_iff, nat_eq]
  constructor
  · rintro ⟨h, h0, h1⟩
    obtain ⟨a, rfl⟩ : ∃ a : ℝ, s = a := ⟨s.re, Complex.ext rfl h0⟩
    have : a * a = q := by exact_mod_cast h
    rw [← this, Real.sqrt_mul_self (show 0 ≤ a from h1)]
  · rintro rfl
    refine ⟨?_, rfl, Real.sqrt_nonneg _⟩
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg q), Complex.ofReal_natCast]

theorem main : RamanujanBridge.ComplexNumbersModel := ⟨⟨top, rfl, Complex.I_mul_I, one_ne_zero, dense, nhd⟩, fun z => (small_iff z).trans tendsto_pow_atTop_nhds_zero_iff_norm_lt_one, root⟩

end GeneralLinearForms.RamanujanBridge.ComplexFieldCharacterization
