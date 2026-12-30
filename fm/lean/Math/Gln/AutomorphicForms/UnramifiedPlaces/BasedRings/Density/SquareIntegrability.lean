import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.Density.DominatedMean
set_option autoImplicit false
open Filter Topology MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity.TorusDensity
open ChamberAlternants N.BasedRingsWithPoints.PointedBasedRing
variable {n : ℕ}
section
variable (h : WeightLaurentPolynomials n)
def fr (f : WeightLaurentPolynomials n) (t : CompactTorus₂ n) : ℂ := ev t f / ev t (h * bar h)
def LaurentIntegrabilityCondition (f : WeightLaurentPolynomials n) : Prop := Integrable (fr h f) (μ n)
def J (f : WeightLaurentPolynomials n) : ℂ := ∫ t, fr h f t ∂μ n
theorem fr_m (f) : AEStronglyMeasurable (fr h f) (μ n) := ((ev_c f).measurable.div (ev_c _).measurable).aestronglyMeasurable
theorem fr_mul (g f t) : fr h (g * f) t = ev t g * fr h f t := by rw [fr, fr, map_mul _ g, mul_div_assoc]
theorem fr_sq (g t) : fr h (g * bar g) t = (‖ev t g‖ ^ 2 / ‖ev t h‖ ^ 2 : ℝ) := by rw [fr, ev_sq, ev_sq, Complex.ofReal_div]
theorem J_bar (f) : J h (bar f) = conj (J h f) := by
  rw [J, J, ← integral_conj]; congr 1; ext t; rw [fr, fr, ev_sq, ev_bar, map_div₀, Complex.conj_ofReal]
variable {h}
theorem LaurentIntegrabilityCondition.mul {f} (p : LaurentIntegrabilityCondition h f) (g) : LaurentIntegrabilityCondition h (g * f) := by
  obtain ⟨K, k⟩ := ev_bd g
  exact (Integrable.bdd_mul p (ev_c g).aestronglyMeasurable (.of_forall k)).congr (.of_forall fun t => (fr_mul h g f t).symm)
theorem J_add {f g} (p : LaurentIntegrabilityCondition h f) (q : LaurentIntegrabilityCondition h g) : J h (f + g) = J h f + J h g := by
  rw [J, J, J, ← integral_add p q]; simp only [fr, map_add, add_div]
theorem J_sum {ι : Type} (s : Finset ι) (f : ι → WeightLaurentPolynomials n) (p : ∀ i, LaurentIntegrabilityCondition h (f i)) : LaurentIntegrabilityCondition h (∑ i ∈ s, f i) ∧ J h (∑ i ∈ s, f i) = ∑ i ∈ s, J h (f i) := by
  have : fr h (∑ i ∈ s, f i) = fun t => ∑ i ∈ s, fr h (f i) t := by ext t; simp only [fr, map_sum, Finset.sum_div]
  rw [LaurentIntegrabilityCondition, J, this]; exact ⟨integrable_finsetSum _ fun i _ => p i, integral_finsetSum _ fun i _ => p i⟩
theorem fr_H (z : h ≠ 0) (f) : fr h (h * bar h * f) =ᵐ[μ n] fun t => ev t f := by
  filter_upwards [ae_ne (mul_ne_zero z (bar_ne z))] with t e; rw [fr, map_mul _ _ f, mul_div_cancel_left₀ _ e]
theorem J_H (z : h ≠ 0) (f) : LaurentIntegrabilityCondition h (h * bar h * f) ∧ J h (h * bar h * f) = f.coeff 0 := ⟨(ev_i f).congr (fr_H z f).symm, (integral_congr_ae (fr_H z f)).trans (int_ev f)⟩
theorem LaurentIntegrabilityCondition.l2 {g} (p : LaurentIntegrabilityCondition h (g * bar g)) : LaurentIntegrabilityCondition h (h * g) ∧ Tendsto (fun a => (J h (tm a * (h * g))).re) cofinite (𝓝 0) := by
  have : MemLp (fr h (h * g)) 2 (μ n) := (memLp_two_iff_integrable_sq_norm (fr_m h _)).2 (p.norm.congr (.of_forall fun t => by
    simp only [fr_sq]; rw [fr, ev_sq, map_mul]; by_cases e : ‖ev t h‖ = 0
    · simp [e]
    · simp; field_simp))
  exact ⟨this.integrable one_le_two, by simp only [J, fr_mul h (tm _)]; exact (Complex.continuous_re.tendsto 0).comp (rl this)⟩
theorem J_ac {w : CoordinatePermutations n} (e : ac w (h * bar h) = h * bar h) {f} (p : LaurentIntegrabilityCondition h f) : LaurentIntegrabilityCondition h (ac w f) ∧ J h (ac w f) = J h f := by
  have : fr h (ac w f) = fr h f ∘ fun t => t ∘ w := by ext t; simp only [fr, Function.comp, ← ev_ac, e]
  rw [LaurentIntegrabilityCondition, J, this]
  have q := integral_map (μ := μ n) (mp_w w).measurable.aemeasurable (f := fr h f) (by rw [(mp_w w).map_eq]; exact fr_m h f)
  rw [(mp_w w).map_eq] at q; exact ⟨(mp_w w).integrable_comp_of_integrable p, q.symm⟩
theorem J_lb (z : h ≠ 0) : ∃ c > 0, ∀ g ≠ 0, LaurentIntegrabilityCondition h (g * bar g) → c ≤ (J h (g * bar g)).re := by
  obtain ⟨K, k⟩ := ev_bd h
  refine ⟨1 / (K + 1) ^ 2, by positivity, fun g g0 p => ?_⟩
  have e := int_ev (g * bar g)
  simp only [ev_sq, integral_complex_ofReal] at e
  have e : ∫ t, ‖ev t g‖ ^ 2 ∂μ n = ((g * bar g).coeff 0 : ℤ) := by exact_mod_cast e
  have o : (1 : ℝ) ≤ ∫ t, ‖ev t g‖ ^ 2 ∂μ n := by rw [e]; exact_mod_cast one_le_coeff_zero_mul_bar g0
  simp only [J, fr_sq, integral_complex_ofReal, Complex.ofReal_re]
  refine (div_le_div_of_nonneg_right o (sq_nonneg _)).trans ?_
  rw [← integral_div]
  refine integral_mono_of_nonneg (.of_forall fun t => by positivity) (p.re.congr (.of_forall fun t => by simp only [fr_sq]; exact Complex.ofReal_re _)) ?_
  filter_upwards [ae_ne z] with t e
  have := norm_pos_iff.2 e; have := k t
  gcongr; linarith
end
variable {D : BasedRingWithPoints n} (L : D.Lat n)
theorem hw (d : BasedRingDeepChamberStatement) (e : L.DensityCondition) (w : L.W) : ac w.1 (L.h * bar L.h) = L.h * bar L.h := by
  obtain ⟨P, p0, s⟩ := star d L e
  have h0 := mul_ne_zero L.h0 (bar_ne L.h0)
  have v0 := mul_ne_zero (gl_alt (n := n)).2.1 (bar_ne gl_alt.2.1)
  have iV := permAct_vandermonde_mul_bar w.1
  generalize L.h * bar L.h = H at *
  generalize van n * bar (van n) = V at *
  obtain ⟨q, hN⟩ : P * H ∣ ∏ v : L.W, ac v.1 (P * H) := by simpa only [Subgroup.coe_one, ac_one] using Finset.dvd_prod_of_mem (fun v : L.W => ac v.1 (P * H)) (Finset.mem_univ 1)
  have q0 : q ≠ 0 := right_ne_zero_of_mul (hN ▸ Finset.prod_ne_zero_iff.2 fun v _ => ac_ne _ (mul_ne_zero p0 h0))
  have iN (v : L.W) : ac v.1 (P * H * q) = P * H * q := by
    rw [← hN, map_prod]; simp only [ac_ac]; exact Equiv.prod_comp (Equiv.mulLeft v) fun v => ac v.1 (P * H)
  have k (g) : co 0 (P * q * V * g) ≤ co 0 (ac w.1 (P * q * V) * g) := by
    have := s (q * (g - ac (w⁻¹).1 g)) 0 (fun t => ⟨0, by simp, by
      rw [show P * (q * (g - ac (w⁻¹).1 g)) * H = P * H * q * (g - ac (w⁻¹).1 g) by ring, T_mul L iN, map_sub, T_ac]; simp⟩) 1 (by simp)
    rw [map_one, show 1 * (P * (q * (g - ac (w⁻¹).1 g)) * V) = P * q * V * g - P * q * V * ac (w⁻¹).1 g by ring, ← co_ap, map_sub, co_ap _ (_ * ac _ _), ← constantTerm_permAct w.1, map_mul (ac _), ac_ac] at this
    simpa [ac_one, -map_mul] using this
  have iK : ac w.1 (P * q * V) = P * q * V := eq_of_constantTerm_mul_monomial fun a => le_antisymm (by have := k (-tm a); rwa [mul_neg, mul_neg, map_neg, map_neg, neg_le_neg_iff] at this) (k _)
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero p0 q0) v0) ?_
  calc _ = ac w.1 (P * q * V * H) := by rw [map_mul _ _ H, iK]
    _ = _ := by rw [show P * q * V * H = P * H * q * V by ring, map_mul, iN, iV]
theorem app (d : BasedRingDeepChamberStatement) (e : L.DensityCondition) : ∃ θ : ℕ → CompactTorus₂ n → ℝ, (∀ k t, 0 ≤ θ k t ∧ θ k t ≤ 1) ∧ (∀ᵐ t ∂μ n, Tendsto (θ · t) atTop (𝓝 1)) ∧
    ∀ k r, Integrable (fun t => θ k t * fr L.h (L.Ψ r * (van n * bar (van n))) t) (μ n) ∧
      ((∀ p ∈ D.Pt, 0 ≤ (tr (p.1 r)).re) → (∫ t, θ k t * fr L.h (L.Ψ r * (van n * bar (van n))) t ∂μ n).re ≤ Fintype.card L.W * D.ε r) := by
  obtain ⟨P, p0, s⟩ := star d L e
  obtain ⟨A, a0, b⟩ : ∃ A : ℕ, (0 : ℝ) < A ∧ ∀ t, ‖ev t (P * L.h)‖ ^ 2 ≤ A := by
    obtain ⟨K, k⟩ := ev_bd (P * L.h)
    exact ⟨K ^ 2 + 1, by positivity, fun t => by have := pow_le_pow_left₀ (norm_nonneg _) (k t) 2; push_cast; linarith⟩
  have b0 (t) : 0 ≤ 1 - ‖ev t (P * L.h)‖ ^ 2 / A := sub_nonneg.2 ((div_le_one a0).2 (b t))
  refine ⟨fun k t => 1 - (1 - ‖ev t (P * L.h)‖ ^ 2 / A) ^ k, fun k t => ⟨sub_nonneg.2 (pow_le_one₀ (b0 t) (sub_le_self _ (by positivity))), sub_le_self _ (pow_nonneg (b0 t) _)⟩, ?_, fun k r => ?_⟩
  · filter_upwards [ae_ne (mul_ne_zero p0 L.h0)] with t z
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (b0 t) (sub_lt_self _ (by positivity))).const_sub 1
  obtain ⟨q, z⟩ := sub_dvd_pow_sub_pow (A : WeightLaurentPolynomials n) (A - P * L.h * bar (P * L.h)) k
  have z (t) : ev t (P * (bar P * q) * (L.h * bar L.h)) = (A ^ k * (1 - (1 - ‖ev t (P * L.h)‖ ^ 2 / A) ^ k) : ℝ) := by
    rw [show P * (bar P * q) * (L.h * bar L.h) = (A - (A - P * L.h * bar (P * L.h))) * q by rw [map_mul]; ring, ← z, map_sub, map_pow, map_pow, map_sub, ev_sq, map_natCast,
      mul_sub, ← mul_pow, mul_sub, mul_div_cancel₀ _ a0.ne']
    simp
  have c : (fun t => ((1 - (1 - ‖ev t (P * L.h)‖ ^ 2 / A) ^ k : ℝ) : ℂ) * fr L.h (L.Ψ r * (van n * bar (van n))) t) =ᵐ[μ n]
      fun t => ev t (L.Ψ r * (P * (bar P * q) * (van n * bar (van n)))) / (A ^ k : ℝ) := by
    filter_upwards [fr_H L.h0 (L.Ψ r * (P * (bar P * q) * (van n * bar (van n))))] with t y
    rw [← y, show L.h * bar L.h * (L.Ψ r * (P * (bar P * q) * (van n * bar (van n)))) = P * (bar P * q) * (L.h * bar L.h) * (L.Ψ r * (van n * bar (van n))) by ring,
      fr_mul _ (_ * _ * _), z, Complex.ofReal_mul, mul_assoc, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (by positivity))]
  refine ⟨((ev_i _).div_const _).congr c.symm, fun hr => ?_⟩
  have := s (bar P * q) (Fintype.card L.W * A ^ k) (fun t => ⟨_, ?_, by simp only [T_ap, map_sum, ev_ac, z]; exact (Complex.ofReal_sum _ _).symm⟩) r hr
  · rw [integral_congr_ae c, integral_div, int_ev, Complex.div_ofReal_re, div_le_iff₀ (by positivity), Complex.intCast_re, mul_right_comm (_ : ℝ)]
    exact_mod_cast this
  simpa using Finset.sum_le_card_nsmul Finset.univ _ ((A : ℝ) ^ k) fun (w : L.W) _ => mul_le_of_le_one_right (by positivity) (sub_le_self _ (pow_nonneg (b0 (t ∘ w.1)) k))
theorem dom (d : BasedRingDeepChamberStatement) (e : L.DensityCondition) : LaurentIntegrabilityCondition L.h (van n * bar (van n)) ∧
    ∀ r, (∀ p ∈ D.Pt, 0 ≤ (tr (p.1 r)).re) → (J L.h (L.Ψ r * (van n * bar (van n)))).re ≤ Fintype.card L.W * D.ε r := by
  obtain ⟨θ, b, l, s⟩ := app L d e
  have l (f) : ∀ᵐ t ∂μ n, Tendsto (fun k => θ k t * fr L.h f t) atTop (𝓝 (fr L.h f t)) := l.mono fun t z => by
    simpa using ((Complex.continuous_ofReal.tendsto 1).comp z).mul_const (fr L.h f t)
  have i : LaurentIntegrabilityCondition L.h (van n * bar (van n)) := by
    refine memLp_one_iff_integrable.1 (memLp_iff.2 <| (Lp.eLpNorm_le_of_ae_tendsto (C := .ofReal (Fintype.card L.W * D.ε 1)) (.of_forall fun k => ?_) (fun k => ?_) (fr_m _ _) (l _)).trans_lt ENNReal.ofReal_lt_top)
    all_goals obtain ⟨x, y⟩ := s k 1; rw [map_one, one_mul] at x y
    · rw [eLpNorm_one_eq_lintegral_enorm x.1, ← ofReal_integral_norm_eq_lintegral_enorm x]
      refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ (y (by simp)))
      simp only [fr_sq, ← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_re, Complex.norm_real]
      congr 1; ext t; have := (b k t).1; exact Real.norm_of_nonneg (by positivity)
    exact x.1
  refine ⟨i, fun r hr => le_of_tendsto' ((Complex.continuous_re.tendsto _).comp (tendsto_integral_of_dominated_convergence _ (fun k => (s k r).1.1) (i.mul (L.Ψ r)).norm
    (fun k => .of_forall fun t => ?_) (l _))) fun k => (s k r).2 hr⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (b k t).1]; exact mul_le_of_le_one_left (norm_nonneg _) (b k t).2
end UnramifiedPlaces.BasedRingRigidity.TorusDensity
