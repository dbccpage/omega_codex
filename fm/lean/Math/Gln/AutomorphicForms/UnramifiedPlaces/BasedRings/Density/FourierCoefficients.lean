import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.Lattice.Lemmas
import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.Chamber.VandermondeAlternant
set_option autoImplicit false
open Filter Topology MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity.TorusDensity
open ChamberAlternants N.BasedRingsWithPoints.PointedBasedRing
variable {n : ℕ}
abbrev CompactTorus₂ (n : ℕ) := Fin n → Circle
scoped instance mT : MeasurableSpace (CompactTorus₂ n) := borel _
scoped instance bT : BorelSpace (CompactTorus₂ n) := ⟨rfl⟩
def μ (n : ℕ) : Measure (CompactTorus₂ n) := Measure.haarMeasure ⊤
scoped instance hT : (μ n).IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
scoped instance pT : IsProbabilityMeasure (μ n) := ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩
theorem mon_m (s t : CompactTorus₂ n) (a) : mon (s * t) a = mon s a * mon t a := by simp [mon, mul_zpow, Finset.prod_mul_distrib]
theorem mon_a (t : CompactTorus₂ n) (a c) : mon t (a + c) = mon t a * mon t c := by simp [mon, zpow_add, Finset.prod_mul_distrib]
theorem mon_n (t : CompactTorus₂ n) (a) : mon t (-a) = (mon t a)⁻¹ := by simp [mon]
theorem mon_c (a : WeightLattice n) : Continuous fun t : CompactTorus₂ n => (mon t a : ℂ) := by unfold mon; fun_prop
theorem ev_c (f : WeightLaurentPolynomials n) : Continuous fun t : CompactTorus₂ n => ev t f := laurent_induction (p := fun f => Continuous fun t : CompactTorus₂ n => ev t f) (fun a => by simpa only [eval_monomial_circle] using mon_c a)
  (fun f g p q => by simpa only [map_add] using p.fun_add q) (fun r f p => by simp only [map_zsmul]; exact p.zsmul r) f
theorem ev_bd (f : WeightLaurentPolynomials n) : ∃ K : ℕ, ∀ t : CompactTorus₂ n, ‖ev t f‖ ≤ K := by
  obtain ⟨K, h⟩ := isCompact_univ.exists_bound_of_continuousOn (ev_c f).continuousOn
  exact ⟨⌈K⌉₊, fun t => (h t trivial).trans (Nat.le_ceil _)⟩
theorem ev_bar (t : CompactTorus₂ n) (f) : ev t (bar f) = conj (ev t f) :=
  laurent_addHom_ext (f := ((ev t).comp bar).toAddMonoidHom) (g := ((starRingEnd ℂ).comp (ev t)).toAddMonoidHom) (fun a => by simp [eval_monomial_circle, mon_n, ← Circle.coe_inv_eq_conj]) f
theorem ev_sq (t : CompactTorus₂ n) (f) : ev t (f * bar f) = (‖ev t f‖ ^ 2 : ℝ) := by rw [map_mul, ev_bar, Complex.mul_conj']; simp
def ac (w : CoordinatePermutations n) : WeightLaurentPolynomials n →+* WeightLaurentPolynomials n := (gl n).act w
theorem permAct_monomial (w : CoordinatePermutations n) (a) : ac w (tm a) = tm (a ∘ w.symm) := act_monomial₂ (y := gl n) w a
theorem ac_ac (v w : CoordinatePermutations n) (f) : ac v (ac w f) = ac (v * w) f := (gl n).act_act v w f
theorem ac_one (f : WeightLaurentPolynomials n) : ac 1 f = f := act_one (y := gl n) f
theorem ac_bar (w : CoordinatePermutations n) (f) : ac w (bar f) = bar (ac w f) := act_bar (y := gl n) w f
theorem constantTerm_permAct (w : CoordinatePermutations n) (f) : (ac w f).coeff 0 = f.coeff 0 := co_act (y := gl n) w f 0
theorem ac_van (w : CoordinatePermutations n) : ac w (van n) = (w.sign : ℤ) • van n := gl_alt.2.2 w
theorem ac_ne (w : CoordinatePermutations n) {f} (h : f ≠ 0) : ac w f ≠ 0 := fun e => h (by rw [← ac_one f, ← inv_mul_cancel w, ← ac_ac, e, map_zero])
theorem bar_ne {f : WeightLaurentPolynomials n} (h : f ≠ 0) : bar f ≠ 0 := fun e => h (by rw [← bar_bar f, e, map_zero])
theorem ev_ac (t : CompactTorus₂ n) (w : CoordinatePermutations n) (f) : ev t (ac w f) = ev (t ∘ w) f :=
  laurent_addHom_ext (f := ((ev t).comp (ac w)).toAddMonoidHom) (g := (ev (t ∘ w)).toAddMonoidHom) (fun a => by
    show ev t (ac w (tm a)) = ev _ _
    rw [permAct_monomial, eval_monomial_circle, eval_monomial_circle]; congr 1
    exact (Equiv.prod_comp w fun i => t i ^ a (w.symm i)).symm.trans (by simp [mon])) f
theorem ev_i (f : WeightLaurentPolynomials n) : Integrable (fun t => ev t f) (μ n) := (ev_c f).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
theorem inf_ord {a : WeightLattice n} (h : a ≠ 0) : ∃ s : CompactTorus₂ n, ∀ m : ℕ, 0 < m → mon (s ^ m) a ≠ 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  refine ⟨Pi.mulSingle i (Circle.exp 1), fun m p e => ?_⟩
  have : mon (Pi.mulSingle i (Circle.exp 1) ^ m : CompactTorus₂ n) a = Circle.exp ((a i * m : ℤ) : ℝ) := by
    rw [mon, Finset.prod_eq_single i (fun j _ q => by simp [q]) (by simp)]
    ext; simp [← Complex.exp_nat_mul, ← Complex.exp_int_mul]
  obtain ⟨k, q⟩ := Circle.exp_eq_one.1 (this ▸ e)
  have z : a i * m ≠ 0 := mul_ne_zero hi (by exact_mod_cast p.ne')
  have k0 : k * 2 ≠ 0 := by rintro r; apply z; have : k = 0 := (by omega); rw [this] at q; exact_mod_cast (q.trans (by simp) : _ = (0 : ℝ))
  exact (irrational_pi.intCast_mul k0).ne_int (a i * m) (by rw [q]; push_cast; ring)
theorem int_ev (f : WeightLaurentPolynomials n) : ∫ t, ev t f ∂μ n = f.coeff 0 := by
  refine laurent_induction (p := fun f => ∫ t, ev t f ∂μ n = f.coeff 0) (fun a => ?_) (fun f g p q => by simp only [map_add]; rw [integral_add (ev_i f) (ev_i g), p, q]; simp)
    (fun r f p => by simp only [map_zsmul, zsmul_eq_mul (ev _ _)]; rw [integral_const_mul, p, coeff_zsmul_laurent]; simp) f
  rw [coeff_monomial_weight]; split_ifs with h
  · simp [h, monomial_zero_weight]
  obtain ⟨s, q⟩ := inf_ord h
  have := integral_mul_left_eq_self (μ := μ n) (fun t => ev t (tm a)) (s ^ 1)
  simp only [eval_monomial_circle, mon_m, Circle.coe_mul] at this ⊢
  rw [integral_const_mul] at this
  simpa using (mul_left_eq_self₀.1 this).resolve_left fun e => q 1 one_pos (Circle.ext e)
theorem art (S : Finset (WeightLattice n)) : ∀ c : WeightLattice n → ℂ, μ n {t | ∑ a ∈ S, c a * mon t a = 0} ≠ 0 → ∀ a ∈ S, c a = 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert b S m ih =>
    intro c h
    have k : ∀ a ∈ S, c a = 0 := fun a q => by
      obtain ⟨s, o⟩ := inf_ord (a := a - b) (sub_ne_zero.2 (by rintro rfl; exact m q))
      obtain ⟨k, k0, z⟩ := (measurePreserving_mul_left (μ n) s).conservative.exists_gt_measure_inter_ne_zero
        (isClosed_eq (continuous_finsetSum _ fun a _ => continuous_const.fun_mul (mon_c a)) continuous_const).measurableSet.nullMeasurableSet h 0
      have := ih (fun a => c a * (mon (s ^ k) a - mon (s ^ k) b)) (fun e => z (measure_mono_null (fun t ⟨x, y⟩ => ?_) e)) a q
      · refine (mul_eq_zero.1 this).resolve_right fun e => o k k0 ?_
        rw [sub_eq_add_neg, mon_a, mon_n, mul_inv_eq_one]; exact Circle.ext (sub_eq_zero.1 e)
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, mul_left_iterate, Finset.sum_insert m, mon_m, Circle.coe_mul] at x y ⊢
      rw [Finset.sum_congr rfl fun a _ => show _ = c a * (mon (s ^ k) a * mon t a) - mon (s ^ k) b * (c a * mon t a) by ring, Finset.sum_sub_distrib, ← Finset.mul_sum]
      linear_combination y - (mon (s ^ k) b : ℂ) * x
    obtain ⟨t, e⟩ := nonempty_of_measure_ne_zero h
    rw [Set.mem_ofPred_eq, Finset.sum_insert m, Finset.sum_eq_zero fun a q => by simp [k a q]] at e
    simpa using ⟨by simpa using e, k⟩
theorem ae_ne {f : WeightLaurentPolynomials n} (h : f ≠ 0) : ∀ᵐ t ∂μ n, ev t f ≠ 0 := by
  by_contra z
  refine h ((eq_sum_coeff_smul_monomial₂ f).trans (Finset.sum_eq_zero fun a m => ?_))
  have := art f.coeff.support (fun a => f.coeff a) (fun e => z (measure_mono_null (fun t q => ?_) e)) a m
  · simp [show f.coeff a = 0 by exact_mod_cast this]
  have q : ev t f = 0 := by simpa using q
  rw [eq_sum_coeff_smul_monomial₂ f, map_sum] at q; simpa [eval_monomial_circle] using q
theorem mp_w (w : CoordinatePermutations n) : MeasurePreserving (fun t : CompactTorus₂ n => t ∘ w) (μ n) (μ n) :=
  MonoidHom.measurePreserving (f := ⟨⟨fun t : CompactTorus₂ n => t ∘ w, rfl⟩, fun _ _ => rfl⟩) (continuous_pi fun i => continuous_apply _) (fun t => ⟨t ∘ w.symm, by ext; simp⟩) rfl
theorem rl {G : CompactTorus₂ n → ℂ} (h : MemLp G 2 (μ n)) : Tendsto (fun a => ∫ t, ev t (tm a) * G t ∂μ n) cofinite (𝓝 0) := by
  let e (a : WeightLattice n) : Lp ℂ 2 (μ n) := ContinuousMap.toLp 2 (μ n) ℂ ⟨_, ev_c (bar (tm a))⟩
  have o : Orthonormal ℂ e := orthonormal_iff_ite.2 fun a c => by
    simp only [e, ContinuousMap.inner_toLp, ContinuousMap.coe_mk, ← ev_bar, ← map_mul, int_ev, bar_monomial₂, ← monomial_add_weight, coeff_monomial_weight]
    simp [neg_add_eq_zero, eq_comm]
  have := (o.inner_products_summable h.toLp).tendsto_cofinite_zero.sqrt
  simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at this
  refine (tendsto_zero_iff_norm_tendsto_zero.2 this).congr fun a => ?_
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [h.coeFn_toLp, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (μ n) ⟨_, ev_c (bar (tm a))⟩] with t p q
  rw [p, q]; simp only [ContinuousMap.coe_mk, ev_bar]; simp [mul_comm]
theorem one_le_coeff_zero_mul_bar {f : WeightLaurentPolynomials n} (h : f ≠ 0) : 1 ≤ (f * bar f).coeff 0 := by
  have : (0 : ℝ) < ∫ t, ‖ev t f‖ ^ 2 ∂μ n := by
    obtain ⟨t, q⟩ := (ae_ne h).exists
    exact ((ev_c f).norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _) (fun _ => sq_nonneg _) (x := t) (by simpa using q)
  have e := int_ev (f * bar f)
  simp only [ev_sq, integral_complex_ofReal] at e
  have e : ∫ t, ‖ev t f‖ ^ 2 ∂μ n = ((f * bar f).coeff 0 : ℤ) := by exact_mod_cast e
  rw [e] at this; exact_mod_cast this
theorem eq_of_constantTerm_mul_monomial {f g : WeightLaurentPolynomials n} (h : ∀ a, (f * tm a).coeff 0 = (g * tm a).coeff 0) : f = g := by
  ext a; simpa [coeff_mul_monomial_weight] using h (-a)
end UnramifiedPlaces.BasedRingRigidity.TorusDensity
