import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.Bochner

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
open Filter Topology Set Metric MeasureTheory Complex ComplexConjugate
open scoped ContDiff

variable {d : ℕ} {M : RiemannDomain d} {φ ψ Φ : M → ℝ} {β : Fin d → M → ℂ} {f : M → ℂ}

structure IsBarrier (ψ : M → ℝ) : Prop where
  smoothAt : ∀ p, SmoothAt ℝ ψ p
  nonneg : ∀ p, 0 ≤ ψ p
  isCompact : ∀ c, IsCompact {p | ψ p ≤ c}
  le_levi : ∀ p ξ, ‖delReal ψ p ξ‖ ^ 2 ≤ levi ψ p ξ
  bounded : ∀ j, ∃ c, ∀ p, ‖Real.exp (-ψ p) * wirtinger (-I) j (fun q => ψ q) p‖ ≤ c

theorem exists_step_functions : ∃ K ≥ (1 : ℝ), ∀ n : ℝ, ∃ S : ℝ → ℝ, ContDiff ℝ ∞ S ∧
    (∀ t, 0 ≤ S t ∧ S t ≤ 1 ∧ -K ≤ deriv S t ∧ deriv S t ≤ 0 ∧ deriv (deriv S) t ≤ K) ∧
    (∀ t < n, S =ᶠ[𝓝 t] fun _ => 1) ∧ ∀ t > n + 1, S t = 0 := by
  let S t := Real.smoothTransition (1 - t)
  have hS : ContDiff ℝ ∞ S := Real.smoothTransition.contDiff.comp (by fun_prop)
  have h1 t (ht : t < 0) : S t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have h0 t (ht : 1 < t) : S t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have hc : HasCompactSupport (deriv S) := .intro (isCompact_Icc (a := 0) (b := 1)) fun t ht => by
    rcases not_and_or.1 ht with ht | ht
    · exact (EventuallyEq.deriv_eq ((eventually_lt_nhds (not_le.1 ht)).mono h1)).trans (deriv_const _ _)
    · exact (EventuallyEq.deriv_eq ((eventually_gt_nhds (not_le.1 ht)).mono h0)).trans (deriv_const _ _)
  obtain ⟨a, ha⟩ := hc.exists_bound_of_continuous (hS.iterate_deriv 1).continuous
  obtain ⟨b, hb⟩ := hc.deriv.exists_bound_of_continuous (hS.iterate_deriv 2).continuous
  refine ⟨max 1 (max a b), by simp, fun n => ⟨fun t => S (t - n), hS.comp (by fun_prop), fun t => ?_,
    fun t ht => (eventually_lt_nhds ht).mono fun y hy => h1 _ (by linarith), fun t ht => h0 _ (by linarith)⟩⟩
  rw [show deriv (fun t => S (t - n)) = fun t => deriv S (t - n) from funext fun t => deriv_comp_sub_const ..,
    deriv_comp_sub_const]
  exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _, neg_le_of_abs_le ((ha _).trans (by simp)),
    Antitone.deriv_nonpos fun x y h => Real.smoothTransition.monotone (by linarith),
    le_of_abs_le ((hb _).trans (by simp))⟩

theorem cutoff_bound {S S' S'' K L L' Y E m : ℝ} {N g : ℂ} (hm : 0 < m) (hE : 0 ≤ E) (h0 : 0 ≤ S) (h1 : S ≤ 1)
    (h2 : -K ≤ S') (h3 : S' ≤ 0) (h4 : S'' ≤ K) (h5 : 1 - S ≤ K) (hN : ‖N‖ ^ 2 ≤ L') (hY : Y ≤ L * E) :
    Y + (S' * L' + S'' * ‖N‖ ^ 2 + 2 * (S' * N * conj (g - 2 * N)).re + S * ‖g - 2 * N‖ ^ 2 -
      S * (L + (m + 4) * L')) * E ≤ (1 + 4 / m) * (‖g‖ ^ 2 * E) + K * (|Y| + 6 * (‖N‖ ^ 2 * E) + ‖g‖ ^ 2 * E) := by
  have a : ‖g - 2 * N‖ ^ 2 + ‖2 * g + m * N‖ ^ 2 / m = (1 + 4 / m) * ‖g‖ ^ 2 + (m + 4) * ‖N‖ ^ 2 := by
    simp [Complex.sq_norm, normSq_apply]; field_simp; ring
  have b : 2 * (S' * N * conj (g - 2 * N)).re = S' * ‖g + N‖ ^ 2 - S' * (5 * ‖N‖ ^ 2 + ‖g‖ ^ 2) := by
    simp [Complex.sq_norm, normSq_apply]; ring
  have c : 0 ≤ ‖2 * g + m * N‖ ^ 2 / m := by positivity
  have hL : 0 ≤ L' := (sq_nonneg _).trans hN
  have h6 := sub_nonneg.2 h1
  have e := mul_le_mul_of_nonneg_left (le_abs_self Y) h6
  linear_combination S * hY + e + |Y| * h5 + E * (b + S * (a + c + (m + 4) * hN) + (1 + 4 / m) * ‖g‖ ^ 2 * h1 +
    (L' + ‖g + N‖ ^ 2) * h3 + (5 * ‖N‖ ^ 2 + ‖g‖ ^ 2) * h2 + ‖N‖ ^ 2 * h4)

theorem integral_le_of_le_levi (hφ : ∀ p, SmoothAt ℝ φ p) (hψ : IsBarrier ψ) {m : ℝ} (hm : 0 < m) {g : M → ℂ}
    (hβ : IsClosedWithDivergence β fun p => g p + delReal (fun q => φ q + (m + 2) * ψ q) p (β · p))
    (hg : Integrable fun p => ‖g p‖ ^ 2 * Real.exp (-(φ p + (m + 4) * ψ p)))
    (hN : Integrable fun p => ‖delReal ψ p (β · p)‖ ^ 2 * Real.exp (-(φ p + (m + 4) * ψ p))) {Y : M → ℝ}
    (hY : Integrable Y) (hle : ∀ p, Y p ≤ levi φ p (β · p) * Real.exp (-(φ p + (m + 4) * ψ p))) :
    ∫ p, Y p ≤ (1 + 4 / m) * ∫ p, ‖g p‖ ^ 2 * Real.exp (-(φ p + (m + 4) * ψ p)) := by
  obtain ⟨K, hK, hS⟩ := exists_step_functions
  have hZ := ((hY.abs.add (hN.const_mul 6)).add hg).const_mul K
  have hA (n : ℝ) : MeasurableSet {p | n ≤ ψ p} := (continuous_of_smoothAt hψ.1).measurable measurableSet_Ici
  have hlim := tendsto_setIntegral_of_antitone hA (fun a b h p hp => h.trans hp) ⟨0, hZ.integrableOn⟩
  rw [show ⋂ n : ℝ, {p | n ≤ ψ p} = ∅ from iInter_eq_empty_iff.2 fun p => ⟨ψ p + 1, by simp⟩, setIntegral_empty] at hlim
  refine sub_nonpos.1 (ge_of_tendsto' hlim fun n => ?_)
  obtain ⟨S, hS, hb, h1, h0⟩ := hS n
  have hτ p := (hψ.1 p).comp hS.contDiffAt
  have hΨ p := (hφ p).add ((smoothAt_const (m + 4)).mul (hψ.1 p))
  obtain ⟨hi, hpos⟩ := hβ.bochner_nonneg (fun p => (hτ p).mul (hΨ p).neg.exp)
    (.intro (hψ.isCompact (n + 1)) fun p hp => by simp [h0 _ (not_le.1 hp)])
    fun p => mul_nonneg (hb _).1 (Real.exp_nonneg _)
  have := integral_mono (hY.add hi) ((hg.const_mul (1 + 4 / m)).add (hZ.indicator (hA n))) fun p => ?_
  · rw [integral_add' hY hi, integral_add' (hg.const_mul _) (hZ.indicator (hA n)), integral_indicator (hA n),
      integral_const_mul] at this
    linarith
  have e (a b c : ℂ) : a + (b + (m + 2 : ℝ) * c) - (b + (m + 4 : ℝ) * c) = a - 2 * c := by push_cast; ring
  simp only [Pi.add_apply]
  rw [bochner_mul_exp (hτ p) (hΨ p), delReal_add_mul (hφ p) (hψ.1 p), delReal_add_mul (hφ p) (hψ.1 p), e,
    levi_add _ (hφ p) ((smoothAt_const _).mul (hψ.1 p)), levi_const_mul _ (hψ.1 p), bochner,
    levi_comp' (hψ.1 p) hS.contDiffAt, delReal_comp (hψ.1 p) (hS.differentiable (by simp) _).hasDerivAt]
  obtain ⟨b0, b1, b2, b3, b4⟩ := hb (ψ p)
  by_cases hp : p ∈ {p | n ≤ ψ p}
  · rw [indicator_of_mem hp]
    exact cutoff_bound hm (Real.exp_nonneg _) b0 b1 b2 b3 b4 (by linarith) (hψ.le_levi _ _) (hle p)
  · have h := h1 _ (not_le.1 hp)
    rw [indicator_of_notMem hp]
    exact (cutoff_bound (K := 0) hm (Real.exp_nonneg _) b0 b1 (by simp [h.deriv_eq]) b3 (by simp [h.deriv.deriv_eq])
      (by simp [h.eq_of_nhds]) (hψ.le_levi _ _) (hle p)).trans (by rw [zero_mul])

theorem exists_projection {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (u : J → H)
    (x : H) : ∃ y : H, (∀ i, inner ℂ y (u i) = inner ℂ x (u i)) ∧
      ∀ L L' : H →L[ℂ] ℂ, (∀ i, L (u i) = L' (u i)) → L y = L' y := by
  let K := (Submodule.span ℂ (range u)).topologicalClosure
  refine ⟨K.starProjection x, fun i => ?_, fun L L' h =>
    ContinuousLinearMap.eqOn_closure_span (forall_mem_range.2 h) (K.starProjection_apply_mem x)⟩
  rw [K.inner_starProjection_left_eq_right,
    K.starProjection_eq_self_iff.2 (Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self i)))]

def IsDivergence (f : M → ℂ) : Prop := ∃ γ : Fin d → M → ℂ, (∀ j, IsTest (γ j)) ∧ f = fun p => ∑ j, wirtinger I j (γ j) p

theorem IsDivergence.isTest : IsDivergence f → IsTest f := fun ⟨_, h, e⟩ => e ▸ .sum fun j => (h j).wirtinger I j

theorem IsDivergence.exists_closed (hf : IsDivergence f) {E : M → ℂ} (hE : ∀ p, SmoothAt ℝ E p) (h0 : ∀ p, E p ≠ 0) :
    ∃ β : Fin d → M → ℂ, (∀ j, IsLocallyL2 (β j)) ∧ (∀ j, MemLp (fun p => β j p * E p) 2) ∧
      (∀ θ j k, IsTest θ → ∫ p, wirtinger I k θ p * β j p = ∫ p, wirtinger I j θ p * β k p) ∧
      ∀ u, (∀ p, SmoothAt ℝ u p) → (∀ j, MemLp (fun p => wirtinger I j u p * E p) 2) →
        ∫ p, f p * u p = -∑ j, ∫ p, wirtinger I j u p * E p * conj (β j p * E p) := by
  obtain ⟨γ, hγ, rfl⟩ := hf
  have hE' p := (hE p).inv (h0 p)
  let T {θ : M → ℂ} (h : IsTest θ) := (h.mul hE').star.memLp.toLp
  have hT {θ g : M → ℂ} (h : IsTest θ) (hg : MemLp (fun p => g p * E p) 2) :
      inner ℂ (T h) hg.toLp = ∫ p, θ p * g p := by
    rw [inner_toLp]
    congr 1 with p
    rw [RCLike.inner_apply, conj_conj]
    field_simp [h0 p]
  obtain ⟨B, h1, h2⟩ := exists_projection (H := PiLp 2 fun _ : Fin d => Lp ℂ 2 (volume : Measure M))
    (fun u : {u : M → ℂ // (∀ p, SmoothAt ℝ u p) ∧ ∀ j, MemLp (fun p => wirtinger I j u p * E p) 2} =>
      WithLp.toLp 2 fun j => (u.2.2 j).toLp) (WithLp.toLp 2 fun j => T (hγ j))
  have he j p : (E p)⁻¹ * B j p * E p = B j p := by field_simp [h0 p]
  have hB j : MemLp (fun p => (E p)⁻¹ * B j p * E p) 2 := by simpa only [he] using Lp.memLp (B j)
  have hB' j : (hB j).toLp = B j := by simp only [he, Lp.toLp_coeFn]
  refine ⟨_, fun j => (isLocallyL2_of_memLp (Lp.memLp (B j))).continuous_mul (continuous_of_smoothAt hE'), hB,
    fun θ j k h => ?_, fun u hu hi => ?_⟩
  · rw [← hT (h.wirtinger I k) (hB j), ← hT (h.wirtinger I j) (hB k), hB', hB']
    refine h2 (innerSL ℂ (T (h.wirtinger I k)) ∘L PiLp.proj 2 _ j) (innerSL ℂ (T (h.wirtinger I j)) ∘L PiLp.proj 2 _ k)
      fun u => (hT (h.wirtinger I k) (u.2.2 j)).trans (.trans ?_ (hT (h.wirtinger I j) (u.2.2 k)).symm)
    simp only [h.integral_wirtinger_mul fun p => (u.2.1 p).wirtinger, wirtinger_comm (j := j) (k := k) (u.2.1 _)]
  · simp only [Finset.sum_mul]
    rw [integral_finsetSum _ fun j _ => (((hγ j).wirtinger I j).mul hu).integrable]
    simp only [(hγ _).integral_wirtinger_mul hu, Finset.sum_neg_distrib, neg_inj, ← hT (hγ _) (hi _)]
    refine (h1 ⟨u, hu, hi⟩).symm.trans (Finset.sum_congr rfl fun j _ => .trans ?_ (inner_toLp (hB j) (hi j)))
    rw [hB']

theorem IsDivergence.exists_isClosedWithDivergence (hf : IsDivergence f) (hΦ : ∀ p, SmoothAt ℝ Φ p) :
    ∃ β : Fin d → M → ℂ, IsClosedWithDivergence β (fun p => conj (f p) * Real.exp (Φ p) + delReal Φ p (β · p)) ∧
      (∀ j, MemLp (fun p => β j p * Real.exp (-Φ p / 2)) 2) ∧
      ∀ u, (∀ p, SmoothAt ℝ u p) → (∀ j, MemLp (fun p => wirtinger I j u p * Real.exp (-Φ p / 2)) 2) →
        Integrable (fun p => delBar u p (β · p) * Real.exp (-Φ p)) ∧
          ∫ p, f p * u p = -∫ p, delBar u p (β · p) * Real.exp (-Φ p) := by
  have hE p := ((hΦ p).neg.div (smoothAt_const 2) two_ne_zero).exp.ofReal
  obtain ⟨β, hl, hm, hc, hu⟩ := hf.exists_closed hE fun p => by simp
  have key u (h : ∀ p, SmoothAt ℝ u p) (hi : ∀ j, MemLp (fun p => wirtinger I j u p * Real.exp (-Φ p / 2)) 2) :
      Integrable (fun p => delBar u p (β · p) * Real.exp (-Φ p)) ∧
        ∫ p, f p * u p = -∫ p, delBar u p (β · p) * Real.exp (-Φ p) := by
    have e p : delBar u p (β · p) * Real.exp (-Φ p) =
        ∑ j, wirtinger I j u p * Real.exp (-Φ p / 2) * conj (β j p * Real.exp (-Φ p / 2)) := by
      simp only [delBar_eq_sum, Finset.sum_mul, map_mul, conj_ofReal]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_mul_mul_comm, ← ofReal_mul, ← Real.exp_add, add_halves]
    have i j (_ : j ∈ Finset.univ) := (hi j).integrable_mul (hm j).star
    simp only [e, hu u h hi, neg_inj]
    exact ⟨integrable_finsetSum _ i, (integral_finsetSum _ i).symm⟩
  have hx p := (hΦ p).exp.ofReal
  have h1 := isLocallyL2_of_memLp (hf.isTest.star.mul hx).memLp
  have h2 : IsLocallyL2 fun p => delReal Φ p (β · p) := by
    simp only [delReal_eq_sum (hΦ _)]
    exact .sum fun j => (hl j).continuous_mul (continuous_of_smoothAt fun p => (hΦ p).ofReal.wirtinger)
  refine ⟨β, ⟨hl, h1.add h2, hc, fun θ h => ?_⟩, hm, key⟩
  have i j (_ : j ∈ Finset.univ) := (h.wirtinger (-I) j).integrable_mul (hl j)
  have h3 := congrArg conj (key _ (h.star.mul hx).1 fun j => (((h.star.mul hx).wirtinger I j).mul hE).memLp).2
  have e p ξ : conj (delBar (fun q => conj (θ q) * Real.exp (Φ q)) p ξ * Real.exp (-Φ p)) =
      del θ p ξ + θ p * delReal Φ p ξ := by
    rw [delBar_mul _ (h.1 p).conj (hx p)]
    simp only [delBar, del, delReal, diff_ofReal _ (hΦ p).exp, diff_conj _ (h.1 p), Real.exp_neg, mk_eq_add_mul_I,
      diff_comp_real _ (hΦ p) (Real.hasDerivAt_exp _)]
    have : (Real.exp (Φ p) : ℂ) ≠ 0 := by simp
    generalize Real.exp (Φ p) = a at *
    simp [map_ofNat]; field_simp; ring
  simp only [map_neg, ← integral_conj, e, del_eq_sum] at h3
  simp only [map_mul, conj_conj, conj_ofReal, mul_left_comm (conj (f _))] at h3
  simp only [mul_add]
  rw [integral_add (h.integrable_mul h1) (h.integrable_mul h2), h3,
    integral_add (integrable_finsetSum _ i) (h.integrable_mul h2), integral_finsetSum _ i]
  ring

theorem IsBarrier.dual_estimate (hψ : IsBarrier ψ) (hφ : ∀ p, SmoothPshAt φ p) {a : M → ℝ} {v : M → ℂ}
    (hv : ∀ p, SmoothAt ℝ v p) (ha : ∀ p, 0 ≤ a p) (hi : Integrable fun p => a p / Real.exp (φ p))
    (hb : ∀ p ξ, ‖delBar v p ξ‖ ^ 2 ≤ a p * levi φ p ξ)
    (hv' : ∀ j, MemLp (fun p => wirtinger I j v p * Real.exp (-φ p / 2)) 2) (hf : IsDivergence f) {m : ℝ} (hm : 0 < m) :
    -(2 * (∫ p, f p * v p).re) ≤
      (∫ p, a p / Real.exp (φ p)) + (1 + 4 / m) * ∫ p, ‖f p‖ ^ 2 * Real.exp (φ p + m * ψ p) := by
  have cφ := continuous_of_smoothAt fun p => (hφ p).1
  have cψ := continuous_of_smoothAt hψ.1
  have cf := hf.isTest.continuous
  obtain ⟨β, hβ, h2, hu⟩ := hf.exists_isClosedWithDivergence fun p => (hφ p).1.add ((smoothAt_const (m + 2)).mul (hψ.1 p))
  obtain ⟨i1, e1⟩ := hu v hv fun j => (hv' j).of_le
    ((continuous_of_smoothAt fun p => (hv p).wirtinger).fun_mul (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun p => by
      simp only [norm_mul, norm_real, Real.norm_eq_abs, Real.abs_exp]
      gcongr
      nlinarith [hψ.2 p])
  have e2 p : ‖conj (f p) * Real.exp (φ p + (m + 2) * ψ p)‖ ^ 2 * Real.exp (-(φ p + (m + 4) * ψ p)) =
      ‖f p‖ ^ 2 * Real.exp (φ p + m * ψ p) := by
    rw [norm_mul, norm_conj, Complex.norm_of_nonneg (Real.exp_nonneg _), mul_pow, mul_assoc, ← Real.exp_nat_mul,
      ← Real.exp_add]
    congr 2; push_cast; ring
  have := integral_le_of_le_levi (fun p => (hφ p).1) hψ hm hβ ?_ ?_ ((i1.re.const_mul 2).sub hi) fun p => ?_
  · rw [integral_sub' (i1.re.const_mul 2) hi, integral_const_mul, integral_re i1] at this
    simp only [e2, RCLike.re_to_complex] at this
    rw [e1, neg_re]
    linarith
  · simp only [e2]
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (hf.isTest.2.mono fun p hp h => hp (by simp [h]))
  · have h : MemLp (fun p => ∑ j, Real.exp (-ψ p) * wirtinger (-I) j (fun q => ψ q) p *
        (β j p * Real.exp (-(φ p + (m + 2) * ψ p) / 2))) 2 := memLp_finsetSum _ fun j _ => by
      obtain ⟨c, hc⟩ := hψ.bounded j
      exact (h2 j).of_le_mul ((continuous_of_smoothAt fun p => (hψ.1 p).neg.exp.ofReal.mul
        (hψ.1 p).ofReal.wirtinger).aestronglyMeasurable.mul (h2 j).aestronglyMeasurable)
          (ae_of_all _ fun p => norm_mul_le_of_le (hc p) le_rfl)
    refine ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h).congr (ae_of_all _ fun p => ?_)
    simp only [mul_comm (Real.exp (-ψ p) : ℂ), mul_mul_mul_comm (wirtinger (-I) _ _ p), ← Finset.sum_mul]
    rw [← delReal_eq_sum (hψ.1 p), ← ofReal_mul, ← Real.exp_add, norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg _),
      mul_pow, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  have hL := (hφ p).2 (β · p)
  have hp := ha p
  simp only [Pi.sub_apply, RCLike.re_to_complex, re_mul_ofReal]
  refine sub_le_iff_le_add'.2 (two_mul_le_add_of_sq_le_mul (by positivity) (by positivity) ?_)
  rw [div_eq_mul_inv, mul_mul_mul_comm, mul_pow, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_nat_mul]
  refine mul_le_mul (le_trans ?_ (hb p _)) (Real.exp_le_exp.2 ?_) (by positivity) (by positivity)
  · rw [Complex.sq_norm, sq]; exact re_sq_le_normSq _
  · push_cast; nlinarith [hψ.2 p]

end MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
