import Gln.Functoriality.TensorProducts.AnalyticContinuation.PhragmenLindelof
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.IntegralRepresentationProducts
open MeasureTheory Filter Topology Set Metric
open scoped Real NNReal ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Z
namespace EntireFamilies

theorem coeff_ne_zero_analyticOrderAt (E : ℂ → ℂ) (s₀ : ℂ) (r : ℕ) (hE : Differentiable ℂ E) :
    (co r s₀ E ≠ 0 → ∃ q : ℕ, q ≤ r ∧ analyticOrderAt E s₀ = q) ∧ (analyticOrderAt E s₀ = r → co r s₀ E ≠ 0) := by
  have hA := hE.analyticAt s₀
  constructor
  · intro h
    have h1 : ¬ ((r + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt E s₀ := by
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hA]
      intro h'
      exact h (h' r (Nat.lt_succ_self r))
    push Not at h1
    obtain ⟨q, hq⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt h1)
    refine ⟨q, ?_, hq.symm⟩
    rw [← hq] at h1
    have : q < r + 1 := by exact_mod_cast h1
    omega
  · intro h hc
    have h1 : ((r + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt E s₀ := by
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hA]
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hA).1 h.ge i hi
      · rw [hi]; exact hc
    rw [h] at h1
    have : r + 1 ≤ r := by exact_mod_cast h1
    omega

theorem iter_lin (E E' : ℂ → ℂ) (c : ℂ) (hE : Differentiable ℂ E) (hE' : Differentiable ℂ E') :
    ∀ r : ℕ, deriv^[r] (fun s => E s + c * E' s) = (fun s => deriv^[r] E s + c * deriv^[r] E' s) ∧
      Differentiable ℂ (deriv^[r] E) ∧ Differentiable ℂ (deriv^[r] E')
  | 0 => ⟨rfl, hE, hE'⟩
  | r + 1 => by
    obtain ⟨h1, h2, h3⟩ := iter_lin E E' c hE hE' r
    refine ⟨?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', h1, Function.iterate_succ_apply', Function.iterate_succ_apply']
      funext s
      exact ((h2 s).hasDerivAt.add ((h3 s).hasDerivAt.const_mul c)).deriv
    · rw [Function.iterate_succ_apply']; exact h2.deriv
    · rw [Function.iterate_succ_apply']; exact h3.deriv

theorem co_add (E E' : ℂ → ℂ) (c : ℂ) (s₀ : ℂ) (r : ℕ) (hE : Differentiable ℂ E) (hE' : Differentiable ℂ E') :
    co r s₀ (fun s => E s + c * E' s) = co r s₀ E + c * co r s₀ E' := by
  simp only [co_eq, (iter_lin E E' c hE hE' r).1]

theorem pol_any {s₀ : ℂ} {t : ℤ} {Z a E : ℂ → ℂ} {x : ℝ} {p : ℕ} (hP : Pol s₀ t Z) (ha : Differentiable ℂ a)
    (hE : Differentiable ℂ E) (he : ∀ s : ℂ, x < s.re → E s = Z s * a s) (hp : analyticOrderAt a s₀ = p) :
    ∃ q : ℕ, analyticOrderAt E s₀ = q ∧ (q : ℤ) + t ≤ p := by
  obtain ⟨x₁, a₁, E₁, p₁, q₁, ha₁, hE₁, he₁, hp₁, hq₁, ht⟩ := hP
  have eq : (fun s => E s * a₁ s) = fun s => E₁ s * a s :=
    CyclicBaseChange.I.ComplexArchimedeanExponents.id_ent (hE.mul ha₁) (hE₁.mul ha) (a := max x x₁) fun s hs => by
      rw [he s (lt_of_le_of_lt (le_max_left _ _) hs), he₁ s (lt_of_le_of_lt (le_max_right _ _) hs)]
      ring
  have o1 : analyticOrderAt (fun s => E s * a₁ s) s₀ = analyticOrderAt E s₀ + p₁ := by
    rw [← hp₁]; exact analyticOrderAt_mul (hE.analyticAt s₀) (ha₁.analyticAt s₀)
  have o2 : analyticOrderAt (fun s => E₁ s * a s) s₀ = q₁ + p := by
    rw [← hq₁, ← hp]; exact analyticOrderAt_mul (hE₁.analyticAt s₀) (ha.analyticAt s₀)
  rw [eq, o2] at o1
  have hne : analyticOrderAt E s₀ ≠ ⊤ := fun h => by
    rw [h, top_add] at o1
    have : ((q₁ + p : ℕ) : ℕ∞) = ⊤ := by push_cast; exact o1
    exact ENat.natCast_ne_top _ this
  obtain ⟨q, hq⟩ := ENat.ne_top_iff_exists.1 hne
  refine ⟨q, hq.symm, ?_⟩
  rw [← hq] at o1
  have : q₁ + p = q + p₁ := by exact_mod_cast o1
  omega

theorem pol_smul {s₀ : ℂ} {t : ℤ} {Z Z' : ℂ → ℂ} {x : ℝ} {c : ℂ} (hc : c ≠ 0) (hZ : ∀ s : ℂ, x < s.re → Z' s = c * Z s)
    (hP : Pol s₀ t Z) : Pol s₀ t Z' := by
  obtain ⟨x₁, a, E, p, q, ha, hE, he, hp, hq, ht⟩ := hP
  refine ⟨max x x₁, a, fun s => c * E s, p, q, ha, hE.const_mul c, fun s hs => ?_, hp, ?_, ht⟩
  · show c * E s = Z' s * a s
    rw [hZ s (lt_of_le_of_lt (le_max_left _ _) hs), he s (lt_of_le_of_lt (le_max_right _ _) hs)]
    ring
  · have h := analyticOrderAt_mul (analyticAt_const (v := c) (x := s₀)) (hE.analyticAt s₀)
    rw [(analyticOrderAt_eq_zero (f := fun _ : ℂ => c) (z₀ := s₀)).2 (Or.inr hc), zero_add, hq] at h
    exact h

theorem at1 : EntireOrderProperties := ⟨fun E s₀ r hE => coeff_ne_zero_analyticOrderAt E s₀ r hE, fun E E' c s₀ r hE hE' => co_add E E' c s₀ r hE hE',
  fun s₀ t Z a E x p hP ha hE he hp => pol_any hP ha hE he hp, fun s₀ t Z Z' x c hc hZ hP => pol_smul hc hZ hP⟩

theorem circ_int {g : ℂ → ℂ} (c : ℂ) (R : ℝ) :
    (∮ z in C(c, R), g z) = ∫ θ in Ioc 0 (2 * π), deriv (circleMap c R) θ * g (circleMap c R θ) := by
  rw [circleIntegral, intervalIntegral.integral_of_le (by positivity)]
  rfl

theorem hol_tau (E : ℂ → ℂ → ℂ) (hc : Continuous (Function.uncurry E)) (hd : ∀ τ, Differentiable ℂ (E τ))
    (hx : ∀ R : ℝ, ∃ x : ℝ, ∀ s : ℂ, x < s.re → DifferentiableOn ℂ (E · s) (ball 0 R)) (s : ℂ) :
    Differentiable ℂ fun τ => E τ s := by
  intro τ₁
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ‖τ₁‖ + 1 := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; positivity
  obtain ⟨x, hx⟩ := hx (R + 1)
  have cauchy : ∀ τ ∈ ball (0 : ℂ) R, ∀ s : ℂ, x < s.re →
      (2 * π * Complex.I : ℂ)⁻¹ • (∮ z in C(0, R), (z - τ)⁻¹ • E z s) = E τ s := fun τ hτ s hs => by
    have hdiff : DifferentiableOn ℂ (E · s) (closure (ball (0 : ℂ) R)) := by
      rw [closure_ball (0 : ℂ) hR0.ne']
      exact (hx s hs).mono (closedBall_subset_ball (by linarith))
    exact hdiff.diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hτ
  have entire : ∀ τ ∈ ball (0 : ℂ) R, Differentiable ℂ fun s =>
      (2 * π * Complex.I : ℂ)⁻¹ • (∮ z in C(0, R), (z - τ)⁻¹ • E z s) := fun τ hτ => by
    have hne : ∀ θ : ℝ, circleMap 0 R θ - τ ≠ 0 := fun θ h => by
      have h1 : circleMap 0 R θ = τ := sub_eq_zero.1 h
      have h2 := norm_circleMap_zero R θ
      rw [h1, abs_of_pos hR0] at h2
      rw [mem_ball, dist_zero_right] at hτ
      linarith
    have hd' : Continuous (deriv (circleMap 0 R)) := by
      have e : deriv (circleMap 0 R) = fun θ => circleMap 0 R θ * Complex.I := funext fun θ => deriv_circleMap 0 R θ
      rw [e]
      exact (continuous_circleMap 0 R).mul continuous_const
    have hκ : Continuous fun θ : ℝ => deriv (circleMap 0 R) θ * (circleMap 0 R θ - τ)⁻¹ :=
      hd'.mul (((continuous_circleMap 0 R).sub continuous_const).inv₀ hne)
    have hc' : Continuous (Function.uncurry fun (θ : ℝ) (s : ℂ) => E (circleMap 0 R θ) s) :=
      hc.comp (((continuous_circleMap 0 R).comp continuous_fst).prodMk continuous_snd)
    have hg := fun s => hol_gen (volume.restrict (Ioc 0 (2 * π))) hc' (fun θ => hd (circleMap 0 R θ)) hκ
      (hκ.integrableOn_Icc.mono_set Ioc_subset_Icc_self) isCompact_Icc
      ((ae_restrict_mem measurableSet_Ioc).mono fun θ h _ => Ioc_subset_Icc_self h) s
    have e2 : (fun s => (2 * π * Complex.I : ℂ)⁻¹ • (∮ z in C(0, R), (z - τ)⁻¹ • E z s)) =
        fun s => (2 * π * Complex.I : ℂ)⁻¹ • ∫ θ in Ioc 0 (2 * π), deriv (circleMap 0 R) θ * (circleMap 0 R θ - τ)⁻¹ *
          E (circleMap 0 R θ) s := funext fun s => by
      rw [circ_int]
      congr 1
      exact integral_congr_ae (.of_forall fun θ => by simp only [smul_eq_mul]; ring)
    rw [e2]
    simp only [smul_eq_mul]
    exact fun s => (hg s).differentiableAt.const_mul _
  have agree : ∀ τ ∈ ball (0 : ℂ) R, (fun s => (2 * π * Complex.I : ℂ)⁻¹ • (∮ z in C(0, R), (z - τ)⁻¹ • E z s)) = E τ :=
    fun τ hτ => CyclicBaseChange.I.ComplexArchimedeanExponents.id_ent (entire τ hτ) (hd τ) (a := x) (cauchy τ hτ)
  have hps := hasFPowerSeriesOn_cauchy_integral (f := fun z => E z s) (c := 0) (R := ⟨R, hR0.le⟩)
    ((hc.comp (continuous_id.prodMk continuous_const)).continuousOn.circleIntegrable hR0.le) (by exact_mod_cast hR0)
  have hdo := hps.differentiableOn
  have hτ₁ : τ₁ ∈ ball (0 : ℂ) R := by rw [mem_ball, dist_zero_right, hR]; linarith
  have hτ₁' : τ₁ ∈ Metric.eball (0 : ℂ) (ENNReal.ofNNReal ⟨R, hR0.le⟩) := by
    have e : ENNReal.ofNNReal ⟨R, hR0.le⟩ = ENNReal.ofReal R := by rw [ENNReal.ofReal, Real.toNNReal_of_nonneg hR0.le] <;> rfl
    rw [Metric.mem_eball, edist_dist, e, ENNReal.ofReal_lt_ofReal_iff hR0]
    exact mem_ball.1 hτ₁
  have hev : (fun τ => E τ s) =ᶠ[𝓝 τ₁] fun τ => (2 * π * Complex.I : ℂ)⁻¹ • (∮ z in C(0, R), (z - τ)⁻¹ • E z s) := by
    filter_upwards [isOpen_ball.mem_nhds hτ₁] with τ hτ
    exact (congrFun (agree τ hτ) s).symm
  exact ((hdo τ₁ hτ₁').differentiableAt (Metric.isOpen_eball.mem_nhds hτ₁')).congr_of_eventuallyEq hev

theorem differentiable_coeff_family (E : ℂ → ℂ → ℂ) (hc : Continuous (Function.uncurry E)) (hd : ∀ τ, Differentiable ℂ (E τ))
    (hx : ∀ R : ℝ, ∃ x : ℝ, ∀ s : ℂ, x < s.re → DifferentiableOn ℂ (E · s) (ball 0 R)) (r : ℕ) (s₀ : ℂ) :
    Differentiable ℂ fun τ => co r s₀ (E τ) := by
  have hτ := hol_tau E hc hd hx
  have hne : (2 * π * Complex.I / r.factorial : ℂ) ≠ 0 :=
    div_ne_zero Complex.two_pi_I_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero r))
  have hne2 : ∀ θ : ℝ, circleMap s₀ 1 θ - s₀ ≠ 0 := fun θ => by
    rw [circleMap_sub_center]
    intro h
    have h2 := norm_circleMap_zero 1 θ
    rw [h] at h2
    simp at h2
  have hd' : Continuous (deriv (circleMap s₀ 1)) := by
    have e : deriv (circleMap s₀ 1) = fun θ => circleMap 0 1 θ * Complex.I := funext fun θ => deriv_circleMap s₀ 1 θ
    rw [e]
    exact (continuous_circleMap 0 1).mul continuous_const
  have hκ : Continuous fun θ : ℝ => deriv (circleMap s₀ 1) θ * (1 / (circleMap s₀ 1 θ - s₀) ^ (r + 1)) :=
    hd'.mul (continuous_const.div (((continuous_circleMap s₀ 1).sub continuous_const).pow (r + 1)) fun θ => pow_ne_zero _ (hne2 θ))
  have hc' : Continuous (Function.uncurry fun (θ : ℝ) (τ : ℂ) => E τ (circleMap s₀ 1 θ)) :=
    hc.comp (continuous_snd.prodMk ((continuous_circleMap s₀ 1).comp continuous_fst))
  have hg := fun τ => hol_gen (volume.restrict (Ioc 0 (2 * π))) hc' (fun θ => hτ (circleMap s₀ 1 θ)) hκ
    (hκ.integrableOn_Icc.mono_set Ioc_subset_Icc_self) isCompact_Icc
    ((ae_restrict_mem measurableSet_Ioc).mono fun θ h _ => Ioc_subset_Icc_self h) τ
  have e2 : (fun τ => co r s₀ (E τ)) = fun τ => (2 * π * Complex.I / r.factorial : ℂ)⁻¹ •
      ∫ θ in Ioc 0 (2 * π), deriv (circleMap s₀ 1) θ * (1 / (circleMap s₀ 1 θ - s₀) ^ (r + 1)) * E τ (circleMap s₀ 1 θ) :=
    funext fun τ => by
      have h := (hd τ).differentiableOn.circleIntegral_one_div_sub_center_pow_smul (c := s₀) one_pos r
      rw [circ_int] at h
      have h' : ∫ θ in Ioc 0 (2 * π), deriv (circleMap s₀ 1) θ * (1 / (circleMap s₀ 1 θ - s₀) ^ (r + 1)) * E τ (circleMap s₀ 1 θ) =
          (2 * π * Complex.I / r.factorial : ℂ) • iteratedDeriv r (E τ) s₀ := by
        rw [← h]
        exact integral_congr_ae (.of_forall fun θ => by simp only [smul_eq_mul]; ring)
      rw [h', smul_smul, inv_mul_cancel₀ hne, one_smul]
      rfl
  rw [e2]
  simp only [smul_eq_mul]
  exact fun τ => (hg τ).differentiableAt.const_mul _

theorem at2 : EntireFamilyProperties := by
  refine ⟨fun Y _ E hc hd => ⟨fun r s₀ => co_cont hc hd r s₀, fun ν _ _ κ hκ hs => ?_⟩,
    fun E hc hd hx r s₀ => differentiable_coeff_family E hc hd hx r s₀, fun Y _ _ _ ν _ _ lam y₀ hl h0 => bump ν lam y₀ hl h0⟩
  have hi : Integrable κ ν := hκ.integrable_of_hasCompactSupport hs
  have hs' : ∀ᵐ y ∂ν, κ y ≠ 0 → y ∈ tsupport κ := .of_forall fun y hy => subset_tsupport κ hy
  exact ⟨(int_co ν hκ hi hs hs' 0 E hc hd).1, fun r s₀ => (int_co ν hκ hi hs hs' r E hc hd).2 s₀⟩
end EntireFamilies
theorem at1 : EntireOrderProperties := EntireFamilies.at1
theorem at2 : EntireFamilyProperties := EntireFamilies.at2
end FontaineMazurTheory.Z
