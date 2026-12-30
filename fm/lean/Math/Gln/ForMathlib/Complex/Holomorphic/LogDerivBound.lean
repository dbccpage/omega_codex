import Gln.ForMathlib.Compatibility02.Lemmas
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.ForMathlib.Compatibility02.LemmasPart02
later_mathlib

open Metric

theorem Meromorphic.exists_differentiable {f : ℂ → ℂ} (hf : Meromorphic f)
    (nonneg : ∀ ρ, 0 ≤ meromorphicOrderAt f ρ) :
    ∃ g, Differentiable ℂ g ∧ ∀ s, AnalyticAt ℂ f s → g s = f s := by
  refine ⟨toMeromorphicNFOn f .univ, fun ρ => AnalyticAt.differentiableAt ?_, fun s analytic => ?_⟩
  · rw [← (meromorphicNFOn_toMeromorphicNFOn f _ (Set.mem_univ ρ)).meromorphicOrderAt_nonneg_iff_analyticAt,
      meromorphicOrderAt_toMeromorphicNFOn hf.meromorphicOn (Set.mem_univ ρ)]
    exact nonneg ρ
  · rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hf.meromorphicOn (Set.mem_univ s),
      toMeromorphicNFAt_eq_self.2 analytic.meromorphicNFAt]

open Filter Topology in
theorem MeromorphicOn.eq_of_eqOn_one_lt_re {f g : ℂ → ℂ} {U : Set ℂ} (hf : MeromorphicOn f U)
    (hg : MeromorphicOn g U) (hU : IsPreconnected U) (mem : 2 ∈ U)
    (eq : ∀ s : ℂ, 1 < s.re → f s = g s) {ρ : ℂ} (hρ : ρ ∈ U) (left : AnalyticAt ℂ f ρ)
    (right : AnalyticAt ℂ g ρ) : f ρ = g ρ := by
  have near : f =ᶠ[𝓝 2] g :=
    (Complex.continuous_re.continuousAt.eventually_const_lt (by simp)).mono eq
  have top : meromorphicOrderAt (f - g) ρ = ⊤ :=
    (hf.sub hg).meromorphicOrderAt_eq_top_of_isPreconnected hU mem hρ
      (meromorphicOrderAt_eq_top_iff.2 (mem_nhdsWithin_of_mem_nhds (eventuallyEq_iff_sub.1 near)))
  simpa [top, sub_eq_zero] using
    (left.sub right).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff

open Filter Topology in
theorem isBigO_mul_logDeriv_sub_div {K f : ℂ → ℂ} {ρ : ℂ} {n : ℤ} (hK : AnalyticAt ℂ K ρ)
    (hf : MeromorphicAt f ρ) (order : meromorphicOrderAt f ρ = n) :
    (fun s => (K * logDeriv f) s - K ρ * n / (s - ρ)) =O[𝓝[≠] ρ] fun _ => (1 : ℝ) := by
  obtain ⟨g, hg, ne, eq : f =ᶠ[𝓝[≠] ρ] fun s => (s - ρ) ^ n * g s⟩ :=
    (meromorphicOrderAt_eq_int_iff hf).1 order
  have bounded : (fun s => K s * logDeriv g s + n * slope K ρ s) =O[𝓝[≠] ρ] fun _ => (1 : ℝ) :=
    ((hK.mul (hg.deriv.div hg ne)).continuousAt.continuousWithinAt.tendsto.add
      (hK.differentiableAt.hasDerivAt.tendsto_slope.const_mul _)).isBigO_one ℝ
  refine bounded.congr' ?_ .rfl
  filter_upwards [logDeriv_congr_nhdsNE eq, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (hg.eventually_analyticAt.and (hg.continuousAt.eventually_ne ne))] with s eq hs ⟨analytic, ne⟩
  have apart : s - ρ ≠ 0 := sub_ne_zero.2 hs
  have power : logDeriv (fun s => (s - ρ) ^ n) s = n / (s - ρ) := by
    rw [logDeriv_fun_zpow (by fun_prop)]
    simp [logDeriv_apply, div_eq_mul_inv]
  rw [Pi.mul_apply, eq, CompatibilityTheory.logDeriv_mul (f := fun s => (s - ρ) ^ n) s (zpow_ne_zero n apart) ne
    (by fun_prop (disch := exact .inl apart)) analytic.differentiableAt, power, slope_def_field]
  ring

open Filter Topology in
theorem ContinuousAt.eq_zero_of_sub_div {F : ℂ → ℂ} {ρ c : ℂ} (hF : ContinuousAt F ρ)
    (residue : (fun s => F s - c / (s - ρ)) =O[𝓝[≠] ρ] fun _ => (1 : ℝ)) : c = 0 := by
  have pole : (fun s => c / (s - ρ)) =O[𝓝[≠] ρ] fun _ => (1 : ℝ) := by
    simpa using (hF.continuousWithinAt.isBigO_one ℝ).sub residue
  have small : (· - ρ) =o[𝓝[≠] ρ] fun _ => (1 : ℝ) :=
    (Asymptotics.isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 nhdsWithin_le_nhds)
  refine Asymptotics.isLittleO_const_const_iff.1 ((pole.mul_isLittleO small).congr' ?_ .rfl)
  filter_upwards [self_mem_nhdsWithin] with s hs using div_mul_cancel₀ c (sub_ne_zero.2 hs)

theorem DifferentiableOn.exists_exp_eq_of_convex {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {s : Set E} (hf : DifferentiableOn ℂ f s) (isOpen : IsOpen s) (convex : Convex ℝ s)
    (ne : ∀ z ∈ s, f z ≠ 0) :
    ∃ g : E → ℂ, DifferentiableOn ℂ g s ∧ Set.EqOn (Complex.exp ∘ g) f s := by
  obtain rfl | nonempty := s.eq_empty_or_nonempty
  · exact ⟨0, differentiableOn_empty, Set.eqOn_empty _ _⟩
  have := convex.contractibleSpace nonempty
  obtain ⟨g, continuous, eq⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    (inferInstanceAs (SimplyConnectedSpace s)) isOpen hf.continuousOn fun ⟨z, hz, zero⟩ =>
      ne z hz zero
  refine ⟨g, fun z hz => ?_, eq⟩
  have mem := isOpen.mem_nhds hz
  have derivative : HasFDerivAt g (.toSpanSingleton ℂ (g z).exp⁻¹ ∘L fderiv ℂ f z) z :=
    (Complex.hasDerivAt_exp (g z)).hasFDerivAt.of_comp_of_leftInverse (continuous.continuousAt mem)
      (hf.hasFDerivAt mem) (eq.eventuallyEq_of_mem mem) fun _ ↦ by simp
  exact derivative.differentiableAt.differentiableWithinAt

namespace Complex

theorem norm_iteratedDeriv_logDeriv_le {g : ℂ → ℂ} {c : ℂ} {r R C : ℝ} (hC : 1 < C)
    (hg : DifferentiableOn ℂ g (ball c R)) (ne_zero : ∀ w ∈ ball c R, g w ≠ 0)
    (norm_le : ∀ w ∈ ball c R, ‖g w‖ ≤ C * ‖g c‖) (pos : 0 < r) (hr : r < R) (k : ℕ) :
    ‖iteratedDeriv k (logDeriv g) c‖ ≤
      (k + 1).factorial * (2 * r / (R - r) * Real.log C) / r ^ (k + 1) := by
  obtain ⟨l, hl, exp_eq⟩ := hg.exists_exp_eq_of_convex isOpen_ball (convex_ball c R) ne_zero
  have centre : c ∈ ball c R := mem_ball_self (pos.trans hr)
  have shift : Set.MapsTo (c + ·) (ball 0 R) (ball c R) := fun w hw ↦ by simpa using hw
  have re_le (w) (hw : w ∈ ball c R) : (l w - l c).re ≤ Real.log C := by
    rw [Real.le_log_iff_exp_le (one_pos.trans hC), ← norm_exp, exp_sub, norm_div,
      div_le_iff₀ (by simp)]
    simpa [← exp_eq hw, ← exp_eq centre] using norm_le w hw
  have near (w) (hw : w ∈ sphere c r) : ‖l w - l c‖ ≤ 2 * r / (R - r) * Real.log C := by
    rw [mem_sphere_iff_norm] at hw
    calc _ ≤ 2 * Real.log C * r / (R - r) := by
          simpa [hw] using borelCaratheodory_zero (f := fun w ↦ l (c + w) - l c) (z := w - c)
            (Real.log_pos hC) ((hl.comp (by fun_prop) shift).sub_const _)
            (fun w hw ↦ re_le _ (shift hw)) (pos.trans hr) (by simpa [hw]) (by simp)
      _ = _ := by ring
  have derivative : logDeriv g =ᶠ[nhds c] deriv (l · - l c) := by
    filter_upwards [isOpen_ball.mem_nhds centre] with z hz
    have nhds := isOpen_ball.mem_nhds hz
    rw [logDeriv_apply, ← (exp_eq.eventuallyEq_of_mem nhds).deriv_eq, ← exp_eq hz]
    simp [Function.comp_def, hl.differentiableAt nhds]
  rw [derivative.iteratedDeriv_eq, ← iteratedDeriv_succ']
  exact norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le _ pos
    ((hl.sub_const _).diffContOnCl_ball (closedBall_subset_ball hr)) near

end Complex
