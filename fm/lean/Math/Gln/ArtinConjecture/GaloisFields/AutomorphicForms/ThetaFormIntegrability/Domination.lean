import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaFormIntegrability.Measurability
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Metric Filter
open scoped Classical ComplexOrder ContDiff ENNReal Topology
noncomputable section
namespace ArtinGaloisProofs.OmegaIntegrability
open ArtinGalois.Z ArtinGalois.QuotientStokesForms ArtinGaloisProofs.StabilizerFiniteness ArtinGaloisProofs.ThetaIntegralHolomorphy
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

lemma mv_meas (g : GL (Fin N) K) : Measurable (mv X g) := by
  refine Measurable.prodMk ?_ ?_
  · exact (actLinearMap₃ X g).toContinuousLinearMap.continuous.measurable.comp measurable_fst
  · exact measurable_from_top.comp measurable_snd

theorem dom (hD : ArtinGalois.OmegaClosedThetaDecay.ThD) (hP : PullbackHasSum) (hL : QuotientUnfoldingLintegral)
    {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
    (hPol : X.IsPol P) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) {η : X.ValuedDifferentialForm X.q}
    (hη : X.Closed false η) (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin X.q → X.H) {D : Set X.Z} (hDD : X.IsStrictFundamentalDomain D)
    {x₀ : X.H} (hx₀ : x₀ ∈ X.cone) (k : ℕ) :
    ∃ b : X.Z → ℝ, Integrable b (X.μ.restrict D) ∧ ∀ᶠ x in 𝓝 x₀, ∀ᵐ z ∂(X.μ.restrict D),
      ‖iteratedFDeriv ℝ k (fun x => omI X φ η x a v z) x‖ ≤ b z := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (cone_open X) x₀ hx₀
  have hcb : closedBall x₀ (ε / 2) ⊆ X.cone := (closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨C, A, hC, hCc, hcpt⟩ := hη.cpt
  obtain ⟨c', hc'⟩ := pb X hD hP hPol hφ hη a v hC hCc A hcb k
  set Rr : ℝ := (Module.finrank ℝ X.H : ℝ) + 1 with hRr
  set E : Set X.Z := ConeAsCompactUnion X C ×ˢ ClassesOfFinset X A with hE
  have hEm : MeasurableSet E := (Sc_meas X hC).prod (finite_Qs X A).countable.measurableSet
  set b0 : X.Z → ℝ := E.indicator fun z => max c' 0 * (1 + ‖z.1‖) ^ (-Rr) with hb0
  have hb0m : Measurable b0 :=
    (Measurable.mul measurable_const ((measurable_const.add measurable_fst.norm).pow_const _)).indicator hEm
  set F : X.Z → ℝ≥0∞ := fun z => ENNReal.ofReal (b0 z) with hF
  have hFm : Measurable F := ENNReal.measurable_ofReal.comp hb0m
  set S : X.Z → ℝ≥0∞ := fun z => ∑' g : GL (Fin N) K, NormDetJacobianFactor g * F (mv X g z) with hS
  have hSm : Measurable S := Measurable.ennreal_tsum fun g => measurable_const.mul (hFm.comp (mv_meas X g))
  have hSfin : ∫⁻ z in D, S z ∂X.μ ≠ (⊤ : ℝ≥0∞) := by
    rw [hS, ← quo' X hL hDD F hFm]
    refine ne_top_of_le_ne_top (fin_E X C A (Rr := Rr) (by rw [hRr]; linarith) (max c' 0)).ne ?_
    calc ∫⁻ z in {z : X.Z | z.1 ∈ X.cone}, F z ∂X.μ ≤ ∫⁻ z, F z ∂X.μ := setLIntegral_le_lintegral _ _
      _ = ∫⁻ z, E.indicator (fun z => ENNReal.ofReal (max c' 0 * (1 + ‖z.1‖) ^ (-Rr))) z ∂X.μ := by
          refine lintegral_congr fun z => ?_
          by_cases h : z ∈ E <;> simp [hF, hb0, h]
      _ = _ := lintegral_indicator hEm _
  refine ⟨fun z => (S z).toReal, integrable_toReal_of_lintegral_ne_top hSm.aemeasurable hSfin, ?_⟩
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by linarith : (0 : ℝ) < ε / 2))] with x hx
  have hxc : x ∈ X.cone := hcb (ball_subset_closedBall hx)
  filter_upwards [ae_restrict_mem hDD.1, ae_lt_top hSm hSfin] with z hzD hzS
  have hz : z.1 ∈ X.cone := hDD.2.1 z hzD
  by_cases h0 : η z.1 z.2.out = 0
  · have e : (fun x => omI X φ η x a v z) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(cone_open X).mem_nhds hxc] with y hy
      exact omI_zero X hP hPol hφ η a v z hz h0 hy
    rw [(e.iteratedFDeriv ℝ k).eq_of_nhds]
    simp
  · obtain ⟨g, hg⟩ := to_E X hcpt z hz h0
    have hgz : (mv X g z).1 ∈ X.cone := act_cone X g hz
    have e : (fun x => omI X φ η x a v z) =ᶠ[𝓝 x]
        fun y => (LinearMap.det (actLinearMap₃ X g) : ℝ) • omI X φ η y a v (mv X g z) := by
      filter_upwards [(cone_open X).mem_nhds hxc] with y hy
      exact (omI_inv X hP hPol hφ hη a v hy g z hz).trans (Complex.coe_smul _ _)
    rw [(e.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_const_smul_apply'
      (((contDiffOn_omI X hD hP hPol hφ η a v _ hgz).contDiffAt ((cone_open X).mem_nhds hxc)).of_le
        (by exact_mod_cast le_top))]
    refine (norm_smul_le (LinearMap.det (actLinearMap₃ X g) : ℝ)
      (iteratedFDeriv ℝ k (fun y => omI X φ η y a v (mv X g z)) x)).trans ?_
    rw [Real.norm_eq_abs]
    have hb := hc' x hx (mv X g z) hg
    have hJ : (NormDetJacobianFactor g).toReal = |LinearMap.det (actLinearMap₃ X g)| := by
      rw [Jg_eq_ofReal_abs_det X hL hDD g, ENNReal.toReal_ofReal (abs_nonneg _)]
    have hb0v : b0 (mv X g z) = max c' 0 * (1 + ‖(mv X g z).1‖) ^ (-Rr) := by
      rw [hb0, Set.indicator_of_mem (show mv X g z ∈ E from hg)]
    have hpos : 0 ≤ (1 + ‖(mv X g z).1‖) ^ (-Rr) := Real.rpow_nonneg (by positivity) _
    calc |LinearMap.det (actLinearMap₃ X g)| * ‖iteratedFDeriv ℝ k (fun y => omI X φ η y a v (mv X g z)) x‖
        ≤ |LinearMap.det (actLinearMap₃ X g)| * b0 (mv X g z) := by
          gcongr
          rw [hb0v]
          exact hb.trans (by gcongr; exact le_max_left _ _)
      _ = (NormDetJacobianFactor g * F (mv X g z)).toReal := by
          rw [ENNReal.toReal_mul, hJ, hF, ENNReal.toReal_ofReal]
          rw [hb0v]; exact mul_nonneg (le_max_right _ _) hpos
      _ ≤ (S z).toReal := ENNReal.toReal_mono hzS.ne (ENNReal.le_tsum (f := fun g => NormDetJacobianFactor g * F (mv X g z)) g)

end ArtinGaloisProofs.OmegaIntegrability
