import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.BorelJacquet.Basic
open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology Matrix.Norms.Operator Classical GeneralLinearForms.MultOne
noncomputable section
namespace GeneralLinearForms.BorelJacquet
open GeneralLinearForms.MultOne (IsInvariant CuspRep)
open GeneralLinearForms.Spectrum (IsUnitary Central IsCell Reps m1 sc IsContinuousCompactSupport₄ rightConvolution₆ IsSubrep space)
open GeneralLinearForms.RankinSelbergDefinitions (AdelicBoundedContinuous IsCuspidalFunction₂ Lev Near AdeleTopologyProperties IsSmoothVector₃ gv lnd jE glInfiniteComponent)
open GeneralLinearForms.ConverseTheoremPreliminaries (cv)
open GeneralLinearForms.GodementJacquet (HasModerateGrowthOfOrder IsRapidlyDecreasingOnBands)
open GeneralLinearForms.KernelsHeckeCharacters (Ker)
open GeneralLinearForms.Main.Top
attribute [local instance 100] LieRing.ofAssociativeRing
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {η : (Ad k)ˣ →* ℂ} {r : ℕ} {e : Fin r → Lie k n} {μ : Measure (G k n ⧸ RationalTimesCentre k n)}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {U : G k n →* H ≃ₗᵢ[ℂ] H} {J : (G k n → ℂ) →ₗ[ℂ] H}

namespace ApproximateIdentities
open GeneralLinearForms.MultOne (chi chi_cont chi_ne chi_mul chi_norm)

theorem near {Γ : Type} [Monoid Γ] [TopologicalSpace Γ] [ContinuousMul Γ] {F : ℕ → Γ → ℂ} {χ : Γ → ℂ} (cχ : Continuous χ) {g : Γ} {c : ℂ}
    (h : Tendsto (fun p : ℕ × Γ => F p.1 p.2) (atTop ×ˢ 𝓝 g) (𝓝 c)) :
    Tendsto (fun q : (ℕ × Γ) × Γ => F q.1.1 (q.1.2 * q.2) - χ q.2 * c) ((atTop ×ˢ 𝓝 g) ×ˢ 𝓝 1) (𝓝 (c - χ 1 * c)) := by
  have a : Tendsto (fun q : (ℕ × Γ) × Γ => q.1.2 * q.2) ((atTop ×ˢ 𝓝 g) ×ˢ 𝓝 1) (𝓝 (g * 1)) := (tendsto_snd.comp tendsto_fst).mul tendsto_snd
  rw [mul_one] at a
  exact (h.comp ((tendsto_fst.comp tendsto_fst).prodMk a)).sub (((cχ.tendsto 1).comp tendsto_snd).mul_const c)
theorem diag {Γ : Type} [TopologicalSpace Γ] {F : ℕ → Γ → ℂ} {f : Γ → ℂ}
    (h : ∀ g, Tendsto (fun p : ℕ × Γ => F p.1 p.2) (atTop ×ˢ 𝓝 g) (𝓝 (f g))) : Tendsto F atTop (𝓝 f) :=
  tendsto_pi_nhds.2 fun g => (h g).comp (tendsto_id.prodMk tendsto_const_nhds)

theorem step {β F : ℕ → G k n → ℂ} {χ : G k n → ℂ} (cχ : Continuous χ) (χ1 : χ 1 = 1) (hβ : ∀ i, IsContinuousCompactSupport₄ (β i) ∧ ∫ y, ‖β i y‖ ∂Measure.haar = 1)
    (e : ∀ i y, β i y * χ y = ‖β i y‖) (s : ∀ N ∈ 𝓝 (1 : G k n), ∀ᶠ i in atTop, Function.support (β i) ⊆ N) (cF : ∀ i, Continuous (F i)) {g : G k n} {c : ℂ}
    (h : Tendsto (fun p : ℕ × G k n => F p.1 p.2) (atTop ×ˢ 𝓝 g) (𝓝 c)) : Tendsto (fun p : ℕ × G k n => rightConvolution₆ (β p.1) (F p.1) p.2) (atTop ×ˢ 𝓝 g) (𝓝 c) := by
  have t := near cχ h
  rw [χ1, one_mul, sub_self] at t
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e0 => ?_
  obtain ⟨pa, ha, pb, hb, hh⟩ := eventually_prod_iff.1 (Metric.nhds_basis_closedBall.tendsto_right_iff.1 t ε e0)
  filter_upwards [ha, tendsto_fst.eventually (s _ hb)] with p h1 h2
  have i := (hβ p.1).1.1.integrable_of_hasCompactSupport (μ := Measure.haar) (hβ p.1).1.2
  have := Proofs₂.GlobalArchimedeanVectors_cjC.bd i (fun y => F p.1 (p.2 * y) - χ y * c) ε fun y hy => mem_closedBall_zero_iff.1 (hh h1 (h2 hy))
  simp only [mul_sub, ← mul_assoc, e] at this
  rw [integral_sub (g := fun y => (‖β p.1 y‖ : ℂ) * c) (integrable_convolution_integrand₃ (hβ p.1).1 (cF _) _) (i.norm.ofReal.mul_const c), integral_mul_const, integral_complex_ofReal, (hβ p.1).2] at this
  simpa [dist_eq_norm, rightConvolution₆] using this

theorem nrm (u : ℝ) {α : G k n → ℝ} (h : ∀ y, 0 ≤ α y) (y : G k n) : twistedNormalizedKernel u α y * (chi u y)⁻¹ = ‖twistedNormalizedKernel u α y‖ := by
  change α y * chi u y / _ * _ = (‖α y * chi u y / _‖ : ℝ)
  rw [norm_div, norm_mul, chi_norm, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (h y), Real.norm_of_nonneg (integral_nonneg h), div_mul_eq_mul_div,
    mul_inv_cancel_right₀ (chi_ne u y), mul_one, Complex.ofReal_div]
theorem chi_one (u : ℝ) : chi u (1 : G k n) = 1 := mul_left_cancel₀ (chi_ne u 1) (by rw [← chi_mul, mul_one, mul_one])
theorem cont {β f : G k n → ℂ} (h : IsContinuousCompactSupport₄ β) (c : Continuous f) : Continuous (rightConvolution₆ β f) := by
  refine (continuous_parametric_integral_of_continuous (μ := Measure.haar) (f := fun g y => β y * f (g * y))
    ((h.1.comp continuous_snd).mul (c.comp continuous_mul)) h.2).congr fun g => setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
  rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
end ApproximateIdentities

theorem approximateIdentityExists_of_goodKernels (hn : 0 < n) (h7 : InvariantSmoothingKernelsSmallSupport k n) (h9 : St_good n η) :
    ApproximateIdentityExists n η := by
  obtain ⟨u, hu⟩ := h9
  obtain ⟨N, hN⟩ := (𝓝 (1 : G k n)).exists_antitone_basis
  choose α hα sα using fun i => h7 (N i) (hN.mem i)
  have s : ∀ V ∈ 𝓝 (1 : G k n), ∀ᶠ i in atTop, Function.support (twistedNormalizedKernel u (α i)) ⊆ V := fun V hV =>
    (hN.eventually_subset hV).mono fun i hi y hy => hi (sα i fun h => hy (by simp [twistedNormalizedKernel, h]))
  refine ⟨fun i => twistedNormalizedKernel u (α i), fun i => hu _ (hα i), s, fun f cf => ?_⟩
  have st := fun F g c => ApproximateIdentities.step (F := F) (g := g) (c := c) ((MultOne.chi_cont u).inv₀ (MultOne.chi_ne u)) (by rw [Pi.inv_apply, ApproximateIdentities.chi_one, inv_one]) (fun i => (hu _ (hα i)).cc)
    (fun i => ApproximateIdentities.nrm u (hα i).1.choose_spec.pos.2) s
  have a := fun g => st (fun _ => f) g _ (fun _ => cf) ((cf.tendsto g).comp tendsto_snd)
  have c : ∀ i, Continuous (rightConvolution₆ (twistedNormalizedKernel u (α i)) f) := fun i => ApproximateIdentities.cont (hu _ (hα i)).cc.1 cf
  exact ⟨ApproximateIdentities.diag a, ApproximateIdentities.diag fun g => st _ g _ c (a g)⟩
end GeneralLinearForms.BorelJacquet
