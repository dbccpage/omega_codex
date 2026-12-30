import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.SpectralFibres.AssemblyKey
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Adeles.Unimodularity.GeneralLinear
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.EigenfunctionModule.ConvolutionEigenfunction
import Gln.ArtinConjecture.GaloisFields.Parts.Part01Key05
import Gln.ArtinConjecture.GaloisFields.Parts.Part01Key06
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConvolutionKernel.LatticePointCounting
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Filter Topology Set Complex
open scoped Classical Pointwise ENNReal
noncomputable section
namespace ArtinGaloisProofs.SmoothingAdjointKey
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus ArtinGalois.AutomorphicHeckeAnalysis.Kx

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem rationalPoints_countable : Countable (RationalGeneralLinear k r) := (MonoidHom.rangeRestrict_surjective _).countable

theorem fd_shift (Z : Fix k r) (c : RamanujanSelberg.G k r) : IsFundamentalDomain (RationalGeneralLinear k r) ((fun x => x * c) ⁻¹' Z.D) Z.μ := by
  haveI := Z.h
  haveI : Z.μ.IsMulRightInvariant := ArtinGaloisProofs.a12_unimod.g_right Z.μ
  exact Z.fd.preimage_of_equiv (measurePreserving_mul_right Z.μ c).quasiMeasurePreserving (e := id)
    Function.bijective_id fun γ g => mul_assoc _ _ _

theorem int_shift (Z : Fix k r) (ψ : RamanujanSelberg.G k r → ℂ) (hψ : ∀ (a : RationalGeneralLinear k r) x, ψ (a.1 * x) = ψ x) (h : RamanujanSelberg.G k r) :
    ∫ x in Z.D, ψ (x * h) ∂Z.μ = ∫ x in Z.D, ψ x ∂Z.μ := by
  haveI := Z.h
  haveI : Z.μ.IsMulRightInvariant := ArtinGaloisProofs.a12_unimod.g_right Z.μ
  haveI := rationalPoints_countable (k := k) (r := r)
  obtain ⟨i1, i2⟩ := ArtinGaloisProofs.AutomorphicKernelBound.smul_inst (Γ := RationalGeneralLinear k r) (μ := Z.μ)
  have e := (measurePreserving_mul_right Z.μ h⁻¹).setIntegral_preimage_emb
    (MeasurableEquiv.mulRight h⁻¹).measurableEmbedding (fun y => ψ (y * h)) Z.D
  simp only [inv_mul_cancel_right] at e
  rw [← e]
  exact (fd_shift Z h⁻¹).setIntegral_eq Z.fd fun γ x => hψ γ x

theorem lint_shift (Z : Fix k r) (ψ : RamanujanSelberg.G k r → ℝ≥0∞) (hψ : ∀ (a : RationalGeneralLinear k r) x, ψ (a.1 * x) = ψ x) (h : RamanujanSelberg.G k r) :
    ∫⁻ x in Z.D, ψ (x * h) ∂Z.μ = ∫⁻ x in Z.D, ψ x ∂Z.μ := by
  haveI := Z.h
  haveI : Z.μ.IsMulRightInvariant := ArtinGaloisProofs.a12_unimod.g_right Z.μ
  haveI := rationalPoints_countable (k := k) (r := r)
  obtain ⟨i1, i2⟩ := ArtinGaloisProofs.AutomorphicKernelBound.smul_inst (Γ := RationalGeneralLinear k r) (μ := Z.μ)
  have e := (measurePreserving_mul_right Z.μ h⁻¹).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.mulRight h⁻¹).measurableEmbedding (fun y => ψ (y * h)) Z.D
  simp only [inv_mul_cancel_right] at e
  rw [← e]
  exact (fd_shift Z h⁻¹).setLIntegral_eq Z.fd ψ fun γ x => hψ γ x

set_option synthInstance.maxHeartbeats 200000 in
theorem testFunction_adjoint [IsTotallyComplex k] (Sg : Finset (RamanujanSelberg.Pl k)) (β : RamanujanSelberg.G k r → ℂ) (hT : IsAdelicTestFunction₂ Sg β) :
    IsAdelicTestFunction₂ Sg (fun g => star (β g⁻¹)) := by
  haveI := ArtinGaloisProofs.a12_unimod.lcG (k := k) (r := r)
  haveI := ArtinGaloisProofs.a12_unimod.scG (k := k) (r := r)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (ArtinGaloisProofs.BoundedMeasurableKey.smo_iff_aSmo _).2 (ArtinGaloisProofs.BoundedMeasurableKey.isSmoothAlongFlows_star ((ArtinGaloisProofs.BoundedMeasurableKey.smo_iff_aSmo _).1 hT.2.1))
  · have := (ArtinGaloisProofs.BoundedMeasurableKey.smo_iff_aSmo _).2 (ArtinGaloisProofs.BoundedMeasurableKey.isSmoothAlongFlows_star ((ArtinGaloisProofs.BoundedMeasurableKey.smo_iff_aSmo _).1 hT.1))
    simpa only [inv_inv] using this
  · exact (hT.2.2.1.comp_homeomorph (Homeomorph.inv _)).comp_left (star_zero _)
  · obtain ⟨L, hL, h1, h2⟩ := hT.2.2.2.1
    refine ⟨L, hL, fun u hu1 hu2 g => ?_, fun u hu1 hu2 g => ?_⟩
    · exact congrArg star (h2 u hu1 hu2 g)
    · show star (β (g * u)⁻¹⁻¹) = star (β g⁻¹⁻¹)
      rw [inv_inv, inv_inv, h1 u hu1 hu2 g]
  · intro v hv
    obtain ⟨hs, hr⟩ := hT.2.2.2.2 v hv
    refine ⟨fun g hg => ?_, fun x hx g => ?_⟩
    · have hb : β g⁻¹ ≠ 0 := fun h => hg (by simp [h])
      have h3 := hs _ hb
      rw [map_inv] at h3
      exact (Subgroup.inv_mem_iff _).1 h3
    · show star (β (g * RamanujanSelberg.finitePlaceEmbedding v x)⁻¹) = star (β g⁻¹)
      rw [mul_inv_rev, ← map_inv, ArtinGaloisProofs.EigenfunctionModule₂.beta_left Sg β hT v hv _ ((RamanujanSelberg.KO v r).inv_mem hx)]

theorem lint_sq_lt (Z : Fix k r) {f : RamanujanSelberg.G k r → ℂ} (hf : MemLp f 2 (Z.μ.restrict Z.D)) :
    ∫⁻ x in Z.D, ‖f x‖ₑ ^ 2 ∂Z.μ < ∞ := by
  have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := 2) (by norm_num) (by norm_num) hf.eLpNorm_lt_top
  simpa [ENNReal.rpow_two] using this

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem int_prod [IsTotallyComplex k] (Z : Fix k r) (a b γ : RamanujanSelberg.G k r → ℂ) (ha : Continuous a) (hb : Continuous b)
    (hbi : ∀ (c : RationalGeneralLinear k r) x, b (c.1 * x) = b x) (ha2 : MemLp a 2 (Z.μ.restrict Z.D)) (hb2 : MemLp b 2 (Z.μ.restrict Z.D))
    (hγ : Continuous γ) (hγs : HasCompactSupport γ) :
    Integrable (fun p : RamanujanSelberg.G k r × RamanujanSelberg.G k r => a p.1 * (γ p.2 * b (p.1 * p.2))) ((Z.μ.restrict Z.D).prod Z.μ) := by
  haveI := Z.h
  haveI := ArtinGaloisProofs.a12_unimod.lcG (k := k) (r := r)
  haveI := ArtinGaloisProofs.a12_unimod.scG (k := k) (r := r)
  have hc : Continuous fun p : RamanujanSelberg.G k r × RamanujanSelberg.G k r => a p.1 * (γ p.2 * b (p.1 * p.2)) := by fun_prop
  refine ⟨hc.aestronglyMeasurable, ?_⟩
  show ∫⁻ p, ‖a p.1 * (γ p.2 * b (p.1 * p.2))‖ₑ ∂((Z.μ.restrict Z.D).prod Z.μ) < ∞
  rw [lintegral_prod_symm _ hc.enorm.aemeasurable]
  have hA := lint_sq_lt Z ha2
  have hB := lint_sq_lt Z hb2
  have hG : ∫⁻ h, ‖γ h‖ₑ ∂Z.μ < ∞ := (hγ.integrable_of_hasCompactSupport hγs).2
  calc ∫⁻ h, ∫⁻ g in Z.D, ‖a g * (γ h * b (g * h))‖ₑ ∂Z.μ ∂Z.μ
      ≤ ∫⁻ h, ‖γ h‖ₑ * ((∫⁻ g in Z.D, ‖a g‖ₑ ^ 2 ∂Z.μ) + ∫⁻ g in Z.D, ‖b g‖ₑ ^ 2 ∂Z.μ) ∂Z.μ := by
        refine lintegral_mono fun h => ?_
        rw [← lint_shift Z (fun x => ‖b x‖ₑ ^ 2) (fun c x => by simp only [hbi]) h, ← lintegral_add_left
          (ha.enorm.measurable.pow_const 2), ← lintegral_const_mul' _ _ enorm_ne_top]
        refine lintegral_mono fun g => ?_
        rw [enorm_mul, enorm_mul, mul_left_comm]
        gcongr
        exact ArtinGaloisProofs.AutomorphicKernelBound.mul_le_sq_add_sq_ennreal _ _
    _ = (∫⁻ h, ‖γ h‖ₑ ∂Z.μ) * ((∫⁻ g in Z.D, ‖a g‖ₑ ^ 2 ∂Z.μ) + ∫⁻ g in Z.D, ‖b g‖ₑ ^ 2 ∂Z.μ) :=
        lintegral_mul_const' _ _ (ENNReal.add_lt_top.2 ⟨hA, hB⟩).ne
    _ < ∞ := ENNReal.mul_lt_top hG (ENNReal.add_lt_top.2 ⟨hA, hB⟩)

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem adj_gen [IsTotallyComplex k] (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) (β : RamanujanSelberg.G k r → ℂ) (hβ : IsAdelicTestFunction₂ Sg β)
    (u u' : RamanujanSelberg.G k r → ℂ) (hu : Z.L2 Sg u) (hu' : Z.L2 Sg u') :
    ∫ g in Z.D, star (Z.R (fun g => star (β g⁻¹)) u g) * u' g ∂Z.μ = ∫ g in Z.D, star (u g) * Z.R β u' g ∂Z.μ := by
  haveI := Z.h
  haveI : Z.μ.IsInvInvariant := ArtinGaloisProofs.a12_unimod.g_inv Z.μ
  haveI := ArtinGaloisProofs.a12_unimod.lcG (k := k) (r := r)
  haveI := ArtinGaloisProofs.a12_unimod.scG (k := k) (r := r)
  haveI : SigmaFinite Z.μ := inferInstance
  have hβc : Continuous β := (hβ.1 []).1
  have hβs : HasCompactSupport β := hβ.2.2.1
  have hβic : Continuous fun h : RamanujanSelberg.G k r => β h⁻¹ := hβc.comp continuous_inv
  have hβis : HasCompactSupport fun h : RamanujanSelberg.G k r => β h⁻¹ := hβs.comp_homeomorph (Homeomorph.inv _)
  have hsu : Continuous fun x => star (u x) := hu.1.star
  have hsu2 : MemLp (fun x => star (u x)) 2 (Z.μ.restrict Z.D) := hu.2.2.2.star
  have hsui : ∀ (c : RationalGeneralLinear k r) x, star (u (c.1 * x)) = star (u x) := fun c x => by rw [hu.2.1]
  have hL : ∀ g, star (Z.R (fun g => star (β g⁻¹)) u g) * u' g =
      ∫ h, u' g * (β h⁻¹ * star (u (g * h))) ∂Z.μ := by
    intro g
    unfold Fix.R
    have e : star (∫ h, star (β h⁻¹) * u (g * h) ∂Z.μ) = ∫ h, β h⁻¹ * star (u (g * h)) ∂Z.μ := by
      calc star (∫ h, star (β h⁻¹) * u (g * h) ∂Z.μ)
          = (starRingEnd ℂ) (∫ h, star (β h⁻¹) * u (g * h) ∂Z.μ) := rfl
        _ = ∫ h, (starRingEnd ℂ) (star (β h⁻¹) * u (g * h)) ∂Z.μ := integral_conj.symm
        _ = ∫ h, β h⁻¹ * star (u (g * h)) ∂Z.μ := by
          congr 1; funext h; rw [starRingEnd_apply, star_mul', star_star]
    rw [e, mul_comm, ← integral_const_mul]
  have hR : ∀ g, star (u g) * Z.R β u' g = ∫ h, star (u g) * (β h * u' (g * h)) ∂Z.μ := by
    intro g; unfold Fix.R; rw [← integral_const_mul]
  have J : ∀ h, ∫ g in Z.D, u' g * star (u (g * h⁻¹)) ∂Z.μ = ∫ g in Z.D, u' (g * h) * star (u g) ∂Z.μ := by
    intro h
    have := int_shift Z (fun x => u' (x * h) * star (u x))
      (fun c x => by simp only [mul_assoc, hu.2.1, hu'.2.1]) h⁻¹
    simpa only [inv_mul_cancel_right] using this
  simp_rw [hL, hR]
  have sL : ∫ g in Z.D, ∫ h, u' g * (β h⁻¹ * star (u (g * h))) ∂Z.μ ∂Z.μ =
      ∫ h, ∫ g in Z.D, u' g * (β h⁻¹ * star (u (g * h))) ∂Z.μ ∂Z.μ :=
    integral_integral_swap (int_prod Z u' (fun x => star (u x)) (fun h => β h⁻¹) hu'.1 hsu hsui hu'.2.2.2 hsu2 hβic hβis)
  have sR : ∫ g in Z.D, ∫ h, star (u g) * (β h * u' (g * h)) ∂Z.μ ∂Z.μ =
      ∫ h, ∫ g in Z.D, star (u g) * (β h * u' (g * h)) ∂Z.μ ∂Z.μ :=
    integral_integral_swap (int_prod Z (fun x => star (u x)) u' β hsu hu'.1 (fun c x => hu'.2.1 c x) hsu2 hu'.2.2.2 hβc hβs)
  rw [sL, sR]
  have e1 : ∀ h, ∫ g in Z.D, u' g * (β h⁻¹ * star (u (g * h))) ∂Z.μ = β h⁻¹ * ∫ g in Z.D, u' g * star (u (g * h)) ∂Z.μ := by
    intro h; rw [← integral_const_mul]; congr 1; funext g; ring
  have e2 : ∀ h, ∫ g in Z.D, star (u g) * (β h * u' (g * h)) ∂Z.μ = β h * ∫ g in Z.D, u' (g * h) * star (u g) ∂Z.μ := by
    intro h; rw [← integral_const_mul]; congr 1; funext g; ring
  simp_rw [e1, e2]
  have e3 := integral_inv_eq_self (fun h => β h * ∫ g in Z.D, u' g * star (u (g * h⁻¹)) ∂Z.μ) Z.μ
  simp only [inv_inv] at e3
  rw [e3]
  simp_rw [J]

theorem inner_toLp (Z : Fix k r) {f f' : RamanujanSelberg.G k r → ℂ} (hf : MemLp f 2 (Z.μ.restrict Z.D))
    (hf' : MemLp f' 2 (Z.μ.restrict Z.D)) :
    inner ℂ (hf.toLp f) (hf'.toLp f') = ∫ g in Z.D, star (f g) * f' g ∂Z.μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hf'.coeFn_toLp] with g h1 h2
  rw [h1, h2]
  simp [mul_comm]

theorem kfAdj : ArtinGalois.AutomorphicHeckeAnalysis.Kf.KfAdj := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Kf.KfAdj
  intro hSp2 hAp hUn k _ _ _ r Z hr Sg Φ Rop hC β hβ
  have hβ' := testFunction_adjoint Sg β hβ
  have gen : ∀ γ, IsAdelicTestFunction₂ Sg γ → ∀ u (hu : Z.L2 Sg u),
      ∃ hv : Z.L2 Sg (Z.R γ u), Rop γ (hu.2.2.2.toLp u) = hv.2.2.2.toLp (Z.R γ u) := fun γ hγ u hu => by
    have hv := (hAp k r Z hr Sg u hu).1 γ hγ
    exact ⟨hv, hC.2.2.2.1 γ u hu hv.2.2.2 hγ⟩
  have gmem : ∀ u (hu : Z.L2 Sg u), hu.2.2.2.toLp u ∈ SphericalClosedSpan Z Sg := fun u hu =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u, hu, rfl⟩)
  have clo : ∀ t : Submodule ℂ (FundamentalDomainL2 Z), IsClosed (t : Set (FundamentalDomainL2 Z)) →
      (∀ u (hu : Z.L2 Sg u), hu.2.2.2.toLp u ∈ t) → SphericalClosedSpan Z Sg ≤ t := by
    intro t ht hg
    refine Submodule.topologicalClosure_minimal _ ?_ ht
    rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    exact hg u hu
  refine ⟨fun f hf => ?_, fun a ha b hb => ?_⟩
  · refine clo ((SphericalClosedSpan Z Sg).comap (Rop β : FundamentalDomainL2 Z →ₗ[ℂ] FundamentalDomainL2 Z))
      ((Submodule.isClosed_topologicalClosure _).preimage (Rop β).continuous) (fun u hu => ?_) hf
    obtain ⟨hv, e⟩ := gen β hβ u hu
    show Rop β _ ∈ SphericalClosedSpan Z Sg
    rw [e]; exact gmem _ hv
  · set A := Rop (fun g => star (β g⁻¹)) with hA
    set B := Rop β with hB
    set Dd := ContinuousLinearMap.adjoint A - B with hDd
    have H1 : ∀ u (hu : Z.L2 Sg u), ∀ b ∈ SphericalClosedSpan Z Sg, inner ℂ (hu.2.2.2.toLp u) (Dd b) = 0 := by
      intro u hu b hb
      have := clo (LinearMap.ker (((innerSL ℂ (hu.2.2.2.toLp u)).comp Dd : FundamentalDomainL2 Z →L[ℂ] ℂ) : FundamentalDomainL2 Z →ₗ[ℂ] ℂ)) (ContinuousLinearMap.isClosed_ker _)
        (fun u' hu' => ?_) hb
      · simpa [LinearMap.mem_ker] using this
      · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, innerSL_apply_apply, hDd, ContinuousLinearMap.sub_apply,
          inner_sub_right, ContinuousLinearMap.adjoint_inner_right, sub_eq_zero]
        obtain ⟨hv, e⟩ := gen _ hβ' u hu
        obtain ⟨hv', e'⟩ := gen β hβ u' hu'
        rw [hA, e, hB, e', inner_toLp, inner_toLp]
        exact adj_gen Z Sg β hβ u u' hu hu'
    have := clo (LinearMap.ker ((innerSL ℂ (Dd b) : FundamentalDomainL2 Z →L[ℂ] ℂ) : FundamentalDomainL2 Z →ₗ[ℂ] ℂ)) (ContinuousLinearMap.isClosed_ker _)
      (fun u hu => by rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_eq_zero_symm]; exact H1 u hu b hb) ha
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_eq_zero_symm, hDd, ContinuousLinearMap.sub_apply, inner_sub_right,
      ContinuousLinearMap.adjoint_inner_right, sub_eq_zero] at this
    exact this

end ArtinGaloisProofs.SmoothingAdjointKey
