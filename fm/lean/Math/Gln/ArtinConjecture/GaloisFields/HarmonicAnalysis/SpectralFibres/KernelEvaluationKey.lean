import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.SpectralFibres.SmoothingAdjointKey
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConvolutionKernel.MatrixEntrySizes
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Filter Topology Set Complex
open scoped Classical Pointwise ENNReal
noncomputable section
namespace ArtinGaloisProofs.SmoothingAdjointKey
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus ArtinGalois.AutomorphicHeckeAnalysis.Kx ArtinGalois.AutomorphicHeckeAnalysis.Kf ArtinGalois.AutomorphicHeckeAnalysis.FibreFamily

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem sphericalClosure_le_of_isClosed [IsTotallyComplex k] (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) (t : Submodule ℂ (FundamentalDomainL2 Z))
    (ht : IsClosed (t : Set (FundamentalDomainL2 Z))) (hg : ∀ u (hu : Z.L2 Sg u), hu.2.2.2.toLp u ∈ t) : SphericalClosedSpan Z Sg ≤ t := by
  refine Submodule.topologicalClosure_minimal _ ?_ ht
  rw [Submodule.span_le]
  rintro _ ⟨u, hu, rfl⟩
  exact hg u hu

theorem ker_eval [IsCMField k] (hAp : ApproximateIdentityL2) (Z : Fix k r) (hr : 0 < r) (Sg : Finset (RamanujanSelberg.Pl k))
    (Φ : (Dat k → ℂ) → FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z) (Rop : (RamanujanSelberg.G k r → ℂ) → FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z)
    (hC : IsCalc Z Sg Φ Rop) (γ : RamanujanSelberg.G k r → ℂ) (hγ : IsAdelicTestFunction₂ Sg γ) (κ : RamanujanSelberg.G k r → FundamentalDomainL2 Z) (hκc : Continuous κ)
    (hκ : ∀ w : RamanujanSelberg.G k r → ℂ, AEStronglyMeasurable w Z.μ → (∀ (a : RationalGeneralLinear k r) g, w (a.1 * g) = w g) →
      MemLp w 2 (Z.μ.restrict Z.D) → ∀ g, Z.R γ w g = ∫ h in Z.D, w h * star (κ g h) ∂Z.μ)
    (y : FundamentalDomainL2 Z) (hy : y ∈ SphericalClosedSpan Z Sg) :
    ∃ hL : Z.L2 Sg (fun g => inner ℂ (κ g) y), hL.2.2.2.toLp (fun g => inner ℂ (κ g) y) = Rop γ y := by
  have gen : ∀ u (hu : Z.L2 Sg u), (fun g => inner ℂ (κ g) (hu.2.2.2.toLp u)) = Z.R γ u := by
    intro u hu; funext g
    rw [hκ u hu.1.aestronglyMeasurable hu.2.1 hu.2.2.2 g, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu.2.2.2.coeFn_toLp] with h hh
    rw [hh]; simp
  have hL2g : ∀ u (hu : Z.L2 Sg u), Z.L2 Sg (Z.R γ u) := fun u hu => (hAp k r Z hr Sg u hu).1 γ hγ
  have diff : ∀ g g' : RamanujanSelberg.G k r, (∀ u (hu : Z.L2 Sg u), Z.R γ u g = Z.R γ u g') →
      inner ℂ (κ g) y = inner ℂ (κ g') y := by
    intro g g' hgg
    have := sphericalClosure_le_of_isClosed Z Sg (LinearMap.ker ((innerSL ℂ (κ g) - innerSL ℂ (κ g') : FundamentalDomainL2 Z →L[ℂ] ℂ) : FundamentalDomainL2 Z →ₗ[ℂ] ℂ))
      (ContinuousLinearMap.isClosed_ker _) (fun u hu => ?_) hy
    · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.sub_apply, innerSL_apply_apply,
        innerSL_apply_apply, sub_eq_zero] at this
      exact this
    · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.sub_apply, innerSL_apply_apply,
        innerSL_apply_apply, sub_eq_zero]
      have e := congrFun (gen u hu)
      rw [e, e]; exact hgg u hu
  have inv1 : ∀ (a : RationalGeneralLinear k r) g, inner ℂ (κ (a.1 * g)) y = inner ℂ (κ g) y := fun a g =>
    diff _ _ fun u hu => (hL2g u hu).2.1 a g
  have inv2 : ∀ v ∉ Sg, ∀ x ∈ RamanujanSelberg.KO v r, ∀ g, inner ℂ (κ (g * RamanujanSelberg.finitePlaceEmbedding v x)) y = inner ℂ (κ g) y :=
    fun v hv x hx g => diff _ _ fun u hu => (hL2g u hu).2.2.1 v hv x hx g
  have hspan : ∀ z ∈ Submodule.span ℂ {f | ∃ (u : RamanujanSelberg.G k r → ℂ) (hu : Z.L2 Sg u), f = hu.2.2.2.toLp u},
      (fun g => inner ℂ (κ g) z) =ᵐ[Z.μ.restrict Z.D] ⇑(Rop γ z) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      rw [gen u hu, hC.2.2.2.1 γ u hu (hL2g u hu).2.2.2 hγ]
      exact ((hL2g u hu).2.2.2.coeFn_toLp).symm
    | zero =>
      rw [map_zero]
      filter_upwards [Lp.coeFn_zero ℂ 2 (Z.μ.restrict Z.D)] with g hg
      rw [hg, inner_zero_right]; rfl
    | add x z _ _ hx hz =>
      rw [map_add]
      filter_upwards [hx, hz, Lp.coeFn_add (Rop γ x) (Rop γ z)] with g h1 h2 h3
      rw [h3, Pi.add_apply, inner_add_right, h1, h2]
    | smul c x _ hx =>
      rw [map_smul]
      filter_upwards [hx, Lp.coeFn_smul c (Rop γ x)] with g h1 h2
      rw [h2, Pi.smul_apply, inner_smul_right, h1, smul_eq_mul]
  have rep : (fun g => inner ℂ (κ g) y) =ᵐ[Z.μ.restrict Z.D] ⇑(Rop γ y) := by
    have hcl : y ∈ closure ((Submodule.span ℂ {f | ∃ (u : RamanujanSelberg.G k r → ℂ) (hu : Z.L2 Sg u),
        f = hu.2.2.2.toLp u}) : Set (FundamentalDomainL2 Z)) := by
      rw [← Submodule.topologicalClosure_coe]; exact hy
    obtain ⟨z, hzs, hzt⟩ := mem_closure_iff_seq_limit.1 hcl
    have hR : Tendsto (fun n => Rop γ (z n)) atTop (𝓝 (Rop γ y)) := ((Rop γ).continuous.tendsto y).comp hzt
    obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hR).exists_seq_tendsto_ae
    have hall : ∀ᵐ g ∂(Z.μ.restrict Z.D), ∀ n, inner ℂ (κ g) (z n) = Rop γ (z n) g :=
      ae_all_iff.2 fun n => hspan _ (hzs n)
    filter_upwards [hae, hall] with g h1 h2
    have h3 : Tendsto (fun i => inner ℂ (κ g) (z (ns i))) atTop (𝓝 (inner ℂ (κ g) y)) := by
      have := ((innerSL ℂ (κ g)).continuous.tendsto y).comp (hzt.comp hns.tendsto_atTop)
      simpa [Function.comp_def, innerSL_apply_apply] using this
    simp only [h2] at h3
    exact tendsto_nhds_unique h3 h1
  have hmem : MemLp (fun g => inner ℂ (κ g) y) 2 (Z.μ.restrict Z.D) := (Lp.memLp (Rop γ y)).ae_eq rep.symm
  refine ⟨⟨hκc.inner continuous_const, inv1, inv2, hmem⟩, ?_⟩
  rw [← Lp.toLp_coeFn (Rop γ y) (Lp.memLp _)]
  exact (MemLp.toLp_eq_toLp_iff _ _).2 rep

theorem kfEv : ArtinGalois.AutomorphicHeckeAnalysis.Kf.KfEv := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Kf.KfEv
  intro hSp2 hKer hAp hUn k _ _ _ r Z hr Sg n m β hmβ Φ Rop hC hW
  have hT := fun j => testFunction_adjoint Sg (β j) (hmβ j).2
  choose κ hκc hκ hκg using fun j => hKer k r Z hr Sg _ (hT j)
  have hRW : ∀ i f, f ∈ SphericalClosedSpan Z Sg → Rop (β i) f ∈ SphericalClosedSpan Z Sg := fun i f hf =>
    (kfAdj hSp2 hAp hUn k r Z hr Sg Φ Rop hC (β i) (hmβ i).2).1 f hf
  have hBMs : ∀ j, IsBoundedMeasurable₃ (star (m j)) := fun j => by
    obtain ⟨hmj, Bj, hBj⟩ := (hmβ j).1
    exact ⟨continuous_star.measurable.comp hmj, Bj, fun x => by
      show ‖star (m j x)‖ ≤ Bj; rw [norm_star]; exact hBj x⟩
  set M : Fin n → (FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z) := fun j => Φ (star (m j)) ∘L KdN Z Φ Rop m β with hM
  refine ⟨fun g => ∑ j, (innerSL ℂ (κ j g)).comp (M j), ?_, ?_, fun f hf => ?_⟩
  · exact continuous_finset_sum _ fun j _ => ((innerSL ℂ).continuous.comp (hκc j)).clm_comp continuous_const
  · intro Ω hΩ
    choose A C hAC using fun j => hκg j Ω hΩ
    refine ⟨∑ j, max (A j) 0, ∑ j, max (C j) 0 * ‖M j‖, fun a ha b hb g hg => ?_⟩
    have h1 : 1 ≤ htI g := ArtinGaloisProofs.AutomorphicKernelBound.one_le_ht g
    have hp : ∀ j, htI g ^ A j ≤ htI g ^ (∑ j, max (A j) 0) := fun j =>
      Real.rpow_le_rpow_of_exponent_le h1 ((le_max_left _ _).trans
        (Finset.single_le_sum (f := fun j => max (A j) 0) (fun j _ => le_max_right _ _) (Finset.mem_univ j)))
    calc ‖∑ j, (innerSL ℂ (κ j (a * g * b))).comp (M j)‖
        ≤ ∑ j, ‖(innerSL ℂ (κ j (a * g * b))).comp (M j)‖ := norm_sum_le _ _
      _ ≤ ∑ j, max (C j) 0 * ‖M j‖ * htI g ^ (∑ j, max (A j) 0) := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          rw [innerSL_apply_norm]
          have h2 := hAC j a ha b hb g hg
          have h3 : 0 ≤ htI g ^ A j := Real.rpow_nonneg (zero_le_one.trans h1) _
          have h4 : ‖κ j (a * g * b)‖ ≤ max (C j) 0 * htI g ^ (∑ j, max (A j) 0) :=
            h2.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) h3).trans
              (mul_le_mul_of_nonneg_left (hp j) (le_max_right _ _)))
          calc ‖κ j (a * g * b)‖ * ‖M j‖ ≤ max (C j) 0 * htI g ^ (∑ j, max (A j) 0) * ‖M j‖ :=
                mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
            _ = max (C j) 0 * ‖M j‖ * htI g ^ (∑ j, max (A j) 0) := by ring
      _ = (∑ j, max (C j) 0 * ‖M j‖) * htI g ^ (∑ j, max (A j) 0) := by rw [Finset.sum_mul]
  · set y : Fin n → FundamentalDomainL2 Z := fun j => M j f with hy
    have hNf : KdN Z Φ Rop m β f ∈ SphericalClosedSpan Z Sg := by
      rw [KdN, ContinuousLinearMap.sum_apply]
      exact Submodule.sum_mem _ fun i _ => hW _ (hmβ i).1 _ (hRW i f hf)
    have hyW : ∀ j, y j ∈ SphericalClosedSpan Z Sg := fun j => hW _ (hBMs j) _ hNf
    choose hL hLe using fun j => ker_eval hAp Z hr Sg Φ Rop hC _ (hT j) (κ j) (hκc j) (hκ j) (y j) (hyW j)
    have hfun : (fun g => (∑ j, (innerSL ℂ (κ j g)).comp (M j)) f) = fun g => ∑ j, inner ℂ (κ j g) (y j) := by
      funext g
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, hy]
    have hsum : ∀ s : Finset (Fin n), (fun g => ∑ j ∈ s, inner ℂ (κ j g) (y j)) =ᵐ[Z.μ.restrict Z.D]
        ⇑(∑ j ∈ s, Rop (fun g => star (β j g⁻¹)) (y j)) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero ℂ 2 (Z.μ.restrict Z.D)] with g hg
        simp only [Finset.sum_empty]; rw [hg]; rfl
      | insert a s ha ih =>
        have ea : (fun g => inner ℂ (κ a g) (y a)) =ᵐ[Z.μ.restrict Z.D] ⇑(Rop (fun g => star (β a g⁻¹)) (y a)) := by
          rw [← hLe a]; exact (hL a).2.2.2.coeFn_toLp.symm
        filter_upwards [ih, ea, Lp.coeFn_add (Rop (fun g => star (β a g⁻¹)) (y a))
          (∑ j ∈ s, Rop (fun g => star (β j g⁻¹)) (y j))] with g h1 h2 h3
        rw [Finset.sum_insert ha, Finset.sum_insert ha, h3, Pi.add_apply, ← h1, ← h2]
    have hTf : KdT Z Φ Rop m β f = ∑ j, Rop (fun g => star (β j g⁻¹)) (y j) := by
      rw [KdT, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sum_apply]
      simp only [ContinuousLinearMap.comp_apply, hy, hM]
    have hL2s : Z.L2 Sg (fun g => ∑ j, inner ℂ (κ j g) (y j)) := by
      refine ⟨continuous_finset_sum _ fun j _ => (hL j).1, fun a g => ?_, fun v hv x hx g => ?_, ?_⟩
      · exact Finset.sum_congr rfl fun j _ => (hL j).2.1 a g
      · exact Finset.sum_congr rfl fun j _ => (hL j).2.2.1 v hv x hx g
      · exact memLp_finsetSum _ fun j _ => (hL j).2.2.2
    suffices H : ∀ F : RamanujanSelberg.G k r → ℂ, F = (fun g => ∑ j, inner ℂ (κ j g) (y j)) →
        ∃ hL : Z.L2 Sg F, hL.2.2.2.toLp F = KdT Z Φ Rop m β f from H _ hfun
    intro F hF
    subst hF
    refine ⟨hL2s, ?_⟩
    rw [hTf, ← Lp.toLp_coeFn (∑ j, Rop (fun g => star (β j g⁻¹)) (y j)) (Lp.memLp _)]
    exact (MemLp.toLp_eq_toLp_iff _ _).2 (hsum Finset.univ)

end ArtinGaloisProofs.SmoothingAdjointKey
