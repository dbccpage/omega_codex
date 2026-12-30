import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.SpectralDisintegration.SpectralSupportKey
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open NumberField Filter Complex MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.SpectralDisintegrationKey
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus ArtinGalois.AutomorphicHeckeAnalysis.Kx ArtinGalois.AutomorphicHeckeAnalysis.JointSpectralRepresentation

theorem boundedMeasurable_comp₂ {Y Y' : Type} [MeasurableSpace Y] [MeasurableSpace Y'] {φ : Y' → ℂ} (hφ : IsBoundedMeasurable₃ φ) {π : Y → Y'}
    (hπ : Measurable π) : IsBoundedMeasurable₃ (φ ∘ π) :=
  ⟨hφ.1.comp hπ, hφ.2.choose, fun y => hφ.2.choose_spec _⟩

set_option maxHeartbeats 4000000 in
theorem symmetricOperatorSpectralRep_of (LocalMomentDerivative : MomentsDetermineMeasure) (hExt : IsometryExtendsToL2) : SymmetricOperatorSpectralRep := by
  intro hSp hSp2 k _ _ _ r Z hr Sg Φ Rop hC hInv T hTW hTs hTc u hu
  have hS2 : ∀ v, Z.L2 Sg v → ∃ ν d, Z.IsMixedSpectralMeasure Sg v v ν d := fun v hv => by
    obtain ⟨ν, d, h, -⟩ := (hSp2 k r Z hr Sg v v hv hv).1
    exact ⟨ν, d, h⟩
  haveI : CompleteSpace (SphericalClosedSpan Z Sg) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨G₀, xi, hG₀, hxi, hG₀b, hxG⟩ := exists_G0 k
  set Gc : Dat k → ℂ := fun x => (G₀ x : ℂ) with hGcdef
  have hGc : IsBoundedMeasurable₃ Gc := ⟨Complex.measurable_ofReal.comp hG₀, 2, fun x => by
    simpa [hGcdef, Complex.norm_real] using hG₀b x⟩
  have hGcs : star Gc = Gc := funext fun x => by simp [hGcdef]
  set A0 := restrictInvariant (SphericalClosedSpan Z Sg) (Φ Gc) (hInv Gc hGc) with hyp79
  set A1 := restrictInvariant (SphericalClosedSpan Z Sg) T hTW with hyp82
  have hA0s : star A0 = A0 := restrictInvariant_sa _ _ _ (fun x hx y hy => by
    have := phi_adj hC hGc x y; rw [hGcs] at this; exact this)
  have hA1s : star A1 = A1 := restrictInvariant_sa _ _ _ hTs
  have hcomm : Commute A0 A1 := restrictInvariant_comm _ _ _ _ _ (hTc Gc hGc).symm
  set T' : Bool → (SphericalClosedSpan Z Sg →L[ℂ] SphericalClosedSpan Z Sg) := fun b => bif b then A1 else A0 with hT'def
  have hT's : ∀ b, star (T' b) = T' b := by intro b; cases b; exacts [hA0s, hA1s]
  have hT'c : ∀ i j, Commute (T' i) (T' j) ∧ Commute (T' i) (star (T' j)) := by
    intro i j; rw [hT's j]
    have : Commute (T' i) (T' j) := by
      cases i <;> cases j
      · exact Commute.refl _
      · exact hcomm
      · exact hcomm.symm
      · exact Commute.refl _
    exact ⟨this, this⟩
  obtain ⟨Ψ, μ, h1, hμ, hΨ⟩ := hSp (SphericalClosedSpan Z Sg) Bool T' hT'c
  have hμf : ∀ w, IsFiniteMeasure (μ w) := fun w => (hμ w).1
  have hn : ∀ m, IsBoundedMeasurable₃ m → ∀ w, ‖Ψ m w‖ ^ 2 = ∫ y, ‖m y‖ ^ 2 ∂μ w := fun m hm => (hΨ m hm).1
  have hst : ∀ m, IsBoundedMeasurable₃ m → Ψ (star m) = star (Ψ m) := fun m hm => (hΨ m hm).2.1
  have hsmul : ∀ (c : ℂ) m, IsBoundedMeasurable₃ m → Ψ (c • m) = c • Ψ m := fun c m hm => (hΨ m hm).2.2.1 c
  have hmul : ∀ m m', IsBoundedMeasurable₃ m → IsBoundedMeasurable₃ m' → Ψ (m * m') = Ψ m * Ψ m' := fun m m' hm hm' => ((hΨ m hm).2.2.2.1 m' hm').1
  have hadd : ∀ m m', IsBoundedMeasurable₃ m → IsBoundedMeasurable₃ m' → Ψ (m + m') = Ψ m + Ψ m' := fun m m' hm hm' => ((hΨ m hm).2.2.2.1 m' hm').2
  have hco : ∀ i m, IsBoundedMeasurable₃ m → IsBoundedMeasurable₃ (fun y => y i * m y) → Ψ (fun y => y i * m y) = T' i * Ψ m :=
    fun i m hm h => (hΨ m hm).2.2.2.2.1 i h
  have hμb : ∀ w, ∀ᵐ y ∂μ w, ‖y false‖ ≤ ‖A0‖ := fun w => by
    filter_upwards [(hμ w).2] with y hy using hy false
  have hid := ident LocalMomentDerivative Z Sg Φ Rop hC hS2 hInv G₀ xi hG₀ hxi hG₀b hxG Ψ μ A0 (fun a => rfl) hA0s h1 hμf hμb hn hst
    hsmul hmul hadd (fun m hm h => hco false m hm h)
  set uW : SphericalClosedSpan Z Sg := ⟨u, hu⟩ with huWdef
  haveI := hμf uW
  have hξ : Measurable fun y : Bool → ℂ => xi (y false).re :=
    hxi.comp (Complex.measurable_re.comp (measurable_pi_apply false))
  set π : (Bool → ℂ) → Dat k × ℂ := fun y => (xi (y false).re, y true) with hπdef
  have hπ : Measurable π := hξ.prodMk (measurable_pi_apply true)
  set ν : Measure (Dat k × ℂ) := (μ uW).map π with hνdef
  haveI : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  have hreg : ∀ᵐ y ∂μ uW, xi (y false).re ∈ SpectralSupportRegion Sg r := by
    set c : Dat k → ℂ := (SpectralSupportRegion Sg r)ᶜ.indicator 1 with hcdef
    have hc : IsBoundedMeasurable₃ c := ⟨measurable_const.indicator (measurableSet_spectralSupportRegion Sg).compl, 1, fun x => by
      by_cases h : x ∈ (SpectralSupportRegion Sg r)ᶜ <;> simp [hcdef, h]⟩
    have e1 := hid c hc uW
    rw [show (uW : FundamentalDomainL2 Z) = u from rfl, phi_kill Z Sg Φ Rop hC hS2 u hu] at e1
    have e0 : Ψ (c ∘ fun y : Bool → ℂ => xi (y false).re) uW = 0 := Subtype.ext e1
    have e2 := hn _ (boundedMeasurable_comp₂ hc hξ) uW
    rw [e0, norm_zero] at e2
    have hint : Integrable (fun y => ‖(c ∘ fun y : Bool → ℂ => xi (y false).re) y‖ ^ 2) (μ uW) := by
      refine Integrable.of_bound ((hc.1.comp hξ).norm.pow_const 2).aestronglyMeasurable 1 (Eventually.of_forall fun y => ?_)
      simp only [Function.comp_apply, hcdef]
      by_cases h : xi (y false).re ∈ (SpectralSupportRegion Sg r)ᶜ <;> simp [h]
    have := (integral_eq_zero_iff_of_nonneg (fun y => by positivity) hint).1 (by rw [← e2]; norm_num)
    filter_upwards [this] with y hy
    by_contra hn'
    have : xi (y false).re ∈ (SpectralSupportRegion Sg r)ᶜ := hn'
    simp [Function.comp_apply, hcdef, this] at hy
  have hbnd : ∀ᵐ y ∂μ uW, ‖y true‖ ≤ ‖T‖ := by
    filter_upwards [(hμ uW).2] with y hy using (hy true).trans (restrictInvariant_norm (SphericalClosedSpan Z Sg) T hTW)
  have hregν : ∀ᵐ p ∂ν, IsPowerSumDatumOff Sg r p.1 ∧ ‖p.2‖ ≤ ‖T‖ := by
    have hm : MeasurableSet (SpectralSupportRegion Sg r ×ˢ {z : ℂ | ‖z‖ ≤ ‖T‖}) :=
      (measurableSet_spectralSupportRegion Sg).prod (measurableSet_le measurable_norm measurable_const)
    have : ∀ᵐ p ∂ν, p ∈ SpectralSupportRegion Sg r ×ˢ {z : ℂ | ‖z‖ ≤ ‖T‖} := by
      rw [hνdef, ae_map_iff (p := fun p => p ∈ SpectralSupportRegion Sg r ×ˢ {z : ℂ | ‖z‖ ≤ ‖T‖}) hπ.aemeasurable hm]
      filter_upwards [hreg, hbnd] with y h1 h2 using ⟨h1, h2⟩
    filter_upwards [this] with p hp using ⟨regular_of_mem_spectralSupportRegion Sg _ hp.1, hp.2⟩
  set V : (Dat k × ℂ → ℂ) → SphericalClosedSpan Z Sg := fun φ => Ψ (φ ∘ π) uW with hVdef
  obtain ⟨U₀, hU₀n, hU₀⟩ := hExt (Dat k × ℂ) ν (SphericalClosedSpan Z Sg) V
    (fun φ ψ hφ hψ => by
      simp only [hVdef]
      rw [show (φ + ψ) ∘ π = φ ∘ π + ψ ∘ π from rfl, hadd _ _ (boundedMeasurable_comp₂ hφ hπ) (boundedMeasurable_comp₂ hψ hπ)]; rfl)
    (fun c φ hφ => by
      simp only [hVdef]
      rw [show (c • φ) ∘ π = c • (φ ∘ π) from rfl, hsmul _ _ (boundedMeasurable_comp₂ hφ hπ)]; rfl)
    (fun φ hφ => by
      simp only [hVdef]
      rw [hn _ (boundedMeasurable_comp₂ hφ hπ), hνdef, integral_map hπ.aemeasurable (hφ.1.norm.pow_const 2).aestronglyMeasurable]
      rfl)
  refine ⟨ν, (SphericalClosedSpan Z Sg).subtypeL ∘L U₀, inferInstance, fun f => ?_, fun f => (U₀ f).2, hregν, ?_, ?_, ?_⟩
  · simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    exact hU₀n f
  · intro G φ hG hφ
    have hGφ : IsBoundedMeasurable₃ (fun y : Dat k × ℂ => G y.1 * φ y) := mul_boundedMeasurable (boundedMeasurable_comp₂ hG measurable_fst) hφ
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    rw [hU₀ _ hGφ, hU₀ _ hφ]
    simp only [hVdef]
    rw [show (fun y : Dat k × ℂ => G y.1 * φ y) ∘ π = (fun y => G (xi (y false).re)) * (φ ∘ π) from rfl,
      hmul (fun y => G (xi (y false).re)) (φ ∘ π) (boundedMeasurable_comp₂ hG hξ) (boundedMeasurable_comp₂ hφ hπ), ContinuousLinearMap.mul_apply,
      hid G hG]
  · intro φ hφ
    set B := ‖T‖
    set s1 : Set (Bool → ℂ) := {y | ‖y true‖ ≤ B} with hyp484
    have hs1 : MeasurableSet s1 := measurableSet_le (measurable_pi_apply true).norm measurable_const
    have hind1 : Ψ (s1.indicator 1) = 1 := calc_ind Ψ μ h1 hn hadd hsmul s1 hs1 (fun w => by
      filter_upwards [(hμ w).2] with y hy using (hy true).trans (restrictInvariant_norm (SphericalClosedSpan Z Sg) T hTW))
    have hbi : IsBoundedMeasurable₃ (s1.indicator (1 : (Bool → ℂ) → ℂ)) :=
      ⟨measurable_const.indicator hs1, 1, fun y => by by_cases h : y ∈ s1 <;> simp [h]⟩
    set clip : Dat k × ℂ → ℂ := fun p => if ‖p.2‖ ≤ B then p.2 else 0 with hclipdef
    have hclip : IsBoundedMeasurable₃ clip := by
      refine ⟨Measurable.ite (measurableSet_le (measurable_snd.norm) measurable_const) measurable_snd measurable_const,
        B, fun p => ?_⟩
      simp only [hclipdef]
      split_ifs with h
      · exact h
      · simp only [norm_zero]; exact norm_nonneg T
    have hcφ : IsBoundedMeasurable₃ (fun p => clip p * φ p) := mul_boundedMeasurable hclip hφ
    have hae : (fun p : Dat k × ℂ => p.2 * φ p) =ᵐ[ν] fun p => clip p * φ p := by
      filter_upwards [hregν] with p hp
      simp [hclipdef, hp.2]
    have hm1 : MemLp (fun p : Dat k × ℂ => clip p * φ p) 2 ν := by
      obtain ⟨hm, C, hC'⟩ := hcφ
      exact MemLp.of_bound hm.aestronglyMeasurable C (Eventually.of_forall hC')
    have hm2 : MemLp (fun p : Dat k × ℂ => p.2 * φ p) 2 ν := hm1.ae_eq hae.symm
    have hLv : SquareIntegrableClass ν (fun p => p.2 * φ p) = SquareIntegrableClass ν (fun p => clip p * φ p) := by
      unfold SquareIntegrableClass
      rw [dif_pos hm2, dif_pos hm1]
      exact (MemLp.toLp_eq_toLp_iff hm2 hm1).2 hae
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    rw [hLv, hU₀ _ hcφ, hU₀ _ hφ]
    simp only [hVdef]
    set m1 : (Bool → ℂ) → ℂ := s1.indicator (1 : (Bool → ℂ) → ℂ) * (φ ∘ π) with hyp447
    have hfun : (fun p : Dat k × ℂ => clip p * φ p) ∘ π = fun y => y true * m1 y := by
      funext y
      simp only [Function.comp_apply, hclipdef, hπdef, hyp447, Pi.mul_apply, hyp484]
      by_cases h : ‖y true‖ ≤ B
      · simp [h, Set.indicator_of_mem (show y ∈ {y : Bool → ℂ | ‖y true‖ ≤ B} from h)]
      · simp [h, Set.indicator_of_notMem (show y ∉ {y : Bool → ℂ | ‖y true‖ ≤ B} from h)]
    have hb2 : IsBoundedMeasurable₃ (fun y => y true * m1 y) := by
      rw [← hfun]; exact boundedMeasurable_comp₂ hcφ hπ
    have hone : ∀ X : SphericalClosedSpan Z Sg →L[ℂ] SphericalClosedSpan Z Sg, (1 : SphericalClosedSpan Z Sg →L[ℂ] SphericalClosedSpan Z Sg) * X = X :=
      fun X => ContinuousLinearMap.ext fun _ => rfl
    have hΨm : Ψ m1 = Ψ (φ ∘ π) := (hmul _ _ hbi (boundedMeasurable_comp₂ hφ hπ)).trans
      ((congrArg (fun X : SphericalClosedSpan Z Sg →L[ℂ] SphericalClosedSpan Z Sg => X * Ψ (φ ∘ π)) hind1).trans (hone _))
    have hkey : Ψ (fun y => y true * m1 y) = T' true * Ψ (φ ∘ π) :=
      (hco true m1 (mul_boundedMeasurable hbi (boundedMeasurable_comp₂ hφ hπ)) hb2).trans
        (congrArg (fun X : SphericalClosedSpan Z Sg →L[ℂ] SphericalClosedSpan Z Sg => T' true * X) hΨm)
    rw [hfun, hkey]
    rfl
  · simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    rw [hU₀ _ boundedMeasurable_one]
    simp only [hVdef]
    rw [show (1 : Dat k × ℂ → ℂ) ∘ π = 1 from rfl, h1]
    rfl

end ArtinGaloisProofs.SpectralDisintegrationKey
