import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.FunctionalCalculus.HeckeDensityKey
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralMeasure.TotalMassBound
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Filter Complex MeasureTheory
open scoped Classical ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.ClosedSpanOperatorsKey
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus ArtinGaloisProofs.HeckeSpectralMeasurePair

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem hs_eq (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) : HS Z Sg = ArtinGalois.AutomorphicHeckeAnalysis.Kx.SphericalClosedSpan Z Sg := by
  unfold HS ArtinGalois.AutomorphicHeckeAnalysis.Kx.SphericalClosedSpan
  congr 1
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    exact Submodule.subset_span ⟨a.1, a.2, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, rfl⟩

def SphericalInvariantCalculusExists : Prop := SpecThm → SatakeG → BilinearSpectralMeasure → Ker → ApproximateIdentityL2 → ForallCMFieldData fun k _ _ _ r Z =>
  ∀ Sg : Finset (RamanujanSelberg.Pl k), ∃ Φ Rop, IsCalc Z Sg Φ Rop ∧ ∀ G, IsBoundedMeasurable₃ G → ∀ f, Φ G f ∈ ArtinGalois.AutomorphicHeckeAnalysis.Kx.SphericalClosedSpan Z Sg

set_option maxHeartbeats 1600000 in
theorem sphericalInvariantCalculusExists_holds : SphericalInvariantCalculusExists := by
  intro hST hSat hSp hK hA k _ _ _ r Z hr Sg
  have := (ArtinGalois.AdelicMeasuresSpectralDensities.zUni_holds k r Z).1
  have : NeZero r := ⟨hr.ne'⟩
  obtain ⟨Ψ, μ, hS0⟩ := hST (HS Z Sg) (PlaceCartanIndex Sg r) (CartanHeckeOperator Z Sg) (commute_Tg_and_commute_star Z Sg)
  have hS : ArtinGaloisProofs.HeckeSpectralMeasurePair.SpecOut (CartanHeckeOperator Z Sg) Ψ μ := hS0
  have hBM : ∀ G : Dat k → ℂ, IsBoundedMeasurable₃ G → IsBoundedMeasurable₃ (G ∘ piD (r := r) Sg) := fun G hG =>
    ⟨hG.1.comp (measurable_coordinateMap (r := r) Sg), hG.2.elim fun B hB => ⟨B, fun x => hB _⟩⟩
  have hPJ : ∀ y : HS Z Sg, (HS Z Sg).orthogonalProjectionOnto (y : FundamentalDomainL2 Z) = y :=
    fun y => Submodule.orthogonalProjectionOnto_mem_subspace_eq_self y
  have hPu : ∀ (u : RamanujanSelberg.G k r → ℂ) (hu : Z.L2 Sg u),
      (HS Z Sg).orthogonalProjectionOnto (hu.2.2.2.toLp u) = toH Z Sg ⟨u, hu⟩ := fun u hu => hPJ (toH Z Sg ⟨u, hu⟩)
  choose Rf hRf using fun β (hβ : IsAdelicTestFunction₂ Sg β) => fnR hSat hSp hK hA k r Z hr Sg β hβ
  let RH : ∀ β, IsAdelicTestFunction₂ Sg β → HS Z Sg →L[ℂ] HS Z Sg := fun β hβ =>
    (HS Z Sg).orthogonalProjectionOnto ∘L Rf β hβ ∘L (HS Z Sg).subtypeL
  have hRH : ∀ β (hβ : IsAdelicTestFunction₂ Sg β) (f : SphericalL2Submodule₂ Z Sg), ∃ hf : Z.L2 Sg (Z.R β f.1),
      RH β hβ (toH Z Sg f) = toH Z Sg ⟨Z.R β f.1, hf⟩ := by
    intro β hβ f
    have hf := (hA k r Z hr Sg f.1 f.2).1 β hβ
    refine ⟨hf, ?_⟩
    show (HS Z Sg).orthogonalProjectionOnto (Rf β hβ (f.2.2.2.2.toLp f.1)) = _
    rw [hRf β hβ f.1 f.2 hf.2.2.2]
    exact hPu _ hf
  have hRT : ∀ β (hβ : IsAdelicTestFunction₂ Sg β) {v : RamanujanSelberg.Pl k} (hv : v ∉ Sg) (g : GL (Fin r) (v.adicCompletion k)),
      Commute (RH β hβ) (Top Z Sg hv g) := by
    intro β hβ v hv g
    show _ * _ = _ * _
    refine H_ext Z Sg fun f => ?_
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, Top_eq]
    obtain ⟨h1, e1⟩ := hRH β hβ (HkV Z Sg hv g f)
    obtain ⟨h2, e2⟩ := hRH β hβ f
    rw [e1, e2, Top_eq]
    congr 1
    apply Subtype.ext
    show Z.R β (RamanujanSelberg.hecke v g f.1) = RamanujanSelberg.hecke v g (Z.R β f.1)
    exact smoothingCommutesHecke_holds hSat hSp hK hA k r Z hr Sg β hβ v hv g f.1 f.2
  have hRTg : ∀ β (hβ : IsAdelicTestFunction₂ Sg β) (p : PlaceCartanIndex Sg r),
      Commute (RH β hβ) (CartanHeckeOperator Z Sg p) ∧ Commute (RH β hβ) (star (CartanHeckeOperator Z Sg p)) := by
    intro β hβ p
    refine ⟨hRT β hβ p.2 _, ?_⟩
    show Commute (RH β hβ) (star (Top Z Sg p.2 _))
    rw [Top_star]
    exact hRT β hβ p.2 _
  let Φ : (Dat k → ℂ) → FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z := fun G =>
    (HS Z Sg).subtypeL ∘L Ψ (G ∘ piD (r := r) Sg) ∘L (HS Z Sg).orthogonalProjectionOnto
  let Rop : (RamanujanSelberg.G k r → ℂ) → FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z := fun β =>
    if hβ : IsAdelicTestFunction₂ Sg β then (HS Z Sg).subtypeL ∘L RH β hβ ∘L (HS Z Sg).orthogonalProjectionOnto else 0
  refine ⟨Φ, Rop, ⟨?_, ?_, ?_, ?_, ?_⟩, fun G hG f => ?_⟩
  · intro G G' hG hG'
    refine ContinuousLinearMap.ext fun x => ?_
    show ((Ψ ((G * G') ∘ piD (r := r) Sg) _ : HS Z Sg) : FundamentalDomainL2 Z) = ((Ψ (G ∘ piD (r := r) Sg) ((HS Z Sg).orthogonalProjectionOnto
      ((Ψ (G' ∘ piD (r := r) Sg) _ : HS Z Sg) : FundamentalDomainL2 Z)) : HS Z Sg) : FundamentalDomainL2 Z)
    rw [hPJ, show (G * G') ∘ piD (r := r) Sg = (G ∘ piD (r := r) Sg) * (G' ∘ piD (r := r) Sg) from rfl,
      ((hS.2.2 _ (hBM G hG)).2.2.2.1 _ (hBM G' hG')).1, ContinuousLinearMap.mul_apply]
  · intro G hG
    have hs : Ψ ((star G) ∘ piD (r := r) Sg) = ContinuousLinearMap.adjoint (Ψ (G ∘ piD (r := r) Sg)) := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← (hS.2.2 _ (hBM G hG)).2.1]
      rfl
    have key : ContinuousLinearMap.adjoint ((HS Z Sg).subtypeL ∘L Ψ (G ∘ piD (r := r) Sg) ∘L
        (HS Z Sg).orthogonalProjectionOnto) =
        (HS Z Sg).subtypeL ∘L Ψ ((star G) ∘ piD (r := r) Sg) ∘L (HS Z Sg).orthogonalProjectionOnto := by
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, Submodule.adjoint_subtypeL,
        Submodule.adjoint_orthogonalProjectionOnto, hs, ContinuousLinearMap.comp_assoc]
    exact (ContinuousLinearMap.star_eq_adjoint _).trans key |>.symm
  · intro β G hβ hG
    have hc := (hS.2.2 _ (hBM G hG)).2.2.2.2.2 (RH β hβ) (hRTg β hβ)
    have hR : Rop β = (HS Z Sg).subtypeL ∘L RH β hβ ∘L (HS Z Sg).orthogonalProjectionOnto := dif_pos hβ
    show _ * _ = _ * _
    rw [hR]
    refine ContinuousLinearMap.ext fun x => ?_
    show ((RH β hβ ((HS Z Sg).orthogonalProjectionOnto ((Ψ (G ∘ piD (r := r) Sg) _ : HS Z Sg) : FundamentalDomainL2 Z)) : HS Z Sg) : FundamentalDomainL2 Z) =
      ((Ψ (G ∘ piD (r := r) Sg) ((HS Z Sg).orthogonalProjectionOnto ((RH β hβ _ : HS Z Sg) : FundamentalDomainL2 Z)) : HS Z Sg) : FundamentalDomainL2 Z)
    rw [hPJ, hPJ, ← ContinuousLinearMap.mul_apply, hc.eq, ContinuousLinearMap.mul_apply]
  · intro β u hu hv hβ
    have hR : Rop β = (HS Z Sg).subtypeL ∘L RH β hβ ∘L (HS Z Sg).orthogonalProjectionOnto := dif_pos hβ
    rw [hR]
    show ((RH β hβ ((HS Z Sg).orthogonalProjectionOnto (hu.2.2.2.toLp u)) : HS Z Sg) : FundamentalDomainL2 Z) = _
    rw [hPu u hu]
    obtain ⟨hf, e⟩ := hRH β hβ ⟨u, hu⟩
    rw [e]
    rfl
  · intro u u' ν d G hu hu' h hG
    let a : SphericalL2Submodule₂ Z Sg := ⟨u, hu⟩
    let b : SphericalL2Submodule₂ Z Sg := ⟨u', hu'⟩
    have hρ := ρP_fin hS a b
    have hgm := measurable_gP hS a b
    have hgl := ae_norm_gP_le_one hS a b
    have h0 : Z.IsMixedSpectralMeasure Sg u u' ((ρP μ a b).withDensity (fun y => (‖gP μ a b y‖₊ : ℝ≥0∞))) (complexPhase (gP μ a b)) := by
      refine ⟨?_, measurable_phs hgm, norm_phs_le_one _, ?_, fun l l' hl => ?_⟩
      · refine ⟨?_⟩
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        calc ∫⁻ y, (‖gP μ a b y‖₊ : ℝ≥0∞) ∂ρP μ a b ≤ ∫⁻ _y, 1 ∂ρP μ a b := lintegral_mono_ae (by
              filter_upwards [hgl] with y hy
              rw [ENNReal.coe_le_one_iff, ← NNReal.coe_le_coe]; simpa using hy)
          _ < ⊤ := by simp [measure_lt_top]
      · exact (withDensity_absolutelyContinuous _ _).ae_le (ae_polarizedMeasure_mem_spectralCarrier hS a b)
      · rw [integral_withDensity_eq_integral_smul hgm.nnnorm]
        rw [← integral_evW_mul_gP_eq_setIntegral_hkW hS a b hl]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        show (‖gP μ a b y‖₊ : ℝ≥0) • (ArtinGalois.AdelicMeasuresSpectralDensities.evW l y * star (ArtinGalois.AdelicMeasuresSpectralDensities.evW l' y) * complexPhase (gP μ a b) y) =
          ArtinGalois.AdelicMeasuresSpectralDensities.evW l y * star (ArtinGalois.AdelicMeasuresSpectralDensities.evW l' y) * gP μ a b y
        rw [NNReal.smul_def, Complex.real_smul, coe_nnnorm, mul_comm, mul_assoc, phs_mul_norm]
    rw [(hSp k r Z hr Sg u u' hu hu').2.1 ν d _ _ h h0 G hG]
    have e1 : ∫ x, G x * complexPhase (gP μ a b) x ∂((ρP μ a b).withDensity (fun y => (‖gP μ a b y‖₊ : ℝ≥0∞))) =
        ∫ y, G y * gP μ a b y ∂ρP μ a b := by
      rw [integral_withDensity_eq_integral_smul hgm.nnnorm]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      show (‖gP μ a b y‖₊ : ℝ≥0) • (G y * complexPhase (gP μ a b) y) = G y * gP μ a b y
      rw [NNReal.smul_def, Complex.real_smul, coe_nnnorm, mul_comm, mul_assoc, phs_mul_norm]
    have hGi : ∀ j, Integrable G (νP μ a b j) := fun j => by
      have := νP_fin hS a b j
      obtain ⟨B, hB⟩ := hG.2
      exact Integrable.of_bound hG.1.aestronglyMeasurable B (Filter.Eventually.of_forall hB)
    rw [e1, integral_mul_polarizedDensity hS a b hGi]
    have e2 : ∀ j, ∫ y, G y ∂νP μ a b j = inner ℂ (toH Z Sg (uP a b j)) (Ψ (G ∘ piD (r := r) Sg) (toH Z Sg (uP a b j))) := by
      intro j
      rw [show νP μ a b j = Measure.map (piD (r := r) Sg) (μ (toH Z Sg (uP a b j))) from rfl,
        integral_map (measurable_coordinateMap (r := r) Sg).aemeasurable hG.1.aestronglyMeasurable]
      exact int_mΦ hS (hBM G hG) _
    simp only [e2]
    have e3 : ∀ j : Fin 4, toH Z Sg (uP a b j) = toH Z Sg a + Complex.I ^ (j : ℕ) • toH Z Sg b := by
      intro j; show toH Z Sg (a + _ • b) = _; rw [map_add, map_smul]
    simp only [e3]
    refine (pol_inner (Ψ (G ∘ piD (r := r) Sg)) (toH Z Sg b) (toH Z Sg a)).trans ?_
    show _ = inner ℂ (hu'.2.2.2.toLp u') ((Ψ (G ∘ piD (r := r) Sg) ((HS Z Sg).orthogonalProjectionOnto (hu.2.2.2.toLp u)) : HS Z Sg) : FundamentalDomainL2 Z)
    rw [hPu u hu]
    refine (Submodule.coe_inner (HS Z Sg) _ _).trans ?_
    rfl
  · rw [← hs_eq]
    exact (Ψ (G ∘ piD (r := r) Sg) _).2

theorem heckeFunctionsDense_of_calcW (hC : SphericalInvariantCalculusExists) : ArtinGalois.AutomorphicHeckeAnalysis.HeckeSpectralCalculusStatements.HeckeFunctionsDense := by
  intro hS hSat hSp hK hA hU k _ _ _ r Z hr Sg u hu ν d hsp G hG ε hε
  obtain ⟨Φ, Rop, ⟨c1, c2, c3, c4, c5⟩, hW⟩ := hC hS hSat hSp hK hA k r Z hr Sg
  refine ⟨G, hG, ?_, Φ G (hu.2.2.2.toLp u), hW G hG _, fun u' hu' ν' d' h' => c5 u u' ν' d' G hu hu' h' hG, ?_⟩
  · simp only [sub_self, mul_zero, zero_mul, integral_zero, norm_zero]
    exact hε.le
  · have h1 := c5 u u ν d (star G * G) hu hu hsp (boundedMeasurable_mul_data (boundedMeasurable_star_data hG) hG)
    rw [c1 _ _ (boundedMeasurable_star_data hG) hG, c2 G hG, ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K] at h1
    rw [Complex.ofReal_pow]
    exact h1

theorem xCalc_direct : ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus.HeckeCalculusInput := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus.HeckeCalculusInput Calc
  intro hST hSat hSp hK hA k _ _ _ r Z hr Sg
  obtain ⟨Φ, Rop, h, -⟩ := sphericalInvariantCalculusExists_holds hST hSat hSp hK hA k r Z hr Sg
  exact ⟨Φ, Rop, h⟩

theorem xInv_direct : ArtinGalois.ConditionalImplications.SphericalClosureInvarianceClaim := calculusPreservesSphericalClosure_of (heckeFunctionsDense_of_calcW sphericalInvariantCalculusExists_holds)

end ArtinGaloisProofs.ClosedSpanOperatorsKey
