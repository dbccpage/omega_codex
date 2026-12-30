import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RayFormIntegral.Continuity
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Filter
open scoped Classical ContDiff ComplexOrder Topology
noncomputable section
namespace ArtinGaloisProofs.RayFormEdgeVectors
open ArtinGalois.Z ArtinGalois.QuotientStokesForms ArtinGalois.RayForm
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

lemma gmeas (hD : ArtinGalois.OmegaClosedThetaDecay.ThD) (hP : PullbackHasSum) {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
    (hPol : X.IsPol P) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) {η : X.ValuedDifferentialForm X.q}
    (hη : X.Closed false η) (c' : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q + 1) → X.H)) (hc : ∀ i, c'.2 i ∈ X.cone) (v' : X.δ → ℂ)
    {D : Set X.Z} (hDD : X.IsStrictFundamentalDomain D) :
    AEStronglyMeasurable (fun p : (Fin X.q → ℝ) × X.Z => omI X φ η (X.pt c'.2 p.1) c'.1 (edge₄ X c'.2) p.2 ⬝ᵥ v')
      ((volume.restrict (Setup.simp X.q)).prod (X.μ.restrict D)) := by
  have := ArtinGaloisProofs.StabilizerFiniteness.countable_ga_quotient X
  set S : Set ((Fin X.q → ℝ) × X.H) := Setup.simp X.q ×ˢ X.cone with hS
  have hSm : MeasurableSet S := (simp_compact X.q).measurableSet.prod (ArtinGaloisProofs.StabilizerFiniteness.cone_open X).measurableSet
  have hq : ∀ q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U, Measurable fun s => S.piecewise
      (fun s : (Fin X.q → ℝ) × X.H => omI X φ η (X.pt c'.2 s.1) c'.1 (edge₄ X c'.2) (s.2, q) ⬝ᵥ v') 0 s := by
    intro q
    have h0 : ContinuousOn (fun s : (Fin X.q → ℝ) × X.H => omI X φ η (X.pt c'.2 s.1) c'.1 (edge₄ X c'.2) (s.2, q)) S :=
      ContinuousOn.comp (g := fun p : X.H × X.H => omI X φ η p.1 c'.1 (edge₄ X c'.2) (p.2, q))
        (f := fun s : (Fin X.q → ℝ) × X.H => (X.pt c'.2 s.1, s.2)) (t := X.cone ×ˢ X.cone)
        (jc X hD hP hPol hφ hη c'.1 (edge₄ X c'.2) q)
        (((pt_cont X c'.2).comp continuous_fst).prodMk continuous_snd).continuousOn
        (fun s hs => ⟨pt_mem X c'.2 hc s.1 hs.1, hs.2⟩)
    have h1 : ContinuousOn (fun s : (Fin X.q → ℝ) × X.H =>
        omI X φ η (X.pt c'.2 s.1) c'.1 (edge₄ X c'.2) (s.2, q) ⬝ᵥ v') S := by
      have h2 := (DotProductContinuousLinearMap X v').continuous.comp_continuousOn h0
      refine h2.congr fun s _ => ?_
      simp only [Function.comp_apply, Ld_apply_eq_dotProduct]
    exact h1.measurable_piecewise continuousOn_const hSm
  have hHm : Measurable fun p : ((Fin X.q → ℝ) × X.H) × (FiniteAdelicGeneralLinear₂ K N ⧸ X.U) => S.piecewise
      (fun s : (Fin X.q → ℝ) × X.H => omI X φ η (X.pt c'.2 s.1) c'.1 (edge₄ X c'.2) (s.2, p.2) ⬝ᵥ v') 0 p.1 :=
    measurable_from_prod_countable_left hq
  have hG := hHm.comp (MeasurableEquiv.prodAssoc (α := Fin X.q → ℝ) (β := X.H) (γ := FiniteAdelicGeneralLinear₂ K N ⧸ X.U)).symm.measurable
  have hsf : SFinite X.μ := by unfold Setup.μ; infer_instance
  rw [Measure.prod_restrict]
  refine hG.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem ((simp_compact X.q).measurableSet.prod hDD.1)] with p hp
  have hp2 : p.2.1 ∈ X.cone := hDD.2.1 p.2 hp.2
  simp [Set.piecewise, hS, hp.1, hp2, MeasurableEquiv.prodAssoc]

theorem rayFormFubini_holds : FubiniSimplexDomain := by
  intro hTD hH K _ _ N X D φ η hDD hη hφ c' hc v'
  obtain ⟨_, _, _, _, hP, _, hL, _, _⟩ := hH
  obtain ⟨P, hPol⟩ := (hP K N X).1
  have := ArtinGaloisProofs.StabilizerFiniteness.countable_ga_quotient X
  have hsf : SFinite X.μ := by unfold Setup.μ; infer_instance
  have hInt := ArtinGaloisProofs.OmegaIntegrability.intOn hTD hP hL K N X D φ η hDD hη hφ c'.1 (edge₄ X c'.2)
  set μΔ : Measure (Fin X.q → ℝ) := volume.restrict (Setup.simp X.q) with hμΔ
  have hfin : IsFiniteMeasure μΔ := isFiniteMeasure_restrict.2 (simp_compact X.q).measure_lt_top.ne
  set g : (Fin X.q → ℝ) × X.Z → ℂ := fun p => omI X φ η (X.pt c'.2 p.1) c'.1 (edge₄ X c'.2) p.2 ⬝ᵥ v' with hg
  have hgm : AEStronglyMeasurable g (μΔ.prod (X.μ.restrict D)) := gmeas X hTD hP hPol hφ hη c' hc v' hDD
  have key : ∃ b : X.Z → ℝ, Integrable b (X.μ.restrict D) ∧ ∀ t ∈ Setup.simp X.q,
      ∀ᵐ z ∂(X.μ.restrict D), ‖omI X φ η (X.pt c'.2 t) c'.1 (edge₄ X c'.2) z‖ ≤ b z := by
    refine (simp_compact X.q).induction_on (p := fun s => ∃ b : X.Z → ℝ, Integrable b (X.μ.restrict D) ∧
      ∀ t ∈ s, ∀ᵐ z ∂(X.μ.restrict D), ‖omI X φ η (X.pt c'.2 t) c'.1 (edge₄ X c'.2) z‖ ≤ b z) ?_ ?_ ?_ ?_
    · exact ⟨0, integrable_zero _ _ _, fun t ht => ht.elim⟩
    · rintro s u hsu ⟨b, hb, h⟩
      exact ⟨b, hb, fun t ht => h t (hsu ht)⟩
    · rintro s u ⟨b1, hb1, h1⟩ ⟨b2, hb2, h2⟩
      refine ⟨fun z => |b1 z| + |b2 z|, hb1.abs.add hb2.abs, fun t ht => ?_⟩
      rcases ht with ht | ht
      · filter_upwards [h1 t ht] with z hz
        exact hz.trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
      · filter_upwards [h2 t ht] with z hz
        exact hz.trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
    · intro t ht
      obtain ⟨b, hb, hev⟩ := ArtinGaloisProofs.OmegaIntegrability.dom X hTD hP hL hPol hφ hη c'.1 (edge₄ X c'.2) hDD
        (pt_mem X c'.2 hc t ht) 0
      refine ⟨_, mem_nhdsWithin_of_mem_nhds ((pt_cont X c'.2).continuousAt.preimage_mem_nhds hev), b, hb,
        fun s hs => ?_⟩
      filter_upwards [hs] with z hz
      simpa [norm_iteratedFDeriv_zero] using hz
  obtain ⟨b, hb, hbd⟩ := key
  have hgi : Integrable g (μΔ.prod (X.μ.restrict D)) := by
    rw [integrable_prod_iff hgm]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem (simp_compact X.q).measurableSet] with t ht
      have := (DotProductContinuousLinearMap X v').integrable_comp (hInt _ (pt_mem X c'.2 hc t ht))
      simpa only [Ld_apply_eq_dotProduct] using this
    · refine Integrable.mono' (integrable_const (‖DotProductContinuousLinearMap X v'‖ * ∫ z, b z ∂(X.μ.restrict D)))
        hgm.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem (simp_compact X.q).measurableSet] with t ht
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), ← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hb.const_mul _) ?_
      filter_upwards [hbd t ht] with z hz
      rw [hg]; dsimp only
      rw [← Ld_apply_eq_dotProduct]
      exact ((DotProductContinuousLinearMap X v').le_opNorm _).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
  refine ⟨hgi.integral_prod_right, ?_⟩
  calc ∫ t in Setup.simp X.q, (∫ z in D, omI X φ η (X.pt c'.2 t) c'.1 (edge₄ X c'.2) z ∂X.μ) ⬝ᵥ v'
      = ∫ t in Setup.simp X.q, ∫ z in D, g (t, z) ∂X.μ := by
        refine setIntegral_congr_fun (simp_compact X.q).measurableSet fun t ht => ?_
        rw [← Ld_apply_eq_dotProduct, ← (DotProductContinuousLinearMap X v').integral_comp_comm (hInt _ (pt_mem X c'.2 hc t ht))]
        simp only [Ld_apply_eq_dotProduct, hg]
    _ = ∫ z in D, (∫ t in Setup.simp X.q, g (t, z)) ∂X.μ := integral_integral_swap hgi
    _ = ∫ z in D, SimplexIntegratedIntegrand X φ η c' v' z ∂X.μ := rfl

end ArtinGaloisProofs.RayFormEdgeVectors
