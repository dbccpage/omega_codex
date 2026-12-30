import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalValues.Main
import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.LocalValuesWithConstant
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonProducts.AbsorbFactor
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Complex Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalValueAbsorption
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue ArtinGalois.AutomorphicHeckeAnalysis.LocalValueStripIdentity ArtinGalois.AutomorphicHeckeAnalysis.SupercuspidalFamilyLocalValue ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductCommonFactor ArtinGaloisProofs.LocalValueIdentity

theorem _root_.ArtinGalois.AutomorphicHeckeAnalysis.LocalValueEpsilonFactor.xLocVal9N4_holds : ArtinGalois.AutomorphicHeckeAnalysis.LocalValueEpsilonFactor.XLocVal9N4 := by
  intro hSt hC hEl hOn hE
  unfold LocVal9N ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hB g R
  obtain ⟨n1, h1⟩ := hSt k k' L K hS T gc hB g R
  obtain ⟨n2, h2⟩ := hC k k' L K hS T gc hB g R
  obtain ⟨n3, h3⟩ := hEl k k' L K hS T gc hB g R
  obtain ⟨n4, h4⟩ := hOn k k' L K hS T gc hB g R
  obtain ⟨n5, h5⟩ := hE k k' L K hS T gc hB g R
  refine ⟨n1 + n2 + n3 + n4 + n5, fun n hn O => ?_⟩
  obtain ⟨M1, h1⟩ := h1 n (by omega) O
  obtain ⟨M2, h2⟩ := h2 n (by omega) O
  obtain ⟨M3, h3⟩ := h3 n (by omega) O
  obtain ⟨M4, h4⟩ := h4 n (by omega) O
  obtain ⟨M5, h5⟩ := h5 n (by omega) O
  refine ⟨max (max (max M1 M2) (max M3 M4)) (max M5 1), fun M₀ hM => ?_⟩
  have hM1 : M1 ≤ M₀ := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hM
  have hM2 : M2 ≤ M₀ := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hM
  have hM3 : M3 ≤ M₀ := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hM
  have hM4 : M4 ≤ M₀ := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hM
  have hM5 : M5 ≤ M₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM
  have hMo : (1 : ℝ) ≤ M₀ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM
  obtain ⟨κ1, h1⟩ := h1 M₀ hM1
  obtain ⟨κ2, h2⟩ := h2 M₀ hM2
  obtain ⟨κ3, h3⟩ := h3 M₀ hM3
  obtain ⟨κ4, h4⟩ := h4 M₀ hM4
  obtain ⟨κ5, h5⟩ := h5 M₀ hM5
  refine ⟨κ1 + κ2 + κ3 + κ4 + κ5, fun κ hκ Tw hTw S M hX hM0 hM1' r hr => ?_⟩
  have St := h1 κ (by omega) Tw hTw S M hX hM0 hM1' r hr
  have C := h2 κ (by omega) Tw hTw S M hX hM0 hM1' r hr
  have El := h3 κ (by omega) Tw hTw S M hX hM0 hM1' r hr
  have On := h4 κ (by omega) Tw hTw S M hX hM0 hM1' r hr
  have Ep := h5 κ (by omega) Tw hTw S M hX hM0 hM1' r hr
  have hϑ := th_pos R
  have hϑ1 := th_le_one R
  have hMϑ : th R / 8 ≤ M := by linarith
  have := isProbabilityMeasure_globalMeasure T Tw n gc
  obtain ⟨hCA, hCcont, hComplementaryDigitBandSum⟩ := C
  obtain ⟨hEex, hEcont, hEZ⟩ := Ep
  have := places_nonempty₂ k
  refine Exists.elim (absorb (V := (places k).V) (X := fun c : Cf (base T) r => Fin c.1 → ℝ)
    (fun v c t => AvC (W0 T Tw n gc) (th R) v c.2.1 t M) (familyEpsilonPart T gc g n r Tw M)
    (fun i c t => ∏ a, eps Tw i (c.2.1 a) (line M t a)) (fun v c t => (hCA v c t).2) hCcont hEcont hEZ
    (fun P => ∀ i μ, IsSupportedOffS T Tw n gc μ → ∀ f : ∀ v : (places k).V, grp n ((places k).split v) → ℂ,
      (∀ x, ∏ᶠ v, f v (x v) = mono (fun p => (W0 T Tw n gc).x i p x) μ) → (∀ v, (∀ p ∈ μ.support, pl p ≠ v) → f v = 1) →
      IsUniformPureDatum T Tw n gc g i f (S.Φf i μ) (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φs (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φi →
      ∀ v c t, (∀ h, SplitFamilyMeanContinues T gc g n r Tw i f M v h ((ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φs v h) c t
          (P i v c t * HvC (W0 T Tw n gc) (th R) i v (f v) c.2.1 t M)) ∧
        ∀ h, InertFamilyMeanContinues T gc g n r Tw f M v h ((ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φi v h) c t
          (P i v c t * HvC (W0 T Tw n gc) (th R) i v (f v) c.2.1 t M)) ?_)
    (fun Av' h => Exists.elim h fun εv' h' => ⟨Av', εv', h'⟩)
  intro i μ hμ f hf1 hf2 hpure v c t
  beta_reduce
  by_cases hvS : v ∈ (W0 T Tw n gc).S
  · have hfv : f v = 1 := hf2 v (fun p hp hpv => hμ p hp (by rw [hpv]; exact hvS))
    have hA := avC_S (W0 T Tw n gc) hϑ v c.2.1 t M hvS (hCA v c t).1
    have hH := hvC_S (W0 T Tw n gc) hϑ i v (f v) hfv c.2.1 t M (by linarith) hvS
    obtain ⟨hOnS, hOnI⟩ := On i μ hμ f hf1 hf2 hpure v hvS c t
    obtain ⟨hElS, hElI⟩ := El i μ hμ f hf1 hf2 hpure v hvS c t
    refine ⟨fun h => ?_, fun h => ?_⟩
    · intro a ε rr hIsL S' hPt σ₁ σb σ₂ e1 e2 e3 ω E hT hUn hdual hyp453
      rw [if_pos hvS] at hyp453
      simp only [hA, hH, one_mul, mul_one]
      exact hOnS h ((hEex i v c t).1 h) a ε rr hIsL S' hPt σ₁ σb σ₂ e1 e2 e3 ω E hT hUn hdual hyp453
        (hElS h a ε rr hIsL S' hPt σ₁ σb σ₂ e1 e2 e3 ω E hT hUn hdual hyp453)
    · intro a ε rr hIsL S' hPt σ' e1 ω E hT hUn hyp453
      simp only [hA, hH, one_mul, mul_one]
      exact hOnI h ((hEex i v c t).2 h) a ε rr hIsL S' hPt σ' e1 ω E hT hUn hyp453
        (hElI h a ε rr hIsL S' hPt σ' e1 ω E hT hUn hyp453)
  · obtain ⟨hHex, hhol⟩ := hComplementaryDigitBandSum i μ hμ f hf1 hf2 hpure v c t
    obtain ⟨hholS, hholI⟩ := hhol hvS
    obtain ⟨hstS, hstI⟩ := St i μ hμ f hf1 hf2 hpure v hvS c t
    have hAex := (hCA v c t).1
    obtain ⟨hU, hpc, hMU, hsub, hstrip, hGA, hGAe⟩ := hAex.choose_spec.choose_spec
    have hAv : AvC (W0 T Tw n gc) (th R) v c.2.1 t M = hAex.choose_spec.choose M := by
      unfold AvC; rw [dif_pos hAex]
    have hHex' : ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {u : ℂ | -th R / 8 < u.re} ∧ ∀ u : ℂ, |u.re| < th R / 8 →
        G u = ∫ x, f v (x v) * ArtinGalois.AutomorphicHeckeAnalysis.L6.LocalExponentialFactor₂ (W0 T Tw n gc) i v (ArtinGalois.AutomorphicHeckeAnalysis.L6.dz (W0 T Tw n gc) c.2.1
          (fun a => (base T).star (c.2.1 a)) ((fun a => u + t a * I), (fun a => -(u + t a * I)))) x
          ∂(W0 T Tw n gc).μK := hHex
    have hHv : HvC (W0 T Tw n gc) (th R) i v (f v) c.2.1 t M = hHex'.choose M := by
      unfold HvC; rw [dif_pos hHex']
    refine ⟨fun h => ?_, fun h => ?_⟩
    · intro a ε rr hIsL S' hPt σ₁ σb σ₂ e1 e2 e3 ω E hT hUn hdual hyp453
      rw [if_neg hvS] at hyp453
      obtain ⟨Eps, hEd, hEo, hid⟩ := hstS h a ε rr hIsL S' hPt σ₁ σb σ₂ e1 e2 e3 ω E hT hUn hdual hyp453
      have hI := hholS h a ε rr hIsL S' hPt σ₁ σb σ₂ e1 e2 e3 ω E hT hUn hdual hyp453
      have hHasEpsilonExponent₂ : Eps M = familyEpsilonPart T gc g n r Tw M i v c t := by
        have := E.prob
        obtain ⟨o₀⟩ := nonempty_of_isProbabilityMeasure E.μ
        have hy := (hEex i v c t).1 h
        obtain ⟨p, -, -, hp⟩ := hyp453
        have key := hy.choose_spec a ε rr hIsL S' hPt σ₁ σb σ₂ e1 e2 e3 (E.τ₁ o₀) (E.τ₂ o₀)
          (E.temp a ε rr hIsL o₀).1 (E.temp a ε rr hIsL o₀).2 (hdual o₀) (by rw [if_neg hvS]; exact ⟨p o₀, (hp o₀).2⟩)
        unfold familyEpsilonPart
        rw [dif_pos h, dif_pos hy, hEo o₀]
        exact key
      beta_reduce
      rw [hAv, hHv, ← hHasEpsilonExponent₂]
      have hg := glue hϑ hMϑ hI hEd hU hpc hMU hsub hstrip hGA hHex'.choose_spec.1 (fun u hu => by
        beta_reduce
        rw [hid u hu, hGAe u hu, hHex'.choose_spec.2 u hu]
        rfl)
      convert hg using 1
      ring
    · intro a ε rr hIsL S' hPt σ' e1 ω E hT hUn hyp453
      obtain ⟨Eps, hEd, hEo, hid⟩ := hstI h a ε rr hIsL S' hPt σ' e1 ω E hT hUn hyp453
      have hI := hholI h a ε rr hIsL S' hPt σ' e1 ω E hT hUn hyp453
      have hHasEpsilonExponent₂ : Eps M = familyEpsilonPart T gc g n r Tw M i v c t := by
        have := E.prob
        obtain ⟨o₀⟩ := nonempty_of_isProbabilityMeasure E.μ
        have hy := (hEex i v c t).2 h
        obtain ⟨p, -, -, hp⟩ := hyp453
        have key := hy.choose_spec a ε rr hIsL S' hPt σ' e1 (E.τ o₀) (E.temp a ε rr hIsL o₀) ⟨p o₀, (hp o₀).2⟩
        unfold familyEpsilonPart
        rw [dif_neg h, dif_pos hy, hEo o₀]
        exact key
      beta_reduce
      rw [hAv, hHv, ← hHasEpsilonExponent₂]
      have hg := glue hϑ hMϑ hI hEd hU hpc hMU hsub hstrip hGA hHex'.choose_spec.1 (fun u hu => by
        beta_reduce
        rw [hid u hu, hGAe u hu, hHex'.choose_spec.2 u hu]
        rfl)
      convert hg using 1
      ring

end ArtinGaloisProofs.LocalValueAbsorption
