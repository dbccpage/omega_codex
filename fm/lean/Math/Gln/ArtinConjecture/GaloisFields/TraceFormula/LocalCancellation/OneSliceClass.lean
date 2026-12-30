import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalCancellation.GlobalProperties
import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.AdelicToLocalBounds
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceClassKernel
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8

theorem mirabolic_lastRow_eq {x : LocalCorrespondence.LF} {r' : ℕ} {κ : x.G (r' + 1)} (h : κ ∈ ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.MirabolicSet (r' + 1)) :
    ∀ i, κ.val (Fin.last r') i = if i = Fin.last r' then 1 else 0 := by
  intro i
  rw [h (Fin.last r') i (by simp)]
  by_cases hi : i = Fin.last r'
  · subst hi; simp
  · rw [if_neg (Ne.symm hi), if_neg hi]

theorem mem_mirabolic_of_isCompactMirabolicDatum {x : LocalCorrespondence.LF} {ψ : AddChar x.K Circle} {n : ℕ} {V₀ : Set (Matrix (Fin n) (Fin n) x.K)}
    {P0 : Subgroup (x.G n)} {ψ0 : x.G n → ℂ} (hP : ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.IsCompactMirabolicDatum ψ V₀ P0 ψ0) {κ : x.G n} (hκ : κ ∈ P0) :
    κ ∈ ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.MirabolicSet n := by
  obtain ⟨O, -, hO⟩ := hP.2.1
  have : κ ∈ (P0 : Set (x.G n)) := hκ
  rw [hO] at this
  exact this.2

theorem ae_zero' {X : Type} [MeasurableSpace X] (p : X → Prop) : ∀ᵐ x ∂(0 : Measure X), p x := by
  rw [MeasureTheory.ae_zero]; exact Filter.eventually_bot

theorem le_one_of_pow_bdd {a B : ℝ} (h : ∀ m : ℕ, a ^ m ≤ B) : a ≤ 1 := by
  by_contra ha
  push_neg at ha
  obtain ⟨m, hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt ha).eventually_gt_atTop B).exists
  exact absurd (h m) (not_le.mpr hm)

theorem det_norm_one {x : LocalCorrespondence.LF} {n : ℕ} (P0 : Subgroup (x.G n)) (hc : IsCompact (P0 : Set (x.G n))) {κ : x.G n}
    (hκ : κ ∈ P0) : ‖κ.val.det‖ = 1 := by
  have hf : Continuous fun g : x.G n => ‖g.val.det‖ :=
    continuous_norm.comp (Continuous.matrix_det Units.continuous_val)
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  have hpow : ∀ (a : x.G n), a ∈ P0 → ∀ m : ℕ, ‖a.val.det‖ ^ m ≤ B := by
    intro a ha m
    have := hB (a ^ m) (P0.pow_mem ha m)
    rw [Real.norm_of_nonneg (norm_nonneg _), Units.val_pow_eq_pow_val, Matrix.det_pow, norm_pow] at this
    exact this
  have h1 : ‖κ.val.det‖ ≤ 1 := le_one_of_pow_bdd (hpow κ hκ)
  have h2 : ‖(κ⁻¹).val.det‖ ≤ 1 := le_one_of_pow_bdd (hpow κ⁻¹ (P0.inv_mem hκ))
  have hne : ‖κ.val.det‖ ≠ 0 := norm_ne_zero_iff.mpr ((κ.isUnit.map Matrix.detMonoidHom).ne_zero)
  have hinv : ‖(κ⁻¹).val.det‖ = ‖κ.val.det‖⁻¹ := by
    have hd : (κ⁻¹).val.det = (κ.val.det)⁻¹ := eq_inv_of_mul_eq_one_left (by
      rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one])
    rw [hd, norm_inv]
  rw [hinv] at h2
  have hpos : 0 < ‖κ.val.det‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
  exact le_antisymm h1 (by rwa [inv_le_one₀ hpos] at h2)

section keru
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K}

theorem ker_u (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n : ℕ) (O : ℝ) (κ : ℕ) (Tw : Tower2 k)
    (S : Sys T Tw n gc g κ O) (M : ℝ) (r' : ℕ) (hr : 2 * (r' + 1) < 2 * n + 1)
    (Gf : GlobalRankProperties (g.Z (r' + 1))) (hFP : SliceFactorisationAtPlace T gc g n O κ Tw S M r') (hRg : ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.SliceRegularityAtSystem T gc g n O κ Tw S M r')
    (hCS : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (hBL : ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.BddLoc) (hTD : ArtinGalois.AutomorphicHeckeAnalysis.KsU.TestD3) (hPE : ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.CompactMirabolicDatumExists)
    (hHP : ArtinGalois.AutomorphicHeckeAnalysis.DensityOnCountableFamily.HaarPEx) (hKS : ArtinGalois.AutomorphicHeckeAnalysis.LocalDensitySplitInert.KSpecS) (hKI : ArtinGalois.AutomorphicHeckeAnalysis.LocalDensitySplitInert.KSpecI)
    (hDX : ArtinGalois.AutomorphicHeckeAnalysis.ConditionalGenericData.DataX2) (hTr : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hCk : WeilDeligneDictionary.Checks) (hPC : ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.AddCharLocalComponents) (hPL : PsiLoc)
    (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rr)
    (P : Finset (places k).V) (v : (places k).V) (D D' : FiniteLocalData g n) (hv : v ∈ P) (hD : D.IsAdmissibleLocalData₂) (hD' : D'.IsAdmissibleLocalData₂)
    (hA : ∀ w ≠ v, D.AgreeAtPlace₂ D' w) (hb : ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.Bdd v D) (hb' : ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.Bdd v D') (c : Cf (base T) (r' + 1))
    (Sg Sg' : ValuationSlice k → Finset (RamanujanSelberg.Pl k)) (ν ν' : ValuationSlice k → Measure (ArtinGalois.Pair.Dat k)) (d d' : ValuationSlice k → ArtinGalois.Pair.Dat k → ℂ)
    (hok : HasSummableSliceSpectralData g (r' + 1) (S.Φa * D.Φ) M P Sg ν d) (hok' : HasSummableSliceSpectralData g (r' + 1) (S.Φa * D'.Φ) M P Sg' ν' d')
    (u : ValuationSlice k) (hu : ∀ w ∈ u.support, w ∈ P) (hu0 : u v = 0) :
    ∃ (S₀ : Finset (RamanujanSelberg.Pl k)) (ν₀ : Measure (ArtinGalois.Pair.Dat k)) (ℓ ℓ' : ℤ → ArtinGalois.Pair.Dat k → ℂ)
      (κ₀ LD LD' : ArtinGalois.Pair.Dat k → ℂ),
      SlicePeriodAtClass c v u Sg ν d S₀ ν₀ ℓ ∧ SlicePeriodAtClass c v u Sg' ν' d' S₀ ν₀ ℓ' ∧
      ∀ᵐ x ∂ν₀, HasSum (fun j => ℓ j x) (κ₀ x * LD x) ∧ HasSum (fun j => ℓ' j x) (κ₀ x * LD' x) ∧
        ∃ St : RamanujanSelberg.RealIsobaricSum k, IsDatumOfIsobaricSum S₀ (r' + 1) St x ∧
          (∀ h : (places k).split v, SplitLocalIdentityData g n r' M v h D D' St (LD x) (LD' x)) ∧
          (∀ h : ¬ (places k).split v, InertLocalIdentityData g n r' M v h D D' St (LD x) (LD' x)) := by
  obtain ⟨h₀, hD₀, hD₀', j₀, μ, hTinv, hμH, hμR, hprod, hprod', -, hprops, hsplit, hinert⟩ :=
    hFP P v D D' hv hD hD' hA hb hb' u hu hu0
  by_cases hz : ∀ j y, hD₀ j y = 0 ∧ hD₀' j y = 0
  · have z1 : ∀ j, slice g (2 * n + 1) (r' + 1) (S.Φa * D.Φ) M (u + Finsupp.single v j) = fun _ => 0 := by
      intro j; rw [hprod j]; funext a; rw [(hz j _).1, mul_zero]
    have z2 : ∀ j, slice g (2 * n + 1) (r' + 1) (S.Φa * D'.Φ) M (u + Finsupp.single v j) = fun _ => 0 := by
      intro j; rw [hprod' j]; funext a; rw [(hz j _).2, mul_zero]
    exact ⟨∅, 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
      slicePeriodAtClass_zero g Gf _ M c v u Sg ν d hok.1 z1 ∅, slicePeriodAtClass_zero g Gf _ M c v u Sg' ν' d' hok'.1 z2 ∅, ae_zero' _⟩
  obtain ⟨j₁, hj₁⟩ := not_forall.mp hz
  obtain ⟨y₁, hnz⟩ := not_forall.mp hj₁
  have hnz' : ∃ j y, hD₀ j y ≠ 0 ∨ hD₀' j y ≠ 0 := by
    refine ⟨j₁, y₁, ?_⟩
    by_cases h1 : hD₀ j₁ y₁ = 0
    · exact Or.inr fun h2 => hnz ⟨h1, h2⟩
    · exact Or.inl h1
  obtain ⟨S₀, hreg⟩ := hRg P v D D' hv hD hD' hA hb hb' u hu hu0 h₀ hD₀ hD₀' hprod hprod' hTinv hnz'
  have hHyp : ∀ j, ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.SobolevTestHypotheses (g.Z (r' + 1)) j S₀ (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) h₀ := fun j =>
    ⟨hreg.1, hreg.2.1, hreg.2.2.1, hTinv, hreg.2.2.2.1 j, hreg.2.2.2.2⟩
  obtain ⟨ν₀, Kx, hfin, hKm, hX0, hKi⟩ := Gf.spectralMeasure_kernel S₀ _ h₀ (hHyp Gf.jM)
  obtain ⟨hspu, hs1⟩ := slicePeriodAtClass_of_factorisation g Gf _ M c hv hu Sg ν d hok.1 hok.2 h₀ hD₀ hprod (fun j => (hprops j).1)
    (fun j => (hprops j).2.1) hreg hX0 hKm hKi
  obtain ⟨hspu', hs2⟩ := slicePeriodAtClass_of_factorisation g Gf _ M c hv hu Sg' ν' d' hok'.1 hok'.2 h₀ hD₀' hprod' (fun j => (hprops j).2.2.1)
    (fun j => (hprops j).2.2.2) hreg hX0 hKm hKi
  have hF : ∀ i, IsLocallyConstant (Sum.elim hD₀ hD₀' i) ∧ HasCompactSupport (Sum.elim hD₀ hD₀' i) := by
    rintro (j | j)
    · exact ⟨(hprops j).1, (hprops j).2.1⟩
    · exact ⟨(hprops j).2.2.1, (hprops j).2.2.2⟩
  obtain ⟨bs, bi⟩ := hBL hCS k g n v D hD hb
  obtain ⟨bs', bi'⟩ := hBL hCS k g n v D' hD' hb'
  have hTD' := hTD k g n r' v D D' hr hD hD' bs bi bs' bi'
  have hDXi := hDX.2 hTr hCk k g v r'
  have hae : ∀ᵐ x ∂ν₀, ∃ κ₀ L L' : ℂ, HasSum (fun j => Kx x (hD₀ j)) (κ₀ * L) ∧
      HasSum (fun j => Kx x (hD₀' j)) (κ₀ * L') ∧ ∃ St : RamanujanSelberg.RealIsobaricSum k, IsDatumOfIsobaricSum S₀ (r' + 1) St x ∧
        (∀ h : (places k).split v, SplitLocalIdentityData g n r' M v h D D' St L L') ∧
        (∀ h : ¬ (places k).split v, InertLocalIdentityData g n r' M v h D D' St L L') := by
    by_cases h : (places k).split v
    · obtain ⟨e, c₀, hc₀, he, hes, hiso, hek, ⟨VF, hVF, -, -, hinvF⟩, hlk⟩ := hsplit h
      obtain ⟨VT, ω, ω', E, E', hVTF, hVT, hVTc, hVTm, hH, hH', hT, hU, hlev, hu1, hT', hU', hlev', hu1'⟩ :=
        hTD'.1 h VF hVF
      have hψ := (hPL _ (r' + 1) (g.Z (r' + 1))).1 (g.Qs v h).w
      rw [(hPC k g (r' + 1) v).1 h |>.2.1] at hψ
      obtain ⟨V₀, P0, ψ0, hV₀T, hV₀, hV₀c, hV₀m, hP1, hP2⟩ := hPE _ _ hψ.1 hψ.2 r' VT hVT hVTc hVTm
      obtain ⟨μ0, hμ0⟩ := hHP _ (r' + 1) P0 hP1.1
      have hinv : ∀ (i : ℤ ⊕ ℤ) y (κ₁ κ₂ : (g.Qs v h).x.G (r' + 1)), κ₁ ∈ P0 → κ₂ ∈ P0 → κ₁.val ∈ V₀ →
          κ₂.val ∈ V₀ → Sum.elim hD₀ hD₀' i (y * ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.splitPlacePoint g v h e κ₁ κ₂) = Sum.elim hD₀ hD₀' i y := by
        intro i y κ₁ κ₂ h1 h2 h3 h4
        rcases i with j | j
        · exact (hinvF j y κ₁ κ₂ (hVTF (hV₀T h3)) (hVTF (hV₀T h4)) (mirabolic_lastRow_eq (mem_mirabolic_of_isCompactMirabolicDatum hP1 h1)) (mirabolic_lastRow_eq (mem_mirabolic_of_isCompactMirabolicDatum hP1 h2))
            (det_norm_one P0 hP1.1 h1) (det_norm_one P0 hP1.1 h2)).1
        · exact (hinvF j y κ₁ κ₂ (hVTF (hV₀T h3)) (hVTF (hV₀T h4)) (mirabolic_lastRow_eq (mem_mirabolic_of_isCompactMirabolicDatum hP1 h1)) (mirabolic_lastRow_eq (mem_mirabolic_of_isCompactMirabolicDatum hP1 h2))
            (det_norm_one P0 hP1.1 h1) (det_norm_one P0 hP1.1 h2)).2
      have hK := hKS k g v h r' a ε rr hL S₀ h₀ hHyp ν₀ Kx hfin hKm hX0 hKi e he hes hiso hek μ hμH hμR (ℤ ⊕ ℤ)
        (Sum.elim hD₀ hD₀') hF V₀ P0 ψ0 μ0 hP1 hP2 hμ0 hinv
      exact ae_localSeries_split g n r' M v h D D' a ε rr hL hD₀ hD₀' μ e he c₀ hlk
        (fun St x hX => (hDXi St S₀ x hX a ε rr hL).1 h) VT V₀ hV₀T hV₀ hV₀c hV₀m ω ω' E E' hH hH' hT hU hlev hu1
        hT' hU' hlev' hu1' hX0 hs1 hs2 hK
    · obtain ⟨c₀, hc₀, ⟨VF, hVF, -, -, hinvF⟩, hlk⟩ := hinert h
      obtain ⟨VT, ω, ω', E, E', hVTF, hVT, hVTc, hVTm, hH, hH', hT, hU, hlev, hu1, hT', hU', hlev', hu1'⟩ :=
        hTD'.2 h VF hVF
      have hψ := (hPL _ (r' + 1) (g.Z (r' + 1))).1 (g.Qi v h).w
      rw [(hPC k g (r' + 1) v).2 h] at hψ
      obtain ⟨V₀, P0, ψ0, hV₀T, hV₀, hV₀c, hV₀m, hP1, -⟩ := hPE _ _ hψ.1 hψ.2 r' VT hVT hVTc hVTm
      obtain ⟨μ0, hμ0⟩ := hHP _ (r' + 1) P0 hP1.1
      have hinv : ∀ (i : ℤ ⊕ ℤ) y (κ₁ : (g.Qi v h).x.G (r' + 1)), κ₁ ∈ P0 → κ₁.val ∈ V₀ →
          Sum.elim hD₀ hD₀' i (y * ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.inertPlacePoint g v h κ₁) = Sum.elim hD₀ hD₀' i y := by
        intro i y κ₁ h1 h3
        rcases i with j | j
        · exact (hinvF j y κ₁ (hVTF (hV₀T h3)) (mirabolic_lastRow_eq (mem_mirabolic_of_isCompactMirabolicDatum hP1 h1)) (det_norm_one P0 hP1.1 h1)).1
        · exact (hinvF j y κ₁ (hVTF (hV₀T h3)) (mirabolic_lastRow_eq (mem_mirabolic_of_isCompactMirabolicDatum hP1 h1)) (det_norm_one P0 hP1.1 h1)).2
      have hK := hKI k g v h r' a ε rr hL S₀ h₀ hHyp ν₀ Kx hfin hKm hX0 hKi μ hμH hμR (ℤ ⊕ ℤ)
        (Sum.elim hD₀ hD₀') hF V₀ P0 ψ0 μ0 hP1 hμ0 hinv
      exact ae_localSeries_inert g n r' M v h D D' a ε rr hL hD₀ hD₀' μ c₀ hlk
        (fun St x hX => (hDXi St S₀ x hX a ε rr hL).2 h) VT V₀ hV₀T hV₀ hV₀c hV₀m ω ω' E E' hH hH' hT hU hlev hu1
        hT' hU' hlev' hu1' hX0 hs1 hs2 hK
  obtain ⟨fκ, fL, fL', hfa⟩ := choose_ae hae
  exact ⟨S₀, ν₀, fun j x => Kx x (hD₀ j), fun j x => Kx x (hD₀' j), fκ, fL, fL', hspu, hspu', hfa⟩
end keru

section kers
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K}

theorem kerS_of (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n : ℕ) (O : ℝ) (κ : ℕ) (Tw : Tower2 k)
    (S : Sys T Tw n gc g κ O) (M : ℝ) (r' : ℕ) (hr : 2 * (r' + 1) < 2 * n + 1)
    (Gf : GlobalRankProperties (g.Z (r' + 1))) (hFP : SliceFactorisationAtPlace T gc g n O κ Tw S M r') (hRg : ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.SliceRegularityAtSystem T gc g n O κ Tw S M r')
    (hCS : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (hBL : ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.BddLoc) (hTD : ArtinGalois.AutomorphicHeckeAnalysis.KsU.TestD3) (hPE : ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.CompactMirabolicDatumExists)
    (hHP : ArtinGalois.AutomorphicHeckeAnalysis.DensityOnCountableFamily.HaarPEx) (hKS : ArtinGalois.AutomorphicHeckeAnalysis.LocalDensitySplitInert.KSpecS) (hKI : ArtinGalois.AutomorphicHeckeAnalysis.LocalDensitySplitInert.KSpecI)
    (hDX : ArtinGalois.AutomorphicHeckeAnalysis.ConditionalGenericData.DataX2) (hTr : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hCk : WeilDeligneDictionary.Checks) (hPC : ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.AddCharLocalComponents) (hPL : PsiLoc) :
    GlobalSliceKernel T gc g n O κ Tw S M r' := by
  intro P v D D' hv hD hD' hA hb hb' c Sg Sg' ν ν' d d' hok hok'
  obtain ⟨a, ε, rr, hL⟩ := hDX.1
  have hper : ∀ u : ValuationSlice k, ∃ (S₀ : Finset (RamanujanSelberg.Pl k)) (ν₀ : Measure (ArtinGalois.Pair.Dat k)) (ℓ ℓ' : ℤ → ArtinGalois.Pair.Dat k → ℂ)
      (κ₀ LD LD' : ArtinGalois.Pair.Dat k → ℂ),
      ((∀ w ∈ u.support, w ∈ P) → u v = 0 → SlicePeriodAtClass c v u Sg ν d S₀ ν₀ ℓ ∧ SlicePeriodAtClass c v u Sg' ν' d' S₀ ν₀ ℓ') ∧
      ∀ᵐ x ∂ν₀, HasSum (fun j => ℓ j x) (κ₀ x * LD x) ∧ HasSum (fun j => ℓ' j x) (κ₀ x * LD' x) ∧
        ∃ St : RamanujanSelberg.RealIsobaricSum k, IsDatumOfIsobaricSum S₀ (r' + 1) St x ∧
          (∀ h : (places k).split v, SplitLocalIdentityData g n r' M v h D D' St (LD x) (LD' x)) ∧
          (∀ h : ¬ (places k).split v, InertLocalIdentityData g n r' M v h D D' St (LD x) (LD' x)) := by
    intro u
    by_cases hg : (∀ w ∈ u.support, w ∈ P) ∧ u v = 0
    · obtain ⟨S₀, ν₀, ℓ, ℓ', κ₀, LD, LD', h1, h2, h3⟩ := ker_u T gc g n O κ Tw S M r' hr Gf hFP hRg hCS hBL hTD hPE
        hHP hKS hKI hDX hTr hCk hPC hPL a ε rr hL P v D D' hv hD hD' hA hb hb' c Sg Sg' ν ν' d d' hok hok' u hg.1 hg.2
      exact ⟨S₀, ν₀, ℓ, ℓ', κ₀, LD, LD', fun _ _ => ⟨h1, h2⟩, h3⟩
    · exact ⟨∅, 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
        fun h1 h2 => absurd ⟨h1, h2⟩ hg, ae_zero' _⟩
  choose S₀ ν₀ ℓ ℓ' κ₀ LD LD' hsp using hper
  exact ⟨S₀, ν₀, κ₀, LD, LD', ℓ, ℓ', fun u hu hu0 => ((hsp u).1 hu hu0).1, fun u hu hu0 => ((hsp u).1 hu hu0).2,
    fun u => (hsp u).2⟩
end kers

end ArtinGaloisProofs.SliceClassKernel
