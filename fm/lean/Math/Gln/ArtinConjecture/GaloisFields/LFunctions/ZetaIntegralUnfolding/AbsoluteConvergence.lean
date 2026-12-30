import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralUnfolding.RaysMeasurable
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Filter
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ThetaIntegralUnfolding
open ArtinGalois.Z

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

lemma term_ne_left (X : Setup K N) (φ : Setup.Test (K := K) (N := N)) (η' : X.ValuedDifferentialForm X.q') (η : X.ValuedDifferentialForm X.q) (s : ℂ)
    (l : GL (Fin N) K) (w : X.Z × X.Z) (h : term X φ η' η s l w ≠ 0) : η' w.1.1 w.1.2.out ≠ 0 := by
  intro h0; apply h; unfold term; rw [h0, ker_zero_left]; simp

lemma term_ne_right (X : Setup K N) (φ : Setup.Test (K := K) (N := N)) (η' : X.ValuedDifferentialForm X.q') (η : X.ValuedDifferentialForm X.q) (s : ℂ)
    (l : GL (Fin N) K) (w : X.Z × X.Z) (h : term X φ η' η s l w ≠ 0) : η w.2.1 w.2.2.out ≠ 0 := by
  intro h0; apply h; unfold term; rw [h0, ker_zero_right]; simp

lemma absoluteConvergence_Sp_ne (X : Setup K N) (φ : Setup.Test (K := K) (N := N)) (η' : X.ValuedDifferentialForm X.q') (η : X.ValuedDifferentialForm X.q) (s : ℂ)
    (w : X.Z × X.Z) (h : TruncatedTermNormSum X φ η' η s w ≠ 0) : w ∈ Ccc X ∧ ∃ l, term X φ η' η s l w ≠ 0 := by
  obtain ⟨l, hl⟩ := not_forall.1 (fun h' => h (ENNReal.tsum_eq_zero.2 h'))
  have hw : w ∈ Ccc X := by
    by_contra hn
    exact hl (by rw [Set.indicator_of_notMem hn, enorm_zero])
  rw [Set.indicator_of_mem hw] at hl
  exact ⟨hw, l, fun h0 => hl (by rw [h0, enorm_zero])⟩

theorem absT_of_split (hC : Cnt) (hK : KerCont) (hD : Dens) (hM : ConeModulusInvariance) (hA : AdelicDetProperties) (hQL : QuotientUnfoldingLintegral) (hDL : TermNormSumLeftDensity)
    (hLB : LatticeSumCompactBound) : TermNormSumIntegrable := by
  intro K _ _ N X D η' η hFD hη' hη φ hφ
  obtain ⟨C', A', hC'k, hC'c, hsu'⟩ := hη'.cpt
  obtain ⟨C, A, hCk, hCc, hsu⟩ := hη.cpt
  obtain ⟨hk1, hc1⟩ := isCompact_dir_image_and_subset_cone X hC'k hC'c
  obtain ⟨hk2, hc2⟩ := isCompact_dir_image_and_subset_cone X hCk hCc
  obtain ⟨r, hr⟩ := hLB K N X η' η hη' hη φ hφ _ _ A' A hk1 hc1 hk2 hc2
  refine ⟨r, fun s hs => ?_⟩
  have hc := hC K N X
  have := measurableSingletonClass_levelQuotient X
  have hsf : SFinite X.μ := by unfold Setup.μ; infer_instance
  have hMs := measurableSet_Mset X hc
  have hE1 : MeasurableSet (Ray X (dir X '' C') A' ∩ DeterminantSlab₃ X) := (ray_meas X hk1.isClosed A').inter hMs
  have hE2 : MeasurableSet (Ray X (dir X '' C) A) := ray_meas X hk2.isClosed A
  have hSm := Sp_measurability_of_kerCont hC hK X φ η' η hη' hη s
  have hSm2 : Measurable (Function.uncurry fun z z'' : X.Z => TruncatedTermNormSum X φ η' η s (z, z'')) :=
    hSm.comp (measurable_fst.prodMk measurable_snd)
  have hsl := measurableSet_slab₅ X hc D hFD.1
  have s1 : ∫⁻ w in X.slab D ×ˢ D, ∑' l, ‖term X φ η' η s l w‖ₑ ∂(X.μ.prod X.μ) =
      ∫⁻ z in X.slab D, ∫⁻ z'' in D, TruncatedTermNormSum X φ η' η s (z, z'') ∂X.μ ∂X.μ := by
    rw [setLIntegral_congr_fun (hsl.prod hFD.1)
      (fun w hw => (compactDirections_Sp_eq X φ η' η s w ⟨hFD.2.1 _ hw.1.1, hFD.2.1 _ hw.2⟩).symm)]
    rw [← Measure.prod_restrict, lintegral_prod _ hSm.aemeasurable]
  have s2 : ∀ z, ∫⁻ z'' in D, TruncatedTermNormSum X φ η' η s (z, z'') ∂X.μ ≤
      ∫⁻ z'' in Ray X (dir X '' C) A, TruncatedTermNormSum X φ η' η s (z, z'') ∂X.μ := by
    intro z
    refine fold hQL X D hFD _ hE2 (fun w hw => hw.1) (fun z'' => TruncatedTermNormSum X φ η' η s (z, z'')) (hSm.comp measurable_prodMk_left)
      (fun g z'' hz'' => inv2 hD hM hA X hφ η' hη s z z'' hz'' g) ?_
    intro z'' _ h0
    obtain ⟨hw, l, hl⟩ := absoluteConvergence_Sp_ne X φ η' η s (z, z'') h0
    exact back X η C A hsu hCc z'' hw.2 (term_ne_right X φ η' η s l (z, z'') hl)
  have s4 : ∀ z'', ∫⁻ z in X.slab D, TruncatedTermNormSum X φ η' η s (z, z'') ∂X.μ ≤
      ∫⁻ z in Ray X (dir X '' C') A' ∩ DeterminantSlab₃ X, TruncatedTermNormSum X φ η' η s (z, z'') ∂X.μ := by
    intro z''
    have e1 : ∫⁻ z in X.slab D, TruncatedTermNormSum X φ η' η s (z, z'') ∂X.μ =
        ∫⁻ z in D, (DeterminantSlab₃ X).indicator (fun z => TruncatedTermNormSum X φ η' η s (z, z'')) z ∂X.μ := by
      rw [lintegral_indicator hMs, Measure.restrict_restrict hMs,
        show DeterminantSlab₃ X ∩ D = X.slab D from Set.ext fun z => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩]
    rw [e1]
    refine (fold hQL X D hFD _ hE1 (fun w hw => hw.1.1) ((DeterminantSlab₃ X).indicator (fun z => TruncatedTermNormSum X φ η' η s (z, z''))) 
      ((hSm.comp (measurable_id.prodMk measurable_const)).indicator hMs) ?_ ?_).trans (le_of_eq ?_)
    · intro g z hz
      have hm : (X.act g z.1, iK K N g • z.2) ∈ DeterminantSlab₃ X ↔ z ∈ DeterminantSlab₃ X := by
        show (1 ≤ X.m _ ∧ X.m _ ≤ _) ↔ (1 ≤ X.m z ∧ X.m z ≤ _)
        rw [m_T hM hA X g z hz]
      by_cases hmz : z ∈ DeterminantSlab₃ X
      · rw [Set.indicator_of_mem (hm.2 hmz), Set.indicator_of_mem hmz]
        by_cases hz'' : z''.1 ∈ X.cone
        · rw [compactDirections_Sp_eq X φ η' η s ((X.act g z.1, iK K N g • z.2), z'') ⟨ArtinGaloisProofs.z6quo.act_cone X g hz, hz''⟩,
            compactDirections_Sp_eq X φ η' η s (z, z'') ⟨hz, hz''⟩]
          exact hDL K N X η' η hη' hη φ hφ s g z z'' hz hz''
        · rw [compactDirections_Sp_zero X φ η' η s ((X.act g z.1, iK K N g • z.2), z'') (fun h => hz'' h.2),
            compactDirections_Sp_zero X φ η' η s (z, z'') (fun h => hz'' h.2), mul_zero]
      · rw [Set.indicator_of_notMem (fun h => hmz (hm.1 h)), Set.indicator_of_notMem hmz, mul_zero]
    · intro z hzD h0
      have hmz : z ∈ DeterminantSlab₃ X := by
        by_contra hn; exact h0 (Set.indicator_of_notMem hn _)
      rw [Set.indicator_of_mem hmz] at h0
      obtain ⟨hw, l, hl⟩ := absoluteConvergence_Sp_ne X φ η' η s (z, z'') h0
      obtain ⟨g, hg⟩ := back X η' C' A' hsu' hC'c z hw.1 (term_ne_left X φ η' η s l (z, z'') hl)
      refine ⟨g, hg, ?_⟩
      show 1 ≤ X.m _ ∧ X.m _ ≤ _
      rw [m_T hM hA X g z hw.1]
      exact hmz
    · exact setLIntegral_congr_fun hE1 (fun z hz => Set.indicator_of_mem hz.2 _)
  calc ∫⁻ w in X.slab D ×ˢ D, ∑' l, ‖term X φ η' η s l w‖ₑ ∂(X.μ.prod X.μ)
      = ∫⁻ z in X.slab D, ∫⁻ z'' in D, TruncatedTermNormSum X φ η' η s (z, z'') ∂X.μ ∂X.μ := s1
    _ ≤ ∫⁻ z in X.slab D, ∫⁻ z'' in Ray X (dir X '' C) A, TruncatedTermNormSum X φ η' η s (z, z'') ∂X.μ ∂X.μ :=
        lintegral_mono fun z => s2 z
    _ = ∫⁻ z'' in Ray X (dir X '' C) A, ∫⁻ z in X.slab D, TruncatedTermNormSum X φ η' η s (z, z'') ∂X.μ ∂X.μ :=
        lintegral_lintegral_swap hSm2.aemeasurable
    _ ≤ ∫⁻ z'' in Ray X (dir X '' C) A, ∫⁻ z in Ray X (dir X '' C') A' ∩ DeterminantSlab₃ X, TruncatedTermNormSum X φ η' η s (z, z'') ∂X.μ ∂X.μ :=
        lintegral_mono fun z'' => s4 z''
    _ = ∫⁻ z in Ray X (dir X '' C') A' ∩ DeterminantSlab₃ X, ∫⁻ z'' in Ray X (dir X '' C) A, TruncatedTermNormSum X φ η' η s (z, z'') ∂X.μ ∂X.μ :=
        (lintegral_lintegral_swap hSm2.aemeasurable).symm
    _ = ∫⁻ w in (Ray X (dir X '' C') A' ∩ DeterminantSlab₃ X) ×ˢ Ray X (dir X '' C) A, TruncatedTermNormSum X φ η' η s w ∂(X.μ.prod X.μ) := by
        rw [← Measure.prod_restrict, lintegral_prod _ hSm.aemeasurable]
    _ = ∫⁻ w in (Ray X (dir X '' C') A' ∩ DeterminantSlab₃ X) ×ˢ Ray X (dir X '' C) A, ∑' l, ‖term X φ η' η s l w‖ₑ
          ∂(X.μ.prod X.μ) :=
        setLIntegral_congr_fun (hE1.prod hE2) (fun w hw => compactDirections_Sp_eq X φ η' η s w ⟨hw.1.1.1, hw.2.1⟩)
    _ < ⊤ := hr s hs

end ArtinGaloisProofs.ThetaIntegralUnfolding
