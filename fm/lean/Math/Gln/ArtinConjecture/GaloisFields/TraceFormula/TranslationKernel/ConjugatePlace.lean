import Gln.ArtinConjecture.GaloisFields.TraceFormula.TranslationKernel.InfinitePart
set_option autoImplicit false
open scoped Classical
noncomputable section
open NumberField IsDedekindDomain DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.SliceCentralCharacter ArtinGaloisProofs.ThetaSpectralExpansion ArtinGaloisProofs.TranslationKernelConjugation

set_option maxHeartbeats 800000 in
theorem ArtinGalois.AutomorphicHeckeAnalysis.ThetaLocalFiniteFactorisation.kernelConjPlaceFiniteFactor_holds : ArtinGalois.AutomorphicHeckeAnalysis.ThetaLocalFiniteFactorisation.KernelConjPlaceFiniteFactor := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.ThetaLocalFiniteFactorisation.KernelConjPlaceFiniteFactor
  intro h1 h2 h3 h4 hThU h6 h7 h8 h9
  have hT := hThU h6 h7 h8 h9
  unfold ArtinGalois.SliceCentralCharacter.ForallGlobalChoices ArtinGalois.AsaiFamilyMasses.ForallTwistData at hT ⊢
  intro k _ _ k' L K _ _ hS T gc hB g n O hn
  obtain ⟨κ₀, hκ⟩ := hT k k' L K hS T gc hB g n O hn
  refine ⟨κ₀, fun κ hκ' Tw hN S t hyp304 i Φs Φi hΦ hfin v h hvS ω E hTest hDual hDist hLin hE o => ?_⟩
  have hw0 : conjOf (g.Qs v h).w ≠ (g.Qs v h).w := by rw [(g.hs v h).1]; exact h
  have hPhi := (hE o).2
  obtain ⟨b₀, hb₀⟩ := per_lin_list (g.Qs v h) (E.τ₁ o) (E.τ₂ o) (hLin o) (E.W₁ o) (E.wh o).1 (E.W₂ o) (E.wh o).2
    (ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qs v h).w (g.bar t⁻¹))
  refine ⟨sb g (g.Qs v h).w (E.τ₂ o), b₀, trp_sb_self g _ (E.τ₂ o), fun l hl x => ?_⟩
  have hloc := fun A => hb₀ A (l.map fun p => (p.1, mT g (g.Qs v h).w _ p.2)) (by
      rw [List.map_map]; exact hl)
  have hoff : IsSupportedOffS T Tw n gc 0 := fun p hp => by simp at hp
  have hsum : ∀ y, Summable fun s : g.RationalSymmetricSpaceModCenter (2 * n + 1) => S.Φ i 0 (g.act s.out.1.1 y) := by
    intro y
    obtain ⟨u, hu, hb⟩ := (hκ κ hκ' Tw hN S i 0 hoff).2 [] {y} isCompact_singleton
    exact Summable.of_norm_bounded hu fun s => hb s y rfl
  have key : (l.map fun p => p.1 * g.θ (S.Φ i 0) (x * RamanujanSelberg.finitePlaceEmbedding (conjOf (g.Qs v h).w) p.2 * t⁻¹)).sum =
      ∑' s : g.RationalSymmetricSpaceModCenter (2 * n + 1), (l.map fun p => p.1 *
        S.Φ i 0 (g.act s.out.1.1 (x * RamanujanSelberg.finitePlaceEmbedding (conjOf (g.Qs v h).w) p.2 * t⁻¹))).sum :=
    by
      unfold GlobalChoices.θ
      exact list_tsum l (fun (Y : (LocalCorrespondence.lf (conjOf (g.Qs v h).w)).G (2 * n + 1)) (s : g.RationalSymmetricSpaceModCenter (2 * n + 1)) => S.Φ i 0 (g.act s.out.1.1 (x * RamanujanSelberg.finitePlaceEmbedding (conjOf (g.Qs v h).w) Y * t⁻¹)))
        (fun p _ => hsum _)
  rw [key]
  refine (tsum_congr fun s => ?_).trans tsum_zero
  have hs0 : g.InAdelicSymmetricSpace s.out.1.1 := s.out.2
  obtain ⟨c0, Φw, vw, hfac, -⟩ := S.arch
  have hΦa : ∀ Y : (LocalCorrespondence.lf (conjOf (g.Qs v h).w)).G (2 * n + 1),
      S.Φa (g.act s.out.1.1 (x * RamanujanSelberg.finitePlaceEmbedding (conjOf (g.Qs v h).w) Y * t⁻¹)) = S.Φa (g.act s.out.1.1 (x * t⁻¹)) := by
    intro Y
    have hI := infiniteComponent_eq_of_infinitePart_eq (adelicMatrixInfinitePart_act_finiteEmbed g (g.Qs v h).w s.out.1.1 x t Y)
    rw [hfac, hfac]
    simp only [hI]
  have hne : ∀ v' : (places k).V, v' ≠ v → ∀ u : RamanujanSelberg.Pl k, u = v'.1 →
      u ≠ (g.Qs v h).w ∧ u ≠ conjOf (g.Qs v h).w := by
    intro v' hv' u hu
    rw [(g.hs v h).1, hu]
    refine ⟨fun e => hv' (Subtype.ext e), fun e => h ?_⟩
    exact ArtinGaloisProofs.g1true.conjOf_of_chosen v.2 (e ▸ v'.2)
  have hΦf : ∀ Y : (LocalCorrespondence.lf (conjOf (g.Qs v h).w)).G (2 * n + 1),
      S.Φf i 0 (g.act s.out.1.1 (x * RamanujanSelberg.finitePlaceEmbedding (conjOf (g.Qs v h).w) Y * t⁻¹)) =
        Φs v h (ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qs v h).w (g.act s.out.1.1 (x * RamanujanSelberg.finitePlaceEmbedding (conjOf (g.Qs v h).w) Y * t⁻¹))).val *
        ∏ᶠ (v' : (places k).V) (_ : v' ≠ v), (if h' : (places k).split v' then
          Φs v' h' (ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qs v' h').w (g.act s.out.1.1 (x * t⁻¹))).val
          else Φi v' h' (ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qi v' h').w (g.act s.out.1.1 (x * t⁻¹))).val) := by
    intro Y
    rw [hΦ _ (act_mem_symmetricSpace₄ g _ _ hs0), ← mul_finprod_cond_ne v (hfin _ (act_mem_symmetricSpace₄ g _ _ hs0)), dif_pos h]
    congr 1
    refine finprod_congr fun v' => finprod_congr fun hv' => ?_
    split_ifs with h'
    · have := hne v' hv' _ (g.hs v' h').1
      rw [cpt_other g _ _ _ _ Y _ this.1 this.2]
    · have := hne v' hv' _ (g.hi v' h').1
      rw [cpt_other g _ _ _ _ Y _ this.1 this.2]
  have hpt : ∀ p ∈ l, p.1 * S.Φ i 0 (g.act s.out.1.1 (x * RamanujanSelberg.finitePlaceEmbedding (conjOf (g.Qs v h).w) p.2 * t⁻¹)) =
      p.1 * ((S.Φa (g.act s.out.1.1 (x * t⁻¹)) *
        ∏ᶠ (v' : (places k).V) (_ : v' ≠ v), (if h' : (places k).split v' then
          Φs v' h' (ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qs v' h').w (g.act s.out.1.1 (x * t⁻¹))).val
          else Φi v' h' (ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qi v' h').w (g.act s.out.1.1 (x * t⁻¹))).val)) *
        (g.Qs v h).SplitTestFunctionOfWhittaker (E.W₁ o) (E.W₂ o)
          ((ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qs v h).w t⁻¹)⁻¹ * (ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qs v h).w x)⁻¹ *
            ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qs v h).w s.out.1.1 * ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qs v h).w (g.bar x) *
            mT g (g.Qs v h).w _ p.2 * ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qs v h).w (g.bar t⁻¹)).val) := by
    intro p _
    show p.1 * (S.Φa _ * S.Φf i 0 _) = _
    rw [hΦa, hΦf, cpt_w g _ _ _ _ _ hw0, congrFun hPhi]
    ring
  have h0 := hloc ((ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qs v h).w t⁻¹)⁻¹ * (ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qs v h).w x)⁻¹ *
    ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qs v h).w s.out.1.1 * ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qs v h).w (g.bar x))
  rw [List.map_map] at h0
  exact list_zero l
    (fun Y : (LocalCorrespondence.lf (conjOf (g.Qs v h).w)).G (2 * n + 1) =>
      S.Φ i 0 (g.act s.out.1.1 (x * RamanujanSelberg.finitePlaceEmbedding (conjOf (g.Qs v h).w) Y * t⁻¹)))
    (S.Φa (g.act s.out.1.1 (x * t⁻¹)) *
        ∏ᶠ (v' : (places k).V) (_ : v' ≠ v), (if h' : (places k).split v' then
          Φs v' h' (ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qs v' h').w (g.act s.out.1.1 (x * t⁻¹))).val
          else Φi v' h' (ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qi v' h').w (g.act s.out.1.1 (x * t⁻¹))).val))
    (fun Y : (LocalCorrespondence.lf (conjOf (g.Qs v h).w)).G (2 * n + 1) =>
      (g.Qs v h).SplitTestFunctionOfWhittaker (E.W₁ o) (E.W₂ o)
          ((ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qs v h).w t⁻¹)⁻¹ * (ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qs v h).w x)⁻¹ *
            ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qs v h).w s.out.1.1 * ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qs v h).w (g.bar x) *
            mT g (g.Qs v h).w _ Y * ArtinGalois.AutomorphicAnalyticInputs.cpt (g.Qs v h).w (g.bar t⁻¹)).val)
    hpt h0
