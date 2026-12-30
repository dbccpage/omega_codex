import Gln.ArtinConjecture.GaloisFields.TraceFormula.TranslationKernel.Components
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.Sp ArtinGalois.AutomorphicHeckeAnalysis.HasSobolevSmoothness

set_option maxHeartbeats 800000 in
theorem ArtinGalois.AutomorphicHeckeAnalysis.ThetaLocalFiniteFactorisation.kerW2_holds : ArtinGalois.AutomorphicHeckeAnalysis.ThetaLocalFiniteFactorisation.ThetaTranslatesFiniteFactorization := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.ThetaLocalFiniteFactorisation.ThetaTranslatesFiniteFactorization
  intro hSC hSL hST hU hThU hIn hSubgroupTreeOfCharts hSat hFam
  have hT := hThU hIn hSubgroupTreeOfCharts hSat hFam
  unfold ForallGlobalChoices at hT ⊢
  unfold ForallTwistData at hT ⊢
  intro k _ _ k' L K _ _ hS T gc hB g n O hn
  obtain ⟨κ₀, hκ⟩ := hT k k' L K hS T gc hB g n O hn
  refine ⟨κ₀, fun κ hκ' Tw hTw S t hOk i Φs Φi hfac hfin v h hvS ω E hTest hDual hDist hPer hE o => ?_⟩
  have hCS : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd := ArtinGalois.BaseChangeLemmaOfInputs.tConj_holds
  have hw : (g.Qs v h).w = v.1 := (g.hs v h).1
  have hsplit : conjOf (g.Qs v h).w ≠ (g.Qs v h).w := by rw [hw]; exact h
  obtain ⟨-, hPhi⟩ := hE o
  obtain ⟨a₀, ha₀⟩ := ArtinGaloisProofs.WhittakerKernelExpansion.local_key (g.Qs v h) (E.τ₁ o) (E.τ₂ o) (hDist o) (hPer o)
    (E.wh o).1 (E.wh o).2 (cpt (g.Qs v h).w t)
  refine ⟨a₀, fun l hl x => ?_⟩
  obtain ⟨-, hbd⟩ := hκ κ hκ' Tw hTw S i 0 (by unfold IsSupportedOffS; intro p hp; simp at hp)
  have hsumm : ∀ y : RamanujanSelberg.G k (2 * n + 1),
      Summable (fun s : g.RationalSymmetricSpaceModCenter (2 * n + 1) => S.Φ i 0 (g.act s.out.1.1 y)) := by
    intro y
    obtain ⟨u, hu, hle⟩ := hbd [] {y} isCompact_singleton
    exact Summable.of_norm_bounded hu (fun s => hle s y rfl)
  let P : (places k).V → RamanujanSelberg.G k (2 * n + 1) → ℂ := fun v' z =>
    if h' : (places k).split v' then Φs v' h' (cpt (g.Qs v' h').w z).val else Φi v' h' (cpt (g.Qi v' h').w z).val
  have hfac' : ∀ z, g.InAdelicSymmetricSpace z → S.Φf i 0 z = ∏ᶠ v', P v' z := hfac
  have hfin' : ∀ z, g.InAdelicSymmetricSpace z → (Function.mulSupport fun v' => P v' z).Finite := hfin
  have hPv : ∀ z, P v z = Φs v h (cpt (g.Qs v h).w z).val := fun z => dif_pos h
  have hpt : ∀ s : g.RationalSymmetricSpaceModCenter (2 * n + 1),
      (l.map fun p => p.1 * S.Φ i 0 (g.act s.out.1.1 (x * RamanujanSelberg.finitePlaceEmbedding (g.Qs v h).w p.2 * t⁻¹))).sum = 0 := by
    intro s
    have hs₀ : g.InAdelicSymmetricSpace s.out.1.1 := s.out.2
    set s₀ := s.out.1.1
    have hInS : ∀ y, g.InAdelicSymmetricSpace (g.act s₀ y) := fun y => ArtinGaloisProofs.a12_l7n_exp7.act_mem_symmetricSpace g hCS hs₀ y
    set z₁ := g.act s₀ (x * t⁻¹)
    set M := (cpt (g.Qs v h).w x)⁻¹ * cpt (g.Qs v h).w s₀ * cpt (g.Qs v h).w (g.bar x) *
      cpt (g.Qs v h).w (g.bar t⁻¹)
    set R := ∏ᶠ (v') (_ : v' ≠ v), P v' z₁
    have hother : ∀ Y, ∀ v', v' ≠ v → P v' (g.act s₀ (x * RamanujanSelberg.finitePlaceEmbedding (g.Qs v h).w Y * t⁻¹)) = P v' z₁ := by
      intro Y v' hv'
      have hne : v'.1 ≠ v.1 := fun e => hv' (Subtype.ext e)
      have hne' : conjOf v'.1 ≠ v.1 := by
        intro e
        have c1 : Chosen (conjOf v'.1) := e ▸ v.2
        have c2 := ArtinGaloisProofs.g1true.conjOf_of_chosen v'.2 c1
        exact hne (c2 ▸ e)
      simp only [P]
      split_ifs with h'
      · rw [ArtinGaloisProofs.WhittakerKernelExpansion.cpt_other hCS g _ _ (by rw [(g.hs v' h').1, hw]; exact hne)
          (by rw [(g.hs v' h').1, hw]; exact hne')]
      · rw [ArtinGaloisProofs.WhittakerKernelExpansion.cpt_other hCS g _ _ (by rw [(g.hi v' h').1, hw]; exact hne)
          (by rw [(g.hi v' h').1, hw]; exact hne')]
    have hval : ∀ Y, S.Φ i 0 (g.act s₀ (x * RamanujanSelberg.finitePlaceEmbedding (g.Qs v h).w Y * t⁻¹)) =
        S.Φa z₁ * R * (g.Qs v h).SplitTestFunctionOfWhittaker (E.W₁ o) (E.W₂ o) (cpt (g.Qs v h).w t * Y⁻¹ * M).val := by
      intro Y
      have hz := hInS (x * RamanujanSelberg.finitePlaceEmbedding (g.Qs v h).w Y * t⁻¹)
      show S.Φa _ * S.Φf i 0 _ = _
      rw [ArtinGaloisProofs.WhittakerKernelExpansion.arch_eq S.arch g, hfac' _ hz, ArtinGaloisProofs.WhittakerKernelExpansion.finprod_split _ v (hfin' _ hz),
        ArtinGaloisProofs.WhittakerKernelExpansion.finprod_ne_congr _ (fun v' => P v' z₁) v (hother Y), hPv,
        ArtinGaloisProofs.WhittakerKernelExpansion.cpt_w hCS g _ hsplit, congrFun hPhi]
      ring
    have e : (l.map fun p => p.1 * S.Φ i 0 (g.act s₀ (x * RamanujanSelberg.finitePlaceEmbedding (g.Qs v h).w p.2 * t⁻¹))) =
        l.map fun p => (S.Φa z₁ * R) *
          (p.1 * (g.Qs v h).SplitTestFunctionOfWhittaker (E.W₁ o) (E.W₂ o) (cpt (g.Qs v h).w t * p.2⁻¹ * M).val) :=
      List.map_congr_left fun p _ => by rw [hval p.2]; ring
    rw [e, List.sum_map_mul_left, ha₀ l hl M, mul_zero]
  have hsum := (ArtinGaloisProofs.WhittakerKernelExpansion.list_tsum l (fun p => p.1)
    (fun p (s : g.RationalSymmetricSpaceModCenter (2 * n + 1)) => S.Φ i 0 (g.act s.out.1.1 (x * RamanujanSelberg.finitePlaceEmbedding (g.Qs v h).w p.2 * t⁻¹)))
    (fun p _ => hsumm _)).2
  refine hsum.trans ?_
  refine (tsum_congr fun s => ?_).trans tsum_zero
  exact hpt s
