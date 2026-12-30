import Gln.ArtinConjecture.GaloisFields.TraceFormula.UnipotentFibration.FundamentalDomain
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
open NumberField Matrix MeasureTheory
open scoped Classical Pointwise ENNReal
noncomputable section
namespace ArtinGaloisProofs.UnipotentBlockFibration
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs ArtinGaloisProofs.DiagonalConjugationMeasure
open ArtinGalois.AutomorphicHeckeAnalysis.IdentityOrbitIntegral ArtinGalois.AutomorphicHeckeAnalysis.UnfoldingTilingPieces

variable {k : Fld} [NumberField k] [IsCMField k] {N r : ℕ}

set_option maxHeartbeats 800000 in
theorem main (g : GlobalChoices k) (e : FixedAdelicUnipotent g (N - 2 * r) × SectionCoordinates₂ g (N - 2 * r) ≃ᵐ AdelicUpperUnipotent k (N - 2 * r))
    (ν : Measure (FixedAdelicUnipotent g (N - 2 * r))) (Dm : Set (FixedAdelicUnipotent g (N - 2 * r)))
    (he : IsCoord g (N - 2 * r) e) (hP : UnipotentProductMeasure g (N - 2 * r) e ν)
    (hD : IsFundamentalDomain ((FixedRationalUnipotent g (N - 2 * r)).subgroupOf (FixedAdelicUnipotent g (N - 2 * r))) Dm ν) (hD1 : ν Dm = 1)
    (h5 : (g.Z (N - 2 * r)).μU.map (fun u : AdelicUpperUnipotent k (N - 2 * r) => (u : RamanujanSelberg.G k (N - 2 * r))) =
      (νX g (N - 2 * r) 0).map (yfull (N - 2 * r) 0)) :
    ∃ E : Set (RamanujanSelberg.G k N), NullMeasurableSet (yfull N r ⁻¹' E) (νX g N r) ∧
      (∀ᵐ c ∂(νX g N r), ∑' w : MiddleBlockStabiliser k N r, E.indicator (fun _ => (1 : ℝ≥0∞)) (gQ w.1 * yfull N r c) = 1) ∧
      ∀ φ : RamanujanSelberg.G k N → ℝ≥0∞, (∀ h, StA g N r h → ∀ y, φ (h * y) = φ y) →
        AEMeasurable (fun c => φ (yfull N r c)) (νX g N r) →
        AEMeasurable (fun b => φ (ubA g N r b)) (bM g N r) ∧
          ∫⁻ c, E.indicator φ (yfull N r c) ∂(νX g N r) = ∫⁻ b, φ (ubA g N r b) ∂(bM g N r) := by
  haveI := g.hμ.1
  haveI : SigmaFinite g.μ := inferInstance
  haveI := sigmaFinite_minusMeasure g
  haveI := hP.1
  haveI := hP.2.1
  have hTh := Th_mp g e ν hP h5
  have hq1 : Measure.QuasiMeasurePreserving (Prod.fst ∘ Prod.fst)
      ((ν.prod (μY g (N - 2 * r) 0)).prod (Measure.pi fun _ : QL.OffBlockIndex N r => g.μ)) ν :=
    Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst
  refine ⟨StabiliserFundamentalDomain g N r e Dm, ?_, ?_, ?_⟩
  · have hs : yfull N r ⁻¹' StabiliserFundamentalDomain g N r e Dm = (FibrationProductCoordinates g N r e) ⁻¹' ((Prod.fst ∘ Prod.fst) ⁻¹' Dm) := by
      ext c
      exact mem_E g e Dm c
    rw [hs]
    exact (hD.nullMeasurableSet.preimage hq1).preimage hTh.quasiMeasurePreserving
  · haveI := countable_rationalUnipotent_subgroupOf (N := N) (r := r) g
    have h1 := hq1.ae (fd_ae_unique hD)
    have h2 := hTh.quasiMeasurePreserving.ae h1
    filter_upwards [h2] with c hc
    exact tile g e he Dm c hc
  · intro φ hinv hφ
    have hpt : ∀ c, φ (yfull N r c) = φ (ubA g N r (ReindexedSectionCoords g N r ((FibrationProductCoordinates g N r e c).1.2, (FibrationProductCoordinates g N r e c).2))) := fun c => by
      conv_lhs => rw [yfull_fibrationProductCoordinates g e he c]
      exact hinv _ (middleInclusion_mem_adelicStabiliser g _) _
    have hK : AEMeasurable (fun x : (FixedAdelicUnipotent g (N - 2 * r) × SectionCoordinates₂ g (N - 2 * r)) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k) =>
        φ (ubA g N r (ReindexedSectionCoords g N r (x.1.2, x.2)))) ((ν.prod (μY g (N - 2 * r) 0)).prod (Measure.pi fun _ => g.μ)) := by
      have h1 : AEMeasurable ((fun x : (FixedAdelicUnipotent g (N - 2 * r) × SectionCoordinates₂ g (N - 2 * r)) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k) =>
          φ (ubA g N r (ReindexedSectionCoords g N r (x.1.2, x.2)))) ∘ FibrationProductCoordinates g N r e) (νX g N r) := by
        have hf : ((fun x : (FixedAdelicUnipotent g (N - 2 * r) × SectionCoordinates₂ g (N - 2 * r)) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k) =>
            φ (ubA g N r (ReindexedSectionCoords g N r (x.1.2, x.2)))) ∘ FibrationProductCoordinates g N r e) = fun c => φ (yfull N r c) :=
          funext fun c => (hpt c).symm
        rw [hf]
        exact hφ
      have h2 := h1.comp_quasiMeasurePreserving (hTh.symm (FibrationProductCoordinates g N r e)).quasiMeasurePreserving
      have hf2 : ((fun x : (FixedAdelicUnipotent g (N - 2 * r) × SectionCoordinates₂ g (N - 2 * r)) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k) =>
          φ (ubA g N r (ReindexedSectionCoords g N r (x.1.2, x.2)))) ∘ FibrationProductCoordinates g N r e) ∘ (FibrationProductCoordinates g N r e).symm =
          fun x => φ (ubA g N r (ReindexedSectionCoords g N r (x.1.2, x.2))) := funext fun x => by
        simp only [Function.comp_apply, MeasurableEquiv.apply_symm_apply]
      rwa [hf2] at h2
    have hA := measurePreserving_prodAssoc ν (μY g (N - 2 * r) 0) (Measure.pi fun _ : QL.OffBlockIndex N r => g.μ)
    have hAs := hA.symm MeasurableEquiv.prodAssoc
    have hsa : ∀ q : FixedAdelicUnipotent g (N - 2 * r) × (SectionCoordinates₂ g (N - 2 * r) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)),
        (MeasurableEquiv.prodAssoc : (FixedAdelicUnipotent g (N - 2 * r) × SectionCoordinates₂ g (N - 2 * r)) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k) ≃ᵐ _).symm q =
          ((q.1, q.2.1), q.2.2) := fun q => rfl
    have hKA : AEMeasurable (fun q : FixedAdelicUnipotent g (N - 2 * r) × (SectionCoordinates₂ g (N - 2 * r) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) =>
        φ (ubA g N r (ReindexedSectionCoords g N r q.2)))
        (ν.prod ((μY g (N - 2 * r) 0).prod (Measure.pi fun _ : QL.OffBlockIndex N r => g.μ))) := by
      have h := hK.comp_quasiMeasurePreserving hAs.quasiMeasurePreserving
      have hf : ((fun x : (FixedAdelicUnipotent g (N - 2 * r) × SectionCoordinates₂ g (N - 2 * r)) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k) =>
          φ (ubA g N r (ReindexedSectionCoords g N r (x.1.2, x.2)))) ∘ ⇑(MeasurableEquiv.prodAssoc.symm)) =
          fun q : FixedAdelicUnipotent g (N - 2 * r) × (SectionCoordinates₂ g (N - 2 * r) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) => φ (ubA g N r (ReindexedSectionCoords g N r q.2)) := by
        funext q
        rw [Function.comp_apply, hsa]
      rw [hf] at h
      exact h
    have hlam : AEMeasurable (fun y => φ (ubA g N r (ReindexedSectionCoords g N r y)))
        ((μY g (N - 2 * r) 0).prod (Measure.pi fun _ : QL.OffBlockIndex N r => g.μ)) := by
      have hν0 : ν ≠ 0 := fun h => by rw [h] at hD1; simp at hD1
      haveI : (ae ν).NeBot := ae_neBot.2 hν0
      obtain ⟨p, hp⟩ := hKA.aestronglyMeasurable.prodMk_left.exists
      exact hp.aemeasurable
    have hFm := measurePreserving_sectionEquiv (N := N) (r := r) g
    refine ⟨?_, ?_⟩
    · have h3 := hlam.comp_quasiMeasurePreserving (hFm.symm (FmE g N r)).quasiMeasurePreserving
      have e2 : (fun y => φ (ubA g N r (ReindexedSectionCoords g N r y))) ∘ (FmE g N r).symm = fun b => φ (ubA g N r b) :=
        funext fun b => by
          show φ (ubA g N r (FmE g N r ((FmE g N r).symm b))) = _
          rw [MeasurableEquiv.apply_symm_apply]
      rwa [e2] at h3
    · have step1 : ∫⁻ c, (StabiliserFundamentalDomain g N r e Dm).indicator φ (yfull N r c) ∂(νX g N r) =
          ∫⁻ c, (fun x : (FixedAdelicUnipotent g (N - 2 * r) × SectionCoordinates₂ g (N - 2 * r)) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k) =>
            Dm.indicator 1 x.1.1 * φ (ubA g N r (ReindexedSectionCoords g N r (x.1.2, x.2)))) (FibrationProductCoordinates g N r e c) ∂(νX g N r) := by
        refine lintegral_congr fun c => ?_
        simp only [Set.indicator_apply, mem_E g e Dm c]
        split_ifs
        · rw [Pi.one_apply, one_mul, hpt c]
        · rw [zero_mul]
      rw [step1, hTh.lintegral_comp_emb (FibrationProductCoordinates g N r e).measurableEmbedding
          (fun x : (FixedAdelicUnipotent g (N - 2 * r) × SectionCoordinates₂ g (N - 2 * r)) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k) =>
            Dm.indicator 1 x.1.1 * φ (ubA g N r (ReindexedSectionCoords g N r (x.1.2, x.2)))),
        ← hAs.lintegral_comp_emb MeasurableEquiv.prodAssoc.symm.measurableEmbedding
          (fun x : (FixedAdelicUnipotent g (N - 2 * r) × SectionCoordinates₂ g (N - 2 * r)) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k) =>
            Dm.indicator 1 x.1.1 * φ (ubA g N r (ReindexedSectionCoords g N r (x.1.2, x.2))))]
      have hpm := lintegral_prod_mul (μ := ν) (ν := (μY g (N - 2 * r) 0).prod (Measure.pi fun _ : QL.OffBlockIndex N r => g.μ))
        (f := Dm.indicator 1) (g := fun y => φ (ubA g N r (ReindexedSectionCoords g N r y)))
        (aemeasurable_one.indicator₀ hD.nullMeasurableSet) hlam
      have hcg : ∫⁻ q, (fun x : (FixedAdelicUnipotent g (N - 2 * r) × SectionCoordinates₂ g (N - 2 * r)) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k) =>
            Dm.indicator 1 x.1.1 * φ (ubA g N r (ReindexedSectionCoords g N r (x.1.2, x.2)))) (MeasurableEquiv.prodAssoc.symm q)
            ∂(ν.prod ((μY g (N - 2 * r) 0).prod (Measure.pi fun _ : QL.OffBlockIndex N r => g.μ))) =
          ∫⁻ q, Dm.indicator 1 q.1 * φ (ubA g N r (ReindexedSectionCoords g N r q.2))
            ∂(ν.prod ((μY g (N - 2 * r) 0).prod (Measure.pi fun _ : QL.OffBlockIndex N r => g.μ))) := by
        refine lintegral_congr fun q => ?_
        rw [hsa]
      rw [hcg]
      refine hpm.trans ?_
      rw [lintegral_indicator_one₀ hD.nullMeasurableSet, hD1, one_mul]
      exact hFm.lintegral_comp_emb (FmE g N r).measurableEmbedding (fun b => φ (ubA g N r b))

end ArtinGaloisProofs.UnipotentBlockFibration

theorem ArtinGalois.AutomorphicHeckeAnalysis.UnfoldingTilingPieces.yFib_holds : ArtinGalois.AutomorphicHeckeAnalysis.UnfoldingTilingPieces.UnfoldingStabilizerDomain := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.UnfoldingTilingPieces.UnfoldingStabilizerDomain
  intro k _ _ g N r h1 h2 hcc e ν Dm he hP hD hD1 h5
  exact ArtinGaloisProofs.UnipotentBlockFibration.main g e ν Dm he hP hD hD1 h5
