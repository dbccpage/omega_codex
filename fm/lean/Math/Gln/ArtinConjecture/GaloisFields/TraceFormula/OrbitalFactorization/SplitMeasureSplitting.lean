import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitalFactorization.SplitLocalSection
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.SplitOrbitMeasureSplitting
open NumberField IsDedekindDomain MeasureTheory ArtinGalois.PW ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal
open scoped Classical

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

theorem agreeAwayFromPlace_sub (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) (x y : RamanujanSelberg.Ad k) (hy1 : y.1 = 0)
    (hy2 : ∀ u, u ≠ (g.Qs v h).w → u ≠ conjOf (g.Qs v h).w → y.2 u = 0) :
    ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.AgreeAwayFromPlace g v x (x - y) := by
  refine ⟨?_, fun u hu => ?_⟩
  · show x.1 = x.1 - y.1; rw [hy1, sub_zero]
  · have hT : ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v = {(g.Qs v h).w, conjOf (g.Qs v h).w} := by
      unfold ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄; rw [dif_pos h]
    rw [hT] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    show x.2 u = x.2 u - y.2 u
    rw [hy2 u hu.1 hu.2, sub_zero]

theorem apply_eq_apply_sub_SH_PH_of_blind (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) (N r : ℕ)
    (Gf : ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.KernelCoordinateDomain g N r → ℂ) (hG : ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.IsIndependentOfPlace g v Gf) (b : ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.KernelCoordinateDomain g N r) :
    Gf b = Gf (b - SplitCoordinateSection g (g.Qs v h).w N r (SplitCoordinateProjection g (g.Qs v h).w N r b)) := by
  set w := (g.Qs v h).w with hw
  apply hG
  · intro p
    apply agreeAwayFromPlace_sub g v h
    · show (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w _).1 - (g.c (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w _)).1 = 0
      rw [singleAdele_fst_eq_zero, c_fin g.c g.hc _ (singleAdele_fst_eq_zero _ _), sub_zero]
    · intro u hu1 hu2
      show (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w _).2 u - (g.c (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w _)).2 u = 0
      rw [singleAdele_snd_eq_zero_of_ne _ _ hu1, c_supp g.c g.hc _ _ _ hu2, sub_zero]
  · intro p
    apply agreeAwayFromPlace_sub g v h
    · show (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w _).1 + (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (conjOf w) _).1 = 0
      rw [singleAdele_fst_eq_zero, singleAdele_fst_eq_zero, add_zero]
    · intro u hu1 hu2
      show (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w _).2 u + (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (conjOf w) _).2 u = 0
      rw [singleAdele_snd_eq_zero_of_ne _ _ hu1, singleAdele_snd_eq_zero_of_ne _ _ hu2, add_zero]

end ArtinGaloisProofs.SplitOrbitMeasureSplitting

theorem ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.hOneSplitS_holds : ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.HOneSplitS := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.HOneSplitS
  intro k _ _ g N r v h
  have : g.μ.IsAddHaarMeasure := g.hμ.1
  have : g.μm.IsAddHaarMeasure := g.hμm.1
  have hcl := ArtinGaloisProofs.SplitOrbitMeasureSplitting.Am_closed g.c g.hc
  have : LocallyCompactSpace (ArtinGalois.SliceCentralCharacter.AntiInvariantAdeles g.c) := hcl.locallyCompactSpace
  have : SecondCountableTopology (ArtinGalois.SliceCentralCharacter.AntiInvariantAdeles g.c) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : BorelSpace (ArtinGalois.SliceCentralCharacter.AntiInvariantAdeles g.c) := inferInstanceAs (BorelSpace {x // x ∈ ArtinGalois.SliceCentralCharacter.AntiInvariantAdeles g.c})
  have : MeasureTheory.SigmaFinite (MeasureTheory.Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.InertMiddleCoordinates N r => g.μm) := inferInstance
  have : MeasureTheory.SigmaFinite (MeasureTheory.Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.OffBlockIndex N r => g.μ) := inferInstance
  have : (ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.μY g N r).IsAddHaarMeasure := by
    unfold ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.μY; exact MeasureTheory.Measure.prod.instIsAddHaarMeasure _ _
  have : SecondCountableTopology (ArtinGalois.EllipticWhittakerLocal.QL.InertMiddleCoordinates N r → ArtinGalois.SliceCentralCharacter.AntiInvariantAdeles g.c) := inferInstance
  have : SecondCountableTopology (ArtinGalois.EllipticWhittakerLocal.QL.OffBlockIndex N r → RamanujanSelberg.Ad k) := inferInstance
  have : BorelSpace (ArtinGalois.EllipticWhittakerLocal.QL.InertMiddleCoordinates N r → ArtinGalois.SliceCentralCharacter.AntiInvariantAdeles g.c) := inferInstance
  have : BorelSpace (ArtinGalois.EllipticWhittakerLocal.QL.OffBlockIndex N r → RamanujanSelberg.Ad k) := inferInstance
  have : BorelSpace (ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.KernelCoordinateDomain g N r) := Prod.borelSpace
  have : SecondCountableTopology (ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.KernelCoordinateDomain g N r) := inferInstance
  have : LocallyCompactSpace (ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.KernelCoordinateDomain g N r) := inferInstance
  have hw : (g.Qs v h).w ≠ ArtinGalois.PW.conjOf (g.Qs v h).w := by
    rw [(g.hs v h).1]; exact fun e => h e.symm
  have hne : (2 : (g.Qs v h).x.K) * (g.Qs v h).dv ≠ 0 := by
    unfold ArtinGalois.EllipticWhittakerLocal.QS.dv
    have e : (2 : (g.Qs v h).x.K) * algebraMap k (g.Qs v h).x.K g.G.δ = algebraMap k (g.Qs v h).x.K (2 * g.G.δ) := by
      rw [map_mul, map_ofNat]
    rw [e]
    exact (map_ne_zero (algebraMap k (g.Qs v h).x.K)).2 (mul_ne_zero two_ne_zero g.G.δne)
  have := (g.Qs v h).D.haar
  have : (g.Qs v h).splitQuotientMeasure.IsAddHaarMeasure := by
    unfold ArtinGalois.EllipticWhittakerLocal.QS.splitQuotientMeasure
    apply MeasureTheory.Measure.IsAddHaarMeasure.smul
    · exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (norm_pos_iff.2 hne) _)).ne'
    · exact ENNReal.ofReal_ne_top
  have : MeasureTheory.SigmaFinite (MeasureTheory.Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.InertMiddleCoordinates N r => (g.Qs v h).splitQuotientMeasure) := inferInstance
  have : MeasureTheory.SigmaFinite (MeasureTheory.Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.OffBlockIndex N r => (g.Qs v h).D.dx) := inferInstance
  have : MeasurableAdd (g.Qs v h).x.K := inferInstance
  have : MeasurableAdd (ArtinGalois.EllipticWhittakerLocal.QL.InertMiddleCoordinates N r → (g.Qs v h).x.K) := inferInstance
  have : MeasurableAdd (ArtinGalois.EllipticWhittakerLocal.QL.OffBlockIndex N r → (g.Qs v h).x.K) := inferInstance
  have : SecondCountableTopology (ArtinGalois.EllipticWhittakerLocal.QL.InertMiddleCoordinates N r → (g.Qs v h).x.K) := inferInstance
  have : SecondCountableTopology (ArtinGalois.EllipticWhittakerLocal.QL.OffBlockIndex N r → (g.Qs v h).x.K) := inferInstance
  have : BorelSpace (ArtinGalois.EllipticWhittakerLocal.QL.InertMiddleCoordinates N r → (g.Qs v h).x.K) := inferInstance
  have : BorelSpace (ArtinGalois.EllipticWhittakerLocal.QL.OffBlockIndex N r → (g.Qs v h).x.K) := inferInstance
  have : BorelSpace ((ArtinGalois.EllipticWhittakerLocal.QL.InertMiddleCoordinates N r → (g.Qs v h).x.K) × (ArtinGalois.EllipticWhittakerLocal.QL.OffBlockIndex N r → (g.Qs v h).x.K)) := Prod.borelSpace
  have : SecondCountableTopology ((ArtinGalois.EllipticWhittakerLocal.QL.InertMiddleCoordinates N r → (g.Qs v h).x.K) × (ArtinGalois.EllipticWhittakerLocal.QL.OffBlockIndex N r → (g.Qs v h).x.K)) :=
    inferInstance
  have : MeasurableAdd₂ ((ArtinGalois.EllipticWhittakerLocal.QL.InertMiddleCoordinates N r → (g.Qs v h).x.K) × (ArtinGalois.EllipticWhittakerLocal.QL.OffBlockIndex N r → (g.Qs v h).x.K)) := inferInstance
  have : ((MeasureTheory.Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.InertMiddleCoordinates N r => (g.Qs v h).splitQuotientMeasure).prod
      (MeasureTheory.Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.OffBlockIndex N r => (g.Qs v h).D.dx)).IsAddHaarMeasure :=
    MeasureTheory.Measure.prod.instIsAddHaarMeasure _ _
  have : (ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.splitKernelCoordinateMeasure (g.Qs v h) N r).IsAddHaarMeasure := by
    unfold ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.splitKernelCoordinateMeasure; exact MeasureTheory.Measure.prod.instIsAddHaarMeasure _ _
  have : BorelSpace (((ArtinGalois.EllipticWhittakerLocal.QL.InertMiddleCoordinates N r → (g.Qs v h).x.K) × (ArtinGalois.EllipticWhittakerLocal.QL.OffBlockIndex N r → (g.Qs v h).x.K)) ×
    (ArtinGalois.EllipticWhittakerLocal.QL.OffBlockIndex N r → (g.Qs v h).x.K)) := Prod.borelSpace
  obtain ⟨R, hR⟩ := ArtinGaloisProofs.SplitOrbitMeasureSplitting.fubini_integral_haar_split_of_section (ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.μY g N r) (ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.splitKernelCoordinateMeasure (g.Qs v h) N r)
    (ArtinGaloisProofs.SplitOrbitMeasureSplitting.SplitCoordinateProjection g (g.Qs v h).w N r) (ArtinGaloisProofs.SplitOrbitMeasureSplitting.SplitCoordinateSection g (g.Qs v h).w N r)
    (ArtinGaloisProofs.SplitOrbitMeasureSplitting.continuous_splitLocalProjection g _ N r) (ArtinGaloisProofs.SplitOrbitMeasureSplitting.continuous_splitLocalSection g _ N r) (ArtinGaloisProofs.SplitOrbitMeasureSplitting.PH_SH_eq_self g _ N r hw)
  exact ⟨R, fun F Gf hG => hR F Gf (ArtinGaloisProofs.SplitOrbitMeasureSplitting.apply_eq_apply_sub_SH_PH_of_blind g v h N r Gf hG)⟩
