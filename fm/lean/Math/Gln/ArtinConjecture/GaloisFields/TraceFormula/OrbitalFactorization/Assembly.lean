import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.FactorizationMeasure
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Topology Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.OrbitalKernelFactorization
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace

variable {k : Fld} [NumberField k] [IsCMField k]

theorem H_eq (g : GlobalChoices k) (N r : ℕ) (Φ : RamanujanSelberg.G k N → ℂ) (a : RamanujanSelberg.G k r) :
    g.H N r Φ ab a = ((ab a : ℝ) : ℂ) ^ (((N : ℂ) - r - 1) / 2) * ∫ b, GlobalKernelIntegrand g N r Φ a b ∂μY g N r := rfl

theorem det_map_norm {K₁ K₂ : Type} [NormedField K₁] [NormedField K₂] (e : K₁ ≃+* K₂) (he : ∀ y, ‖e y‖ = ‖y‖) {r : ℕ}
    (x : GL (Fin r) K₁) : ‖(Matrix.GeneralLinearGroup.map e.toRingHom x).val.det‖ = ‖x.val.det‖ := by
  have : (Matrix.GeneralLinearGroup.map e.toRingHom x).val = x.val.map e := rfl
  rw [this, ← RingEquiv.coe_toRingHom, ← RingHom.mapMatrix_apply, ← RingHom.map_det, RingEquiv.coe_toRingHom, he]

theorem factB (h1 : HOneSplitS) (h2 : HOneSplitI) (h3 : HIntSplitS) (h4 : HIntSplitI) (h5 : SplitLocalIntegralProportional) (h6 : HAbSplit)
    {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n : ℕ) (O : ℝ) (κ : ℕ) (Tw : Tower2 k)
    (S : Sys T Tw n gc g κ O) (M : ℝ) (r' : ℕ) (hr : 2 * (r' + 1) < 2 * n + 1) :
    ArtinGalois.AutomorphicHeckeAnalysis.IsometricOrbitalFactorisation.HFactB T gc g n O κ Tw S M r' := by
  intro v D D' hD hD' hAt
  by_cases hv : (places k).split v
  · obtain ⟨e, Gf, he1, he2, he3, he4, he5, hGb, hGi, hI⟩ :=
      h3 k k' L K hS T gc g n O κ Tw S (r' + 1) hr v hv D D' hD hD' hAt
    obtain ⟨Rf, hR⟩ := h1 k g (2 * n + 1) (r' + 1) v hv
    obtain ⟨C, hC0, hC⟩ := h5 g.G (g.Qs v hv) (2 * n + 1) (r' + 1) hr
    obtain ⟨P, hPi, hPs, -⟩ := h6 k g (r' + 1) v ((((2 * n + 1 : ℕ) : ℂ) - ((r' + 1 : ℕ) : ℂ) - 1) / 2)
    refine ⟨fun a => P a * Rf (Gf a) / C, ?_, fun h => ⟨e, he1, he2, he3, he4, fun a => ?_⟩, fun h => absurd hv h⟩
    · intro w hw y a
      simp only [hPi w hw y a, hGi w hw y a]
    · have key : ∀ D₁ : FiniteLocalData g n, (∀ b, GlobalKernelIntegrand g (2 * n + 1) (r' + 1) (S.Φa * D₁.Φ) a b =
          SplitLocalIntegrand (g.Qs v hv) (2 * n + 1) (r' + 1) (D₁.Φs v hv) (cpt (g.Qs v hv).w a)
            (Matrix.GeneralLinearGroup.map e.toRingHom (cpt (conjOf (g.Qs v hv).w) a)) (prS g v hv b) * Gf a b) →
          g.H (2 * n + 1) (r' + 1) (S.Φa * D₁.Φ) ab a = P a * Rf (Gf a) / C * (g.Qs v h).SplitSliceIntegral (2 * n + 1) (r' + 1)
            (D₁.Φs v h) (cpt (g.Qs v h).w a) (Matrix.GeneralLinearGroup.map e.toRingHom (cpt (conjOf (g.Qs v h).w) a)) := by
        intro D₁ hD₁
        rw [H_eq, integral_congr_ae (Filter.Eventually.of_forall hD₁), hR _ _ (hGb a), hC, hPs hv a,
          det_map_norm e he3]
        field_simp
      exact ⟨key D (fun b => (hI a b).1), key D' (fun b => (hI a b).2)⟩
  · obtain ⟨Gf, hGb, hGi, hI⟩ := h4 k k' L K hS T gc g n O κ Tw S (r' + 1) hr v hv D D' hD hD' hAt
    obtain ⟨Rf, hR⟩ := h2 k g (2 * n + 1) (r' + 1) v hv
    obtain ⟨P, hPi, -, hPi'⟩ := h6 k g (r' + 1) v ((((2 * n + 1 : ℕ) : ℂ) - ((r' + 1 : ℕ) : ℂ) - 1) / 2)
    refine ⟨fun a => P a * Rf (Gf a), ?_, fun h => absurd h hv, fun h a => ?_⟩
    · intro w hw y a
      simp only [hPi w hw y a, hGi w hw y a]
    · have key : ∀ D₁ : FiniteLocalData g n, (∀ b, GlobalKernelIntegrand g (2 * n + 1) (r' + 1) (S.Φa * D₁.Φ) a b =
          InertLocalIntegrand (g.Qi v hv) (2 * n + 1) (r' + 1) (D₁.Φi v hv) (cpt (g.Qi v hv).w a) (prI g v hv b) * Gf a b) →
          g.H (2 * n + 1) (r' + 1) (S.Φa * D₁.Φ) ab a = P a * Rf (Gf a) * (g.Qi v h).InertSliceIntegral (2 * n + 1) (r' + 1)
            (D₁.Φi v h) (cpt (g.Qi v h).w a) := by
        intro D₁ hD₁
        rw [H_eq, integral_congr_ae (Filter.Eventually.of_forall hD₁), hR _ _ (hGb a), hPi' hv a]
        have e4 : ∀ p x i rf : ℂ, p * x * (i * rf) = p * rf * (x * i) := fun _ _ _ _ => by ring
        exact e4 _ _ _ _
      exact ⟨key D (fun b => (hI a b).1), key D' (fun b => (hI a b).2)⟩

end ArtinGaloisProofs.OrbitalKernelFactorization
