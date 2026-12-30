import Gln.ArtinConjecture.GaloisFields.TraceFormula.RankOrbits.RationalPointsSum
import Gln.ArtinConjecture.GaloisFields.Statements.ConditionalForms.Part26
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.RankOrbits
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGaloisProofs.LowerMinorVanishing
variable {k : Fld} [NumberField k] [IsCMField k]

set_option synthInstance.maxHeartbeats 400000 in
theorem outer2 (hCD : ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs.ConjugationPreservesUnipotentIntegral) (g : GlobalChoices k) {N r : ℕ} (hcc : ∀ x, g.c (g.c x) = x) (Φ : RamanujanSelberg.G k N → ℂ)
    [SFinite ((g.Z r).μU.restrict (g.Z r).DU)]
    (hint : Integrable (HS g N r Φ) (((g.Z r).μU.restrict (g.Z r).DU).prod ((g.Z r).μU.restrict (g.Z r).DU))) :
    ∫ x, HS g N r Φ x ∂(((g.Z r).μU.restrict (g.Z r).DU).prod ((g.Z r).μU.restrict (g.Z r).DU)) = GeometricRankTerm g N r Φ := by
  rw [integral_prod _ hint]
  unfold GeometricRankTerm Fix.WhittakerCoefficientAt Fix.P
  refine integral_congr_ae ?_
  filter_upwards [hint.prod_right_ae] with x₁ hx
  exact x1_step hCD g hcc Φ x₁ hx

theorem isFin_restrict_one {X : Type} [MeasurableSpace X] (μ : Measure X) (s : Set X) (h : μ s = 1) :
    IsFiniteMeasure (μ.restrict s) := ⟨by rw [Measure.restrict_apply_univ, h]; exact ENNReal.one_lt_top⟩

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem rankOrbitUnfolding_of_conjPreservesMeasure (hUD : ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs.UnipotentMeasureDecomposition₂) (hY : ArtinGalois.AutomorphicHeckeAnalysis.StabiliserUnfolding₂.StabiliserUnfoldingENNReal) (hC2 : ArtinGalois.AutomorphicHeckeAnalysis.ConjMeasurableEmbedding.ConjPreservesMeasureEmbedding) (hCD : ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs.ConjugationPreservesUnipotentIntegral) :
    ArtinGalois.AutomorphicHeckeAnalysis.Vn.RkB := by
  intro hSC hConv hCS hUM
  have hS' := hSC
  have hC' := hConv
  unfold SysCen at hS'
  unfold ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces.Conv at hC'
  unfold ForallGlobalChoices ForallTwistData at hS' hC' ⊢
  intro k _ _ k' L K _ _ hS T gc hb g n O hn
  obtain ⟨κ1, h1⟩ := hS' k k' L K hS T gc hb g n O hn
  obtain ⟨κ2, h2⟩ := hC' k k' L K hS T gc hb g n O hn
  refine ⟨max κ1 κ2, fun κ hκ Tw hTw S i μ hoff r hr => ?_⟩
  have hr' := Finset.mem_Icc.mp hr
  have hN : 2 * r < 2 * n + 1 := by omega
  have hcc : ∀ x, g.c (g.c x) = x := (hCS k g.c g.hc).1
  have hZ := ((h1 κ (le_trans (le_max_left _ _) hκ) Tw hTw S i).2 μ)
  have hZ' : ∀ (s : RamanujanSelberg.G k (2 * n + 1)) (z : kˣ), g.InAdelicSymmetricSpace s → (z : k) * IsCMField.complexConj k z = 1 →
      S.Φ i μ (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) (principalIdele₆ z) * s) = S.Φ i μ s := fun s z hs hz => hZ s z hoff hs hz
  have hcv := h2 κ (le_trans (le_max_right _ _) hκ) Tw hTw S i μ hoff
  obtain ⟨D, hD, hD1⟩ := g.hμ.2
  have : IsFiniteMeasure (g.μ.restrict D) := isFin_restrict_one g.μ D hD1
  have : SFinite (sectionBoxMeasure g (2 * n + 1) r D) := by unfold sectionBoxMeasure; infer_instance
  have : IsFiniteMeasure ((g.Z r).μU.restrict (g.Z r).DU) := isFin_restrict_one _ _ (g.Z r).one
  have hfp : IsFiniteMeasure (((g.Z r).μU.restrict (g.Z r).DU).prod ((g.Z r).μU.restrict (g.Z r).DU)) := inferInstance
  have : SFinite (((g.Z r).μU.restrict (g.Z r).DU).prod ((g.Z r).μU.restrict (g.Z r).DU)) := inferInstance
  have e : (fun u : AdelicUpperUnipotent k (2 * n + 1) => (∑' p : GL (Fin r) k × RankSectionQuotient k (2 * n + 1) r,
      S.Φ i μ (g.act (gQ (ArtinGalois.KA.sCirc (cmComplexConjugation k) (2 * n + 1) r p.1.val)) (gQ p.2.out.1 * u.1))) *
        ((g.Z (2 * n + 1)).χ u.1)⁻¹) = fun u => RankOrbitIntegrand₂ g (2 * n + 1) r (S.Φ i μ) u.1 := by
    funext u
    unfold RankOrbitIntegrand₂
    rw [rkA g hN (S.Φ i μ) hcc hZ' u.1]
  show ∫ u in (g.Z (2 * n + 1)).DU, (∑' p : GL (Fin r) k × RankSectionQuotient k (2 * n + 1) r,
      S.Φ i μ (g.act (gQ (ArtinGalois.KA.sCirc (cmComplexConjugation k) (2 * n + 1) r p.1.val)) (gQ p.2.out.1 * u.1))) *
        ((g.Z (2 * n + 1)).χ u.1)⁻¹ ∂(g.Z (2 * n + 1)).μU = _
  rw [e]
  obtain ⟨hI, hE⟩ := outer1 hUD hY hC2 g hr'.1 hN hcc hD (S.Φ i μ) hcv hZ'
  rw [hE, outer2 hCD g hcc (S.Φ i μ) hI]

end ArtinGaloisProofs.RankOrbits
