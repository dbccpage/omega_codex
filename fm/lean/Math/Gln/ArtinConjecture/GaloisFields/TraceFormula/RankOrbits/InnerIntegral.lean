import Gln.ArtinConjecture.GaloisFields.TraceFormula.RankOrbits.OrbitTerms
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.RankOrbits
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGaloisProofs.LowerMinorVanishing
variable {k : Fld} [NumberField k] [IsCMField k]

def RankOrbitIntegrand₂ (g : GlobalChoices k) (N r : ℕ) (Φ : RamanujanSelberg.G k N → ℂ) (w : RamanujanSelberg.G k N) : ℂ :=
  (∑' s : RkSet g N r, Φ (g.act s.1.out.1.1 w)) * ((g.Z N).χ w)⁻¹

set_option maxHeartbeats 800000 in
theorem inner (hY : ArtinGalois.AutomorphicHeckeAnalysis.StabiliserUnfolding₂.StabiliserUnfoldingENNReal) (hC : ArtinGalois.AutomorphicHeckeAnalysis.ConjMeasurableEmbedding.ConjPreservesMeasureEmbedding) (g : GlobalChoices k) {N r : ℕ} (hr1 : 1 ≤ r) (hN : 2 * r < N)
    (hcc : ∀ x, g.c (g.c x) = x) {D : Set (RamanujanSelberg.Ad k)} (hD : IsAddFundamentalDomain (kA k) D g.μ) (Φ : RamanujanSelberg.G k N → ℂ)
    (hZ : ∀ (s : RamanujanSelberg.G k N) (z : kˣ), g.InAdelicSymmetricSpace s → (z : k) * IsCMField.complexConj k z = 1 → Φ (RamanujanSelberg.blockScalarDiagonal N (principalIdele₆ z) * s) = Φ s)
    (x₁ x₃ : AdelicUpperUnipotent k r)
    (hm : ∀ p : GL (Fin r) k × RankSectionQuotient k N r, AEStronglyMeasurable
      (fun c => rankOrbitIntegrand g N r Φ p.1 (dg N r (x₁ : RamanujanSelberg.G k r) x₃) (gQ p.2.out.1 * yfull N r c)) (sectionBoxMeasure g N r D))
    (hf : ∫⁻ c, ∑' p : GL (Fin r) k × RankSectionQuotient k N r,
      ‖rankOrbitIntegrand g N r Φ p.1 (dg N r (x₁ : RamanujanSelberg.G k r) x₃) (gQ p.2.out.1 * yfull N r c)‖ₑ ∂(sectionBoxMeasure g N r D) ≠ ∞) :
    ∫ c, RankOrbitIntegrand₂ g N r Φ (yfull N r c * dg N r (x₁ : RamanujanSelberg.G k r) x₃) ∂(sectionBoxMeasure g N r D) =
      ∑' a : GL (Fin r) k, g.H N r Φ ab ((g.bar (x₃ : RamanujanSelberg.G k r))⁻¹ *
        Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) a * (x₁ : RamanujanSelberg.G k r)) *
          (((g.Z r).χ x₁)⁻¹ * ((g.Z r).χ x₃)⁻¹) := by
  have := countable_GL (k := k) r
  have := countable_rankSectionQuotient (k := k) N r
  have hF : (fun c => RankOrbitIntegrand₂ g N r Φ (yfull N r c * dg N r (x₁ : RamanujanSelberg.G k r) x₃)) =
      fun c => ∑' p : GL (Fin r) k × RankSectionQuotient k N r, rankOrbitIntegrand g N r Φ p.1 (dg N r (x₁ : RamanujanSelberg.G k r) x₃) (gQ p.2.out.1 * yfull N r c) := by
    funext c
    unfold RankOrbitIntegrand₂
    rw [rkA g hN Φ hcc hZ, ← tsum_mul_right]
    exact tsum_congr fun p => orbitTerm_eq_rankOrbitIntegrand g Φ p.1 p.2 x₁ x₃ c
  rw [hF]
  refine (int_tsum_prod (sectionBoxMeasure g N r D) _ hm hf).trans ?_
  refine tsum_congr fun a => a_term hY hC g hr1 hN hcc hD Φ a x₁ x₃ (fun q => hm (a, q)) ?_
  refine ne_top_of_le_ne_top hf (lintegral_mono fun c => ?_)
  exact ENNReal.tsum_comp_le_tsum_of_injective (fun q q' h => (Prod.mk.inj h).2)
    (fun p : GL (Fin r) k × RankSectionQuotient k N r => ‖rankOrbitIntegrand g N r Φ p.1 (dg N r (x₁ : RamanujanSelberg.G k r) x₃) (gQ p.2.out.1 * yfull N r c)‖ₑ)

end ArtinGaloisProofs.RankOrbits
