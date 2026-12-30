import Gln.ArtinConjecture.GaloisFields.TraceFormula.RankOrbits.SliceFinite
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.RankOrbits
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGaloisProofs.LowerMinorVanishing
variable {k : Fld} [NumberField k] [IsCMField k]

def HS (g : GlobalChoices k) (N r : ℕ) (Φ : RamanujanSelberg.G k N → ℂ) (x : AdelicUpperUnipotent k r × AdelicUpperUnipotent k r) : ℂ :=
  ∑' a : GL (Fin r) k, g.H N r Φ ab ((g.bar (x.2 : RamanujanSelberg.G k r))⁻¹ *
    Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) a * (x.1 : RamanujanSelberg.G k r)) *
      (((g.Z r).χ x.1)⁻¹ * ((g.Z r).χ x.2)⁻¹)

set_option maxHeartbeats 800000 in
theorem outer1 (hUD : ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs.UnipotentMeasureDecomposition₂) (hY : ArtinGalois.AutomorphicHeckeAnalysis.StabiliserUnfolding₂.StabiliserUnfoldingENNReal) (hC2 : ArtinGalois.AutomorphicHeckeAnalysis.ConjMeasurableEmbedding.ConjPreservesMeasureEmbedding) (g : GlobalChoices k) {N r : ℕ}
    (hr1 : 1 ≤ r) (hN : 2 * r < N) (hcc : ∀ x, g.c (g.c x) = x) {D : Set (RamanujanSelberg.Ad k)}
    (hD : IsAddFundamentalDomain (kA k) D g.μ) [SFinite (sectionBoxMeasure g N r D)]
    [SFinite (((g.Z r).μU.restrict (g.Z r).DU).prod ((g.Z r).μU.restrict (g.Z r).DU))]
    (Φ : RamanujanSelberg.G k N → ℂ) (hC : OrbitSumAbsolutelyConverges g Φ)
    (hZ : ∀ (s : RamanujanSelberg.G k N) (z : kˣ), g.InAdelicSymmetricSpace s → (z : k) * IsCMField.complexConj k z = 1 → Φ (RamanujanSelberg.blockScalarDiagonal N (principalIdele₆ z) * s) = Φ s) :
    Integrable (HS g N r Φ) (((g.Z r).μU.restrict (g.Z r).DU).prod ((g.Z r).μU.restrict (g.Z r).DU)) ∧
      ∫ u in (g.Z N).DU, RankOrbitIntegrand₂ g N r Φ u ∂(g.Z N).μU =
        ∫ x, HS g N r Φ x ∂(((g.Z r).μU.restrict (g.Z r).DU).prod ((g.Z r).μU.restrict (g.Z r).DU)) := by
  have hinv : ∀ γ : RamanujanSelberg.G k N, γ ∈ RationalGeneralLinear k N → γ ∈ AdelicUpperUnipotent k N → ∀ u : RamanujanSelberg.G k N, u ∈ AdelicUpperUnipotent k N → RankOrbitIntegrand₂ g N r Φ (γ * u) = RankOrbitIntegrand₂ g N r Φ u :=
    fun γ hγ hu u hu' => rk_inv g (by omega) hcc Φ hZ hγ hu hu'
  have hint : IntegrableOn (fun u : AdelicUpperUnipotent k N => RankOrbitIntegrand₂ g N r Φ u) (g.Z N).DU (g.Z N).μU := integrableOn_partialIntegrand g Φ hC (RkSet g N r)
  obtain ⟨hI, hE⟩ := unipotentQuotient_integral_eq_prod_integral hUD g hr1 hN hD (RankOrbitIntegrand₂ g N r Φ) hinv hint
  have hsm := slice_meas hUD g hr1 hN hD Φ hC hcc hZ
  have hsf := slice_fin hUD g hr1 hN hD Φ hC hcc hZ
  have hae : ∀ᵐ x ∂(((g.Z r).μU.restrict (g.Z r).DU).prod ((g.Z r).μU.restrict (g.Z r).DU)),
      ∫ c, RankOrbitIntegrand₂ g N r Φ (yfull N r c * dg N r (x.1 : RamanujanSelberg.G k r) x.2) ∂(sectionBoxMeasure g N r D) = HS g N r Φ x := by
    filter_upwards [hsm, hsf] with x hm hf
    refine inner hY hC2 g hr1 hN hcc hD Φ hZ x.1 x.2 hm ?_
    simp_rw [fn_eq g hN hcc Φ hZ x.1 x.2]
    exact hf
  have hI2 := hI.integral_prod_left
  refine ⟨hI2.congr hae, ?_⟩
  rw [hE, integral_prod _ hI]
  exact integral_congr_ae hae

end ArtinGaloisProofs.RankOrbits
