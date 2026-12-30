import Gln.ArtinConjecture.GaloisFields.TraceFormula.RankOrbits.InnerIntegral
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.RankOrbits
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGaloisProofs.LowerMinorVanishing
variable {k : Fld} [NumberField k] [IsCMField k]

abbrev UnipotentProductMeasure₂ (g : GlobalChoices k) (N r : ℕ) (D : Set (RamanujanSelberg.Ad k)) : Measure ((AdelicUpperUnipotent k r × AdelicUpperUnipotent k r) × YCo k N r) :=
  (((g.Z r).μU.restrict (g.Z r).DU).prod ((g.Z r).μU.restrict (g.Z r).DU)).prod (sectionBoxMeasure g N r D)

theorem transfer_meas (hUD : ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs.UnipotentMeasureDecomposition₂) (g : GlobalChoices k) {N r : ℕ} (hr1 : 1 ≤ r) (hN : 2 * r < N)
    {D : Set (RamanujanSelberg.Ad k)} (hD : IsAddFundamentalDomain (kA k) D g.μ) (f : RamanujanSelberg.G k N → ℂ)
    (hf : AEStronglyMeasurable (fun u : AdelicUpperUnipotent k N => f u) (g.Z N).μU) :
    AEStronglyMeasurable (fun pt : (AdelicUpperUnipotent k r × AdelicUpperUnipotent k r) × YCo k N r => f (yfull N r pt.2 * dg N r (pt.1.1 : RamanujanSelberg.G k r) pt.1.2))
      (UnipotentProductMeasure₂ g N r D) := by
  obtain ⟨E, hE, hΨ⟩ := hUD k g N r hr1 hN D hD
  have hΨ' : MeasurePreserving (fun pt : (AdelicUpperUnipotent k r × AdelicUpperUnipotent k r) × YCo k N r => yfull N r pt.2 * dg N r (pt.1.1 : RamanujanSelberg.G k r) pt.1.2)
      (UnipotentProductMeasure₂ g N r D) (Measure.map (fun u : AdelicUpperUnipotent k N => (u : RamanujanSelberg.G k N)) ((g.Z N).μU.restrict E)) := hΨ
  have h1 : AEStronglyMeasurable f (Measure.map (fun u : AdelicUpperUnipotent k N => (u : RamanujanSelberg.G k N)) ((g.Z N).μU.restrict E)) :=
    val_emb.aestronglyMeasurable_map_iff.mpr hf.restrict
  exact h1.comp_measurePreserving hΨ'

theorem slice_meas (hUD : ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs.UnipotentMeasureDecomposition₂) (g : GlobalChoices k) {N r : ℕ} (hr1 : 1 ≤ r) (hN : 2 * r < N)
    {D : Set (RamanujanSelberg.Ad k)} (hD : IsAddFundamentalDomain (kA k) D g.μ) [SFinite (sectionBoxMeasure g N r D)] (Φ : RamanujanSelberg.G k N → ℂ)
    (hC : OrbitSumAbsolutelyConverges g Φ) (hcc : ∀ x, g.c (g.c x) = x)
    (hZ : ∀ (s : RamanujanSelberg.G k N) (z : kˣ), g.InAdelicSymmetricSpace s → (z : k) * IsCMField.complexConj k z = 1 → Φ (RamanujanSelberg.blockScalarDiagonal N (principalIdele₆ z) * s) = Φ s) :
    ∀ᵐ x ∂(((g.Z r).μU.restrict (g.Z r).DU).prod ((g.Z r).μU.restrict (g.Z r).DU)),
      ∀ p : GL (Fin r) k × RankSectionQuotient k N r, AEStronglyMeasurable
        (fun c => rankOrbitIntegrand g N r Φ p.1 (dg N r (x.1 : RamanujanSelberg.G k r) x.2) (gQ p.2.out.1 * yfull N r c)) (sectionBoxMeasure g N r D) := by
  have := countable_GL (k := k) r
  have := countable_rankSectionQuotient (k := k) N r
  rw [ae_all_iff]
  intro p
  have hs := term_meas g (by omega) Φ hC hcc hZ (Psi g hN p)
  have ht := transfer_meas hUD g hr1 hN hD (fun w => Φ (g.act (Psi g hN p).out.1.1 w) * ((g.Z N).χ w)⁻¹) hs
  filter_upwards [ht.prodMk_left] with x hx
  refine hx.congr (Filter.Eventually.of_forall fun c => ?_)
  show Φ (g.act (Psi g hN p).out.1.1 (yfull N r c * dg N r (x.1 : RamanujanSelberg.G k r) x.2)) *
      ((g.Z N).χ (yfull N r c * dg N r (x.1 : RamanujanSelberg.G k r) x.2))⁻¹ = _
  rw [psi_term g hN Φ hcc hZ p, orbitTerm_eq_rankOrbitIntegrand g Φ p.1 p.2 x.1 x.2 c]

def FnR (g : GlobalChoices k) (N r : ℕ) (Φ : RamanujanSelberg.G k N → ℂ) (w : RamanujanSelberg.G k N) : ℝ≥0∞ := ∑' s : RkSet g N r, ‖Φ (g.act s.1.out.1.1 w)‖ₑ

theorem fn_inv (g : GlobalChoices k) {N r : ℕ} (hN : 0 < N) (hcc : ∀ x, g.c (g.c x) = x) (Φ : RamanujanSelberg.G k N → ℂ)
    (hZ : ∀ (s : RamanujanSelberg.G k N) (z : kˣ), g.InAdelicSymmetricSpace s → (z : k) * IsCMField.complexConj k z = 1 → Φ (RamanujanSelberg.blockScalarDiagonal N (principalIdele₆ z) * s) = Φ s)
    {γ : RamanujanSelberg.G k N} (hγ : γ ∈ RationalGeneralLinear k N) (hu : γ ∈ AdelicUpperUnipotent k N) (u : RamanujanSelberg.G k N) : FnR g N r Φ (γ * u) = FnR g N r Φ u := by
  obtain ⟨G, hG, rfl⟩ := exists_unitriangular_of_rational_unipotent hγ hu
  have hGi : G⁻¹ * G = 1 := nonsing_inv_mul G (by rw [det_eq_one_of_isUnitriangularOverRing (R := k) ⟨hG.1, hG.2⟩]; exact isUnit_one)
  unfold FnR
  rw [← (trE g (r := r) hN hG hGi).tsum_eq (fun s : RkSet g N r => ‖Φ (g.act s.1.out.1.1 u)‖ₑ)]
  exact tsum_congr fun s => by rw [← tr_val g hN hcc Φ hZ hG hGi s.1 u]; rfl

theorem fn_eq (g : GlobalChoices k) {N r : ℕ} (hN : 2 * r < N) (hcc : ∀ x, g.c (g.c x) = x) (Φ : RamanujanSelberg.G k N → ℂ)
    (hZ : ∀ (s : RamanujanSelberg.G k N) (z : kˣ), g.InAdelicSymmetricSpace s → (z : k) * IsCMField.complexConj k z = 1 → Φ (RamanujanSelberg.blockScalarDiagonal N (principalIdele₆ z) * s) = Φ s)
    (x₁ x₃ : AdelicUpperUnipotent k r) (c : YCo k N r) :
    ∑' p : GL (Fin r) k × RankSectionQuotient k N r, ‖rankOrbitIntegrand g N r Φ p.1 (dg N r (x₁ : RamanujanSelberg.G k r) x₃) (gQ p.2.out.1 * yfull N r c)‖ₑ =
      FnR g N r Φ (yfull N r c * dg N r (x₁ : RamanujanSelberg.G k r) x₃) := by
  unfold FnR
  rw [← (eqv g hN).tsum_eq (fun s : RkSet g N r => ‖Φ (g.act s.1.out.1.1 (yfull N r c * dg N r (x₁ : RamanujanSelberg.G k r) x₃))‖ₑ)]
  refine tsum_congr fun p => ?_
  have key : ‖rankOrbitIntegrand g N r Φ p.1 (dg N r (x₁ : RamanujanSelberg.G k r) x₃) (gQ p.2.out.1 * yfull N r c)‖ =
      ‖Φ (g.act (Psi g hN p).out.1.1 (yfull N r c * dg N r (x₁ : RamanujanSelberg.G k r) x₃))‖ := by
    rw [← orbitTerm_eq_rankOrbitIntegrand g Φ p.1 p.2 x₁ x₃ c, _root_.norm_mul, norm_inv, chi_norm, inv_one, mul_one, psi_term g hN Φ hcc hZ p]
  rw [← ofReal_norm, key, ofReal_norm]
  rfl

end ArtinGaloisProofs.RankOrbits
