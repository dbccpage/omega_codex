import Gln.ArtinConjecture.GaloisFields.TraceFormula.RankOrbits.ProductMeasure
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.RankOrbits
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGaloisProofs.LowerMinorVanishing
variable {k : Fld} [NumberField k] [IsCMField k]

theorem setLInt_fd (g : GlobalChoices k) {N : ℕ} {E : Set (AdelicUpperUnipotent k N)}
    (hE : IsFundamentalDomain ((RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N)) E (g.Z N).μU) (f : AdelicUpperUnipotent k N → ℝ≥0∞)
    (hf : ∀ (γ : (RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N)) x, f (γ • x) = f x) :
    ∫⁻ x in E, f x ∂(g.Z N).μU = ∫⁻ x in (g.Z N).DU, f x ∂(g.Z N).μU := by
  have := countable_rationalUnipotent (k := k) (N := N)
  have : BorelSpace (AdelicUpperUnipotent k N) := ⟨rfl⟩
  have : (g.Z N).μU.IsMulLeftInvariant := (g.Z N).hU.toIsMulLeftInvariant
  have : MeasurableConstSMul ((RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N)) (AdelicUpperUnipotent k N) :=
    ⟨fun c => (continuous_const_mul ((c : AdelicUpperUnipotent k N))).measurable⟩
  have : SMulInvariantMeasure ((RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N)) (AdelicUpperUnipotent k N) (g.Z N).μU :=
    ⟨fun c s hs => measure_preimage_mul (g.Z N).μU (c : AdelicUpperUnipotent k N) s⟩
  exact hE.setLIntegral_eq (g.Z N).fdU f hf

theorem fn_meas (g : GlobalChoices k) {N r : ℕ} (hN : 0 < N) (Φ : RamanujanSelberg.G k N → ℂ) (hC : OrbitSumAbsolutelyConverges g Φ) (hcc : ∀ x, g.c (g.c x) = x)
    (hZ : ∀ (s : RamanujanSelberg.G k N) (z : kˣ), g.InAdelicSymmetricSpace s → (z : k) * IsCMField.complexConj k z = 1 → Φ (RamanujanSelberg.blockScalarDiagonal N (principalIdele₆ z) * s) = Φ s) :
    AEMeasurable (fun u : AdelicUpperUnipotent k N => FnR g N r Φ u) (g.Z N).μU := by
  have := countable_rationalUnipotent (k := k) (N := N)
  have hc : Countable (RkSet g N r) := by
    have : Countable (g.RationalSymmetricSpaceModCenter N) := by
      have := countable_GL (k := k) N
      have hGQ : Countable (RationalGeneralLinear k N) := (Set.countable_range (GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)))).to_subtype
      exact Function.Surjective.countable (f := fun x : {s : RationalGeneralLinear k N // g.InAdelicSymmetricSpace s.1} => (Quot.mk _ x : g.RationalSymmetricSpaceModCenter N))
        (fun q => Quot.exists_rep q)
    infer_instance
  unfold FnR
  refine AEMeasurable.tsum fun s => ?_
  refine ((term_meas g hN Φ hC hcc hZ s.1).enorm).congr (Filter.Eventually.of_forall fun u => ?_)
  show ‖Φ (g.act s.1.out.1.1 u.1) * ((g.Z N).χ u.1)⁻¹‖ₑ = ‖Φ (g.act s.1.out.1.1 u.1)‖ₑ
  rw [← ofReal_norm, ← ofReal_norm, _root_.norm_mul, norm_inv, chi_norm, inv_one, mul_one]

theorem lintegral_rankOrbitNormSum_ne_top (g : GlobalChoices k) {N r : ℕ} (Φ : RamanujanSelberg.G k N → ℂ) (hC : OrbitSumAbsolutelyConverges g Φ) :
    ∫⁻ u in (g.Z N).DU, FnR g N r Φ u ∂(g.Z N).μU ≠ ∞ := by
  refine ne_top_of_le_ne_top (hC.2.1.lintegral_lt_top).ne ?_
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem₀ (g.Z N).fdU.nullMeasurableSet] with u hu
  unfold FnR
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) (hC.1 u hu)]
  refine le_trans (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
    (fun s : g.RationalSymmetricSpaceModCenter N => ‖Φ (g.act s.out.1.1 u.1)‖ₑ)) (le_of_eq (tsum_congr fun s => (ofReal_norm _).symm))

theorem slice_fin (hUD : ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs.UnipotentMeasureDecomposition₂) (g : GlobalChoices k) {N r : ℕ} (hr1 : 1 ≤ r) (hN : 2 * r < N)
    {D : Set (RamanujanSelberg.Ad k)} (hD : IsAddFundamentalDomain (kA k) D g.μ) [SFinite (sectionBoxMeasure g N r D)]
    (Φ : RamanujanSelberg.G k N → ℂ) (hC : OrbitSumAbsolutelyConverges g Φ) (hcc : ∀ x, g.c (g.c x) = x)
    (hZ : ∀ (s : RamanujanSelberg.G k N) (z : kˣ), g.InAdelicSymmetricSpace s → (z : k) * IsCMField.complexConj k z = 1 → Φ (RamanujanSelberg.blockScalarDiagonal N (principalIdele₆ z) * s) = Φ s) :
    ∀ᵐ x ∂(((g.Z r).μU.restrict (g.Z r).DU).prod ((g.Z r).μU.restrict (g.Z r).DU)),
      ∫⁻ c, FnR g N r Φ (yfull N r c * dg N r (x.1 : RamanujanSelberg.G k r) x.2) ∂(sectionBoxMeasure g N r D) ≠ ∞ := by
  obtain ⟨E, hE, hΨ⟩ := hUD k g N r hr1 hN D hD
  have hΨ' : MeasurePreserving (fun pt : (AdelicUpperUnipotent k r × AdelicUpperUnipotent k r) × YCo k N r => yfull N r pt.2 * dg N r (pt.1.1 : RamanujanSelberg.G k r) pt.1.2)
      (UnipotentProductMeasure₂ g N r D) (Measure.map (fun u : AdelicUpperUnipotent k N => (u : RamanujanSelberg.G k N)) ((g.Z N).μU.restrict E)) := hΨ
  have hm := fn_meas (r := r) g (by omega) Φ hC hcc hZ
  have hmap : AEMeasurable (FnR g N r Φ) (Measure.map (fun u : AdelicUpperUnipotent k N => (u : RamanujanSelberg.G k N)) ((g.Z N).μU.restrict E)) :=
    val_emb.aemeasurable_map_iff.mpr hm.restrict
  have hP : AEMeasurable (fun pt : (AdelicUpperUnipotent k r × AdelicUpperUnipotent k r) × YCo k N r =>
      FnR g N r Φ (yfull N r pt.2 * dg N r (pt.1.1 : RamanujanSelberg.G k r) pt.1.2)) (UnipotentProductMeasure₂ g N r D) :=
    (show AEMeasurable (FnR g N r Φ) (Measure.map (fun pt : (AdelicUpperUnipotent k r × AdelicUpperUnipotent k r) × YCo k N r => yfull N r pt.2 * dg N r (pt.1.1 : RamanujanSelberg.G k r) pt.1.2) (UnipotentProductMeasure₂ g N r D)) by
      rw [hΨ'.map_eq]; exact hmap).comp_aemeasurable hΨ'.aemeasurable
  have htot : ∫⁻ pt, FnR g N r Φ (yfull N r pt.2 * dg N r (pt.1.1 : RamanujanSelberg.G k r) pt.1.2) ∂(UnipotentProductMeasure₂ g N r D) ≠ ∞ := by
    rw [← lintegral_map' (by rw [hΨ'.map_eq]; exact hmap) hΨ'.aemeasurable, hΨ'.map_eq, val_emb.lintegral_map,
      setLInt_fd g hE _ (fun γ x => fn_inv g (by omega) hcc Φ hZ γ.2 γ.1.2 x.1)]
    exact lintegral_rankOrbitNormSum_ne_top g Φ hC
  rw [lintegral_prod _ hP] at htot
  exact ae_lt_top' hP.lintegral_prod_right' htot |>.mono fun x hx => hx.ne

end ArtinGaloisProofs.RankOrbits
