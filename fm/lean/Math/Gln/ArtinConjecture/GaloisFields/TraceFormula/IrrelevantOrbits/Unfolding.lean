import Gln.ArtinConjecture.GaloisFields.TraceFormula.IrrelevantOrbits.RationalTranslates
set_option autoImplicit false
open NumberField MeasureTheory Matrix
open scoped Classical ENNReal Pointwise
noncomputable section
namespace ArtinGaloisProofs.NoncontributingOrbits
open ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.OBad
variable {k : Fld} [NumberField k] [IsCMField k]

instance adelicUnipotent_borelSpace (N : ℕ) : BorelSpace (AdelicUpperUnipotent k N) := ⟨rfl⟩

theorem int_rho (g : GlobalChoices k) {N : ℕ} (Φ : RamanujanSelberg.G k N → ℂ) (hinv : ∀ x, g.c (g.c x) = x)
    (descentField1 : ∀ s (z : kˣ), g.InAdelicSymmetricSpace s → z.val * IsCMField.complexConj k z.val = 1 →
      Φ (RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * s) = Φ s)
    {s₀ : g.RationalSymmetricSpaceModCenter N} (s : Orb g s₀) :
    ∫ u in (g.Z N).DU, Φ (g.act s.1.out.1.1 u.1) * ((g.Z N).χ u.1)⁻¹ ∂(g.Z N).μU =
      ∫ u in rho g s • (g.Z N).DU, fU g Φ s₀ u ∂(g.Z N).μU := by
  have := (g.Z N).hU
  have h1 : ∫ u in (g.Z N).DU, Φ (g.act s.1.out.1.1 u.1) * ((g.Z N).χ u.1)⁻¹ ∂(g.Z N).μU =
      ∫ u in (g.Z N).DU, fU g Φ s₀ ((rho g s : AdelicUpperUnipotent k N) * u) ∂(g.Z N).μU :=
    integral_congr_ae (Filter.Eventually.of_forall fun u => (fU_rho_smul g Φ hinv descentField1 s u).symm)
  rw [h1, ← (measurePreserving_mul_left (g.Z N).μU (rho g s : AdelicUpperUnipotent k N)).setIntegral_image_emb
    (measurableEmbedding_mulLeft _) (fU g Φ s₀) (g.Z N).DU]
  congr 2

theorem chi_enorm (g : GlobalChoices k) {N : ℕ} (u : AdelicUpperUnipotent k N) : ‖((g.Z N).χ u.1)⁻¹‖ₑ = 1 := by
  have hn : ‖((g.Z N).χ u.1)⁻¹‖ = 1 := by rw [norm_inv, Fix.χ, Circle.norm_coe, inv_one]
  rw [← ofReal_norm, hn, ENNReal.ofReal_one]

theorem meas_single (g : GlobalChoices k) {N : ℕ} (Φ : RamanujanSelberg.G k N → ℂ) (hc : OrbitSumAbsolutelyConverges g Φ) (s : g.RationalSymmetricSpaceModCenter N) :
    AEStronglyMeasurable (fun u : AdelicUpperUnipotent k N => Φ (g.act s.out.1.1 u.1) * ((g.Z N).χ u.1)⁻¹)
      ((g.Z N).μU.restrict (g.Z N).DU) := by
  refine (hc.2.2 {s}).congr (Filter.Eventually.of_forall fun u => ?_)
  show (∑' x : ({s} : Set (g.RationalSymmetricSpaceModCenter N)), Φ (g.act x.1.out.1.1 u.1)) * ((g.Z N).χ u.1)⁻¹ = _
  rw [tsum_singleton s (fun x : g.RationalSymmetricSpaceModCenter N => Φ (g.act x.out.1.1 u.1))]

set_option maxHeartbeats 800000 in
theorem int_tsum (g : GlobalChoices k) {N : ℕ} (Φ : RamanujanSelberg.G k N → ℂ) (A : Set (g.RationalSymmetricSpaceModCenter N)) (hc : OrbitSumAbsolutelyConverges g Φ) :
    partI g Φ A = ∑' s : A, ∫ u in (g.Z N).DU, Φ (g.act s.1.out.1.1 u.1) * ((g.Z N).χ u.1)⁻¹ ∂(g.Z N).μU := by
  have hD : NullMeasurableSet (g.Z N).DU (g.Z N).μU := (g.Z N).fdU.nullMeasurableSet
  let F : A → AdelicUpperUnipotent k N → ℂ := fun s u => Φ (g.act s.1.out.1.1 u.1) * ((g.Z N).χ u.1)⁻¹
  have step1 : partI g Φ A = ∫ u in (g.Z N).DU, ∑' s, F s u ∂(g.Z N).μU := by
    unfold partI
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [F]; rw [tsum_mul_right]
  have hmeas : ∀ s : A, AEStronglyMeasurable (F s) ((g.Z N).μU.restrict (g.Z N).DU) :=
    fun s => meas_single g Φ hc s.1
  have hfin : ∑' s, ∫⁻ u, ‖F s u‖ₑ ∂((g.Z N).μU.restrict (g.Z N).DU) ≠ ⊤ := by
    rw [← lintegral_tsum fun s => (hmeas s).enorm]
    refine ne_top_of_le_ne_top (hc.2.1.2).ne (lintegral_mono_ae ((ae_restrict_mem₀ hD).mono fun u hu => ?_))
    have hs := hc.1 u hu
    let f : g.RationalSymmetricSpaceModCenter N → ℝ≥0∞ := fun s => ‖Φ (g.act s.out.1.1 u.1)‖ₑ
    calc ∑' s : A, ‖F s u‖ₑ = ∑' s : A, f s.1 := by
          refine tsum_congr fun s => ?_
          show ‖Φ (g.act s.1.out.1.1 u.1) * ((g.Z N).χ u.1)⁻¹‖ₑ = _
          rw [enorm_mul, chi_enorm, mul_one]
      _ ≤ ∑' s, f s := ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective f
      _ = _ := by
          rw [Real.enorm_eq_ofReal (tsum_nonneg fun _ => norm_nonneg _),
            ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hs]
          simp [ofReal_norm, f]
  rw [step1, integral_tsum hmeas hfin]

theorem unfolding_eq_tsum_orbit_integral (g : GlobalChoices k) {N : ℕ} (Φ : RamanujanSelberg.G k N → ℂ) (hc : OrbitSumAbsolutelyConverges g Φ) (hinv : ∀ x, g.c (g.c x) = x)
    (descentField1 : ∀ s (z : kˣ), g.InAdelicSymmetricSpace s → z.val * IsCMField.complexConj k z.val = 1 →
      Φ (RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * s) = Φ s) (s₀ : g.RationalSymmetricSpaceModCenter N) :
    partI g Φ (Orb g s₀) = ∑' s : Orb g s₀, ∫ u in rho g s • (g.Z N).DU, fU g Φ s₀ u ∂(g.Z N).μU := by
  rw [int_tsum g Φ _ hc]
  congr 1; funext s; exact int_rho g Φ hinv descentField1 s
end ArtinGaloisProofs.NoncontributingOrbits
