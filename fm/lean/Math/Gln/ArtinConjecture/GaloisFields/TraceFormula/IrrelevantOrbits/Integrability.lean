import Gln.ArtinConjecture.GaloisFields.TraceFormula.IrrelevantOrbits.Unfolding
set_option autoImplicit false
open NumberField MeasureTheory Matrix
open scoped Classical ENNReal Pointwise
noncomputable section
namespace ArtinGaloisProofs.NoncontributingOrbits
open ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.OBad
variable {k : Fld} [NumberField k] [IsCMField k]

theorem sq_eq (g : GlobalChoices k) {N : ℕ} (s s' : g.RationalSymmetricSpaceModCenter N) (z : kˣ)
    (h : s'.out.1.1 = RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * s.out.1.1) : s = s' := by
  rw [← Quot.out_eq s, ← Quot.out_eq s']
  exact Quot.sound ⟨z, h⟩

theorem rho_inj (g : GlobalChoices k) {N : ℕ} {s₀ : g.RationalSymmetricSpaceModCenter N} {s s' : Orb g s₀} (h : rho g s = rho g s') : s = s' := by
  have hU : ι k N (orbitUnitriangularTransporter g s) = ι k N (orbitUnitriangularTransporter g s') := congrArg (fun x : Gam k N => x.1.1) h
  obtain ⟨w, -, hw⟩ := orbitUnitriangularTransporter_spec g s
  obtain ⟨w', -, hw'⟩ := orbitUnitriangularTransporter_spec g s'
  apply Subtype.ext
  apply sq_eq g s.1 s'.1 (w' * w⁻¹)
  rw [hw', hw, ← hU, ← mul_assoc, ← adelicScalarMatrix_mul, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]

theorem integrableOn_single (g : GlobalChoices k) {N : ℕ} (Φ : RamanujanSelberg.G k N → ℂ) (hc : OrbitSumAbsolutelyConverges g Φ) (s : g.RationalSymmetricSpaceModCenter N) :
    IntegrableOn (fun u : AdelicUpperUnipotent k N => Φ (g.act s.out.1.1 u.1) * ((g.Z N).χ u.1)⁻¹) (g.Z N).DU (g.Z N).μU := by
  have hD : NullMeasurableSet (g.Z N).DU (g.Z N).μU := (g.Z N).fdU.nullMeasurableSet
  refine Integrable.mono' hc.2.1 (meas_single g Φ hc s) ((ae_restrict_mem₀ hD).mono fun u hu => ?_)
  rw [norm_mul, norm_inv, Fix.χ, Circle.norm_coe, inv_one, mul_one]
  exact (hc.1 u hu).le_tsum s (fun _ _ => norm_nonneg _)

theorem integrableOn_rho (g : GlobalChoices k) {N : ℕ} (Φ : RamanujanSelberg.G k N → ℂ) (hc : OrbitSumAbsolutelyConverges g Φ) (hinv : ∀ x, g.c (g.c x) = x)
    (descentField1 : ∀ s (z : kˣ), g.InAdelicSymmetricSpace s → z.val * IsCMField.complexConj k z.val = 1 →
      Φ (RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * s) = Φ s)
    {s₀ : g.RationalSymmetricSpaceModCenter N} (s : Orb g s₀) : IntegrableOn (fU g Φ s₀) (rho g s • (g.Z N).DU) (g.Z N).μU := by
  have := (g.Z N).hU
  have he : rho g s • (g.Z N).DU = (fun u => (rho g s : AdelicUpperUnipotent k N) * u) '' (g.Z N).DU := by
    rw [← Set.image_smul]; rfl
  rw [he, (measurePreserving_mul_left (g.Z N).μU (rho g s : AdelicUpperUnipotent k N)).integrableOn_image
    (measurableEmbedding_mulLeft _)]
  have hf : (fU g Φ s₀ ∘ fun u => (rho g s : AdelicUpperUnipotent k N) * u) =
      fun u : AdelicUpperUnipotent k N => Φ (g.act s.1.out.1.1 u.1) * ((g.Z N).χ u.1)⁻¹ :=
    funext fun u => fU_rho_smul g Φ hinv descentField1 s u
  rw [hf]; exact integrableOn_single g Φ hc s.1

theorem norm_rho (g : GlobalChoices k) {N : ℕ} (Φ : RamanujanSelberg.G k N → ℂ) (hinv : ∀ x, g.c (g.c x) = x)
    (descentField1 : ∀ s (z : kˣ), g.InAdelicSymmetricSpace s → z.val * IsCMField.complexConj k z.val = 1 →
      Φ (RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * s) = Φ s)
    {s₀ : g.RationalSymmetricSpaceModCenter N} (s : Orb g s₀) :
    ∫ u in rho g s • (g.Z N).DU, ‖fU g Φ s₀ u‖ ∂(g.Z N).μU =
      ∫ u in (g.Z N).DU, ‖Φ (g.act s.1.out.1.1 u.1)‖ ∂(g.Z N).μU := by
  have := (g.Z N).hU
  have he : rho g s • (g.Z N).DU = (fun u => (rho g s : AdelicUpperUnipotent k N) * u) '' (g.Z N).DU := by
    rw [← Set.image_smul]; rfl
  rw [he, (measurePreserving_mul_left (g.Z N).μU (rho g s : AdelicUpperUnipotent k N)).setIntegral_image_emb
    (measurableEmbedding_mulLeft _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  show ‖fU g Φ s₀ ((rho g s : AdelicUpperUnipotent k N) * u)‖ = _
  have := fU_rho_smul g Φ hinv descentField1 s u
  rw [show (rho g s : AdelicUpperUnipotent k N) * u = rho g s • u from rfl, this, norm_mul, norm_inv, Fix.χ, Circle.norm_coe,
    inv_one, mul_one]

theorem summable_single (g : GlobalChoices k) {N : ℕ} (Φ : RamanujanSelberg.G k N → ℂ) (hc : OrbitSumAbsolutelyConverges g Φ) (s₀ : g.RationalSymmetricSpaceModCenter N) :
    Summable fun s : Orb g s₀ => ∫ u in (g.Z N).DU, ‖Φ (g.act s.1.out.1.1 u.1)‖ ∂(g.Z N).μU := by
  have hD : NullMeasurableSet (g.Z N).DU (g.Z N).μU := (g.Z N).fdU.nullMeasurableSet
  let h : g.RationalSymmetricSpaceModCenter N → AdelicUpperUnipotent k N → ℝ := fun x u => ‖Φ (g.act x.out.1.1 u.1)‖
  have hint : ∀ x : g.RationalSymmetricSpaceModCenter N, Integrable (h x) ((g.Z N).μU.restrict (g.Z N).DU) := fun x => by
    have h1 := (integrableOn_single g Φ hc x).norm
    refine h1.congr (Filter.Eventually.of_forall fun u => ?_)
    simp only [h, norm_mul, norm_inv, Fix.χ, Circle.norm_coe, inv_one, mul_one]
  show Summable fun s : Orb g s₀ => ∫ u, h s.1 u ∂((g.Z N).μU.restrict (g.Z N).DU)
  refine summable_of_sum_le (c := ∫ u, ∑' x : g.RationalSymmetricSpaceModCenter N, h x u ∂((g.Z N).μU.restrict (g.Z N).DU))
    (fun s => integral_nonneg fun _ => norm_nonneg _) fun F => ?_
  rw [← integral_finsetSum F fun s _ => hint s.1]
  refine integral_mono_ae (integrable_finsetSum F fun s _ => hint s.1) hc.2.1
    ((ae_restrict_mem₀ hD).mono fun u hu => ?_)
  have hs : Summable fun x => h x u := hc.1 u hu
  have e := Finset.sum_map F (Function.Embedding.subtype (· ∈ Orb g s₀)) (fun x : g.RationalSymmetricSpaceModCenter N => h x u)
  calc ∑ s ∈ F, h s.1 u = ∑ x ∈ F.map (Function.Embedding.subtype (· ∈ Orb g s₀)), h x u := e.symm
    _ ≤ ∑' x, h x u := hs.sum_le_tsum _ fun _ _ => norm_nonneg _

theorem integrableOn_union (g : GlobalChoices k) {N : ℕ} (Φ : RamanujanSelberg.G k N → ℂ) (hc : OrbitSumAbsolutelyConverges g Φ) (hinv : ∀ x, g.c (g.c x) = x)
    (descentField1 : ∀ s (z : kˣ), g.InAdelicSymmetricSpace s → z.val * IsCMField.complexConj k z.val = 1 →
      Φ (RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * s) = Φ s) (s₀ : g.RationalSymmetricSpaceModCenter N) :
    IntegrableOn (fU g Φ s₀) (⋃ s : Orb g s₀, rho g s • (g.Z N).DU) (g.Z N).μU :=
  integrableOn_iUnion_of_summable_integral_norm (fun s => integrableOn_rho g Φ hc hinv descentField1 s)
    ((summable_single g Φ hc s₀).congr fun s => (norm_rho g Φ hinv descentField1 s).symm)
end ArtinGaloisProofs.NoncontributingOrbits
