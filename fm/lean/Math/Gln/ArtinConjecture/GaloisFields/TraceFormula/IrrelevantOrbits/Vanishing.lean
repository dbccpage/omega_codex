import Gln.ArtinConjecture.GaloisFields.TraceFormula.IrrelevantOrbits.TranslatedPoint
set_option autoImplicit false
open NumberField MeasureTheory Matrix
open scoped Classical ENNReal Pointwise
noncomputable section
namespace ArtinGaloisProofs.NoncontributingOrbits
open ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.OBad
variable {k : Fld} [NumberField k] [IsCMField k]

theorem act_one' (g : GlobalChoices k) {N : ℕ} (X : RamanujanSelberg.G k N) : g.act X 1 = X := by
  simp [GlobalChoices.act, GlobalChoices.bar]

theorem eq_dia_inv_mul_of_eq_dia_mul {N : ℕ} (w : kˣ) (X Y : RamanujanSelberg.G k N)
    (h : X = RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom w) * Y) :
    Y = RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom w⁻¹) * X := by
  rw [h, ← mul_assoc, ← adelicScalarMatrix_mul, ← map_mul, inv_mul_cancel, map_one, adelicScalar_one_eq_one, one_mul]

theorem transporter_mul_mem_stabiliser (g : GlobalChoices k) {N : ℕ} (hinv : ∀ x, g.c (g.c x) = x) (s₀ : g.RationalSymmetricSpaceModCenter N) (γ : Gam k N) :
    (rho g (⟨tpt g hinv s₀ γ, (translatedPoint_eq_scalar_mul_act g hinv s₀ γ).1⟩ : Orb g s₀) : AdelicUpperUnipotent k N) * γ.1 ∈ UnipotentStabiliserModCentre g s₀ := by
  set s : Orb g s₀ := ⟨tpt g hinv s₀ γ, (translatedPoint_eq_scalar_mul_act g hinv s₀ γ).1⟩
  obtain ⟨w, hw, hws⟩ := orbitUnitriangularTransporter_spec g s
  obtain ⟨z, hz, hzs⟩ := (translatedPoint_eq_scalar_mul_act g hinv s₀ γ).2
  refine ⟨(RationalUnipotentSubgroup₂ k N).mul_mem (rho g s).2 γ.2, w⁻¹ * z, ?_, ?_⟩
  · simp only [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀]
    calc (w.val)⁻¹ * z.val * ((IsCMField.complexConj k w.val)⁻¹ * IsCMField.complexConj k z.val)
        = (z.val * IsCMField.complexConj k z.val) * (w.val * IsCMField.complexConj k w.val)⁻¹ := by
          rw [mul_inv]; ring
      _ = 1 := by rw [hz, hw, inv_one, mul_one]
  · show g.act s₀.out.1.1 (ι k N (orbitUnitriangularTransporter g s) * γ.1.1) = _
    have h1 := eq_dia_inv_mul_of_eq_dia_mul w _ _ hws
    have hs : s.1 = tpt g hinv s₀ γ := rfl
    rw [hs, hzs, ← mul_assoc, ← adelicScalarMatrix_mul, ← map_mul] at h1
    rw [← act_mul', h1, act_dia_mul, act_mul', inv_mul_cancel, act_one']

theorem nm_smul (g : GlobalChoices k) {N : ℕ} (ρ : Gam k N) : NullMeasurableSet (ρ • (g.Z N).DU) (g.Z N).μU := by
  have := (g.Z N).hU
  have he : ρ • (g.Z N).DU = (fun x : AdelicUpperUnipotent k N => ((ρ : AdelicUpperUnipotent k N))⁻¹ * x) ⁻¹' (g.Z N).DU := by
    rw [← Set.preimage_smul_inv]; rfl
  rw [he]
  exact (g.Z N).fdU.nullMeasurableSet.preimage
    (measurePreserving_mul_left (g.Z N).μU ((ρ : AdelicUpperUnipotent k N))⁻¹).quasiMeasurePreserving

theorem smul_smul_set (g : GlobalChoices k) {N : ℕ} (s₀ : g.RationalSymmetricSpaceModCenter N) (η : UnipotentStabiliserModCentre g s₀) (ρ : Gam k N) (S : Set (AdelicUpperUnipotent k N)) :
    η • (ρ • S) = (⟨(η : AdelicUpperUnipotent k N) * ρ, (RationalUnipotentSubgroup₂ k N).mul_mem η.2.1 ρ.2⟩ : Gam k N) • S := by
  ext x
  simp only [Set.mem_smul_set]
  constructor
  · rintro ⟨y, ⟨d, hd, rfl⟩, rfl⟩
    exact ⟨d, hd, by simp [Subgroup.smul_def, mul_assoc]⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨ρ • d, ⟨d, hd, rfl⟩, by simp [Subgroup.smul_def, mul_assoc]⟩

theorem orb_eq_of (g : GlobalChoices k) {N : ℕ} {s₀ : g.RationalSymmetricSpaceModCenter N} (s s' : Orb g s₀) (δ : UnipotentStabiliserModCentre g s₀)
    (h : (δ : AdelicUpperUnipotent k N) * (rho g s : AdelicUpperUnipotent k N) = (rho g s' : AdelicUpperUnipotent k N)) : s = s' := by
  obtain ⟨w, -, hw⟩ := orbitUnitriangularTransporter_spec g s
  obtain ⟨w', -, hw'⟩ := orbitUnitriangularTransporter_spec g s'
  obtain ⟨-, a, -, ha⟩ := δ.2
  have hU' : ι k N (orbitUnitriangularTransporter g s') = (δ : AdelicUpperUnipotent k N).1 * ι k N (orbitUnitriangularTransporter g s) := (congrArg Subtype.val h).symm
  apply Subtype.ext
  apply sq_eq g s.1 s'.1 (w' * a * w⁻¹)
  rw [hw', hU', ← act_mul', ha, act_dia_mul, eq_dia_inv_mul_of_eq_dia_mul w _ _ hw]
  simp only [← mul_assoc, ← adelicScalarMatrix_mul, ← map_mul]

theorem fd_union (g : GlobalChoices k) {N : ℕ} (hinv : ∀ x, g.c (g.c x) = x) (s₀ : g.RationalSymmetricSpaceModCenter N) :
    IsFundamentalDomain (UnipotentStabiliserModCentre g s₀) (⋃ s : Orb g s₀, rho g s • (g.Z N).DU) (g.Z N).μU where
  nullMeasurableSet := NullMeasurableSet.iUnion fun s => nm_smul g (rho g s)
  ae_covers := (g.Z N).fdU.ae_covers.mono fun x ⟨γ, hγ⟩ => by
    refine ⟨⟨_, transporter_mul_mem_stabiliser g hinv s₀ γ⟩, Set.mem_iUnion.2 ⟨⟨tpt g hinv s₀ γ, (translatedPoint_eq_scalar_mul_act g hinv s₀ γ).1⟩, ?_⟩⟩
    exact Set.mem_smul_set.2 ⟨γ • x, hγ, by simp [Subgroup.smul_def, mul_assoc]⟩
  aedisjoint := by
    intro η η' hne
    simp only [Function.onFun, Set.smul_set_iUnion]
    refine AEDisjoint.iUnion_left_iff.2 fun s => AEDisjoint.iUnion_right_iff.2 fun s' => ?_
    rw [smul_smul_set, smul_smul_set]
    refine (g.Z N).fdU.aedisjoint fun heq => hne ?_
    have h1 : (η : AdelicUpperUnipotent k N) * (rho g s : AdelicUpperUnipotent k N) = (η' : AdelicUpperUnipotent k N) * (rho g s' : AdelicUpperUnipotent k N) :=
      congrArg (fun x : Gam k N => (x : AdelicUpperUnipotent k N)) heq
    have h2 : ((η'⁻¹ * η : UnipotentStabiliserModCentre g s₀) : AdelicUpperUnipotent k N) * (rho g s : AdelicUpperUnipotent k N) = (rho g s' : AdelicUpperUnipotent k N) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      rw [mul_assoc, h1, ← mul_assoc, inv_mul_cancel, one_mul]
    have hss := orb_eq_of g s s' _ h2
    subst hss
    exact Subtype.ext (mul_right_cancel h1)

theorem orbVan_of (hH : NoncontributingOrbitVanishing₂) : OrbVan := by
  intro k _ _ g N Φ s₀ hCS hU hc descentField1 hN
  have hinv : ∀ x, g.c (g.c x) = x := (hCS k g.c g.hc).1
  have hfi := integrableOn_union g Φ hc hinv descentField1 s₀
  have hd : Pairwise (Function.onFun (AEDisjoint (g.Z N).μU) fun s : Orb g s₀ => rho g s • (g.Z N).DU) :=
    fun s s' hne => (g.Z N).fdU.aedisjoint fun h => hne (rho_inj g h)
  rw [unfolding_eq_tsum_orbit_integral g Φ hc hinv descentField1 s₀, (hasSum_integral_iUnion_ae (fun s => nm_smul g (rho g s)) hd hfi).tsum_eq]
  exact hH k g N Φ s₀ _ hCS hU hc descentField1 hN (fd_union g hinv s₀) hfi
end ArtinGaloisProofs.NoncontributingOrbits
