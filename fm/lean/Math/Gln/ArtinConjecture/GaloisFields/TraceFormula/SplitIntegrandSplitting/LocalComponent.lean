import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitIntegrandSplitting.UnipotentAgreement
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Topology Matrix IsDedekindDomain
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitIntegrandFactorisation
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace

section
variable {k : Fld} [NumberField k] [IsCMField k]

theorem splitComponent_adelicUnipotent (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) (N r : ℕ) (b : KernelCoordinateDomain g N r) :
    (cpt (g.Qs v h).w (uH g N r b)).val = (g.Qs v h).splitLocalYElement N r (prS g v h b).1.1 (prS g v h b).1.2 := by
  rw [cpt_eq, adelicUnipotent_eq_unit_matrix, map_unit_val_of_isUnit _ _ (isUnit_unipotentMatrix₂ g N r b)]
  refine Matrix.ext fun i j => ?_
  simp only [uM, QS.splitLocalYElement, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> rfl

theorem cpt_bar_val (g : GlobalChoices k) {N : ℕ} (w : RamanujanSelberg.Pl k) (X : RamanujanSelberg.G k N) :
    (cpt w (g.bar X)).val = X.val.map (fun z => (g.c z).2 w) := rfl

theorem splitComponent_conj_adelicUnipotent (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) (N r : ℕ) (b : KernelCoordinateDomain g N r) :
    (cpt (g.Qs v h).w (g.bar (uH g N r b))).val = (g.Qs v h).splitLocalYElement N r (-(prS g v h b).1.1) (prS g v h b).2 := by
  rw [cpt_bar_val, adelicUnipotent_eq_unit_matrix, unit_val_of_isUnit _ (isUnit_unipotentMatrix₂ g N r b)]
  refine Matrix.ext fun i j => ?_
  simp only [uM, QS.splitLocalYElement, Matrix.map_apply, Matrix.of_apply]
  split_ifs
  · rw [map_one]; rfl
  · rw [am_neg]; rfl
  · exact c_apply g _ _
  · rw [map_zero]; rfl

theorem component_adelicCorner_eq_upperLeftBlockEmbed (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) {N r : ℕ} (hr : r ≤ N) (a : RamanujanSelberg.G k r) :
    (cpt w (aH N r a)).val = upperLeftBlockEmbed (x := LocalCorrespondence.lf w) N (cpt w a).val := by
  rw [cpt_eq, adelicCorner_eq_unit_blockEmbed, map_unit_val_of_isUnit _ _ (isUnit_bM hr a), map_bM_eq_bM_map]; rfl

theorem component_conj_adelicCorner (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) {N r : ℕ} (hr : r ≤ N) (a : RamanujanSelberg.G k r) :
    (cpt w (g.bar (aH N r a))).val = upperLeftBlockEmbed (x := LocalCorrespondence.lf w) N (GeneralLinearGroup.map (eR g w).toRingHom (cpt (conjOf w) a)).val := by
  rw [cpt_bar_val, adelicCorner_eq_unit_blockEmbed, unit_val_of_isUnit _ (isUnit_bM hr a)]
  have : (fun z => (g.c z).2 w) = ((pw w).comp g.c.toRingHom : RamanujanSelberg.Ad k → _) := rfl
  rw [this, map_bM_eq_bM_map]
  show bM N r _ = bM N r _
  refine congrArg (bM N r) (Matrix.ext fun i j => ?_)
  exact c_apply g _ _

theorem s0_sq' (N r : ℕ) (hr : 2 * r ≤ N) :
    (blockSwapMatrix N r : Matrix (Fin N) (Fin N) k).map (algebraMap k (RamanujanSelberg.Ad k)) *
      (blockSwapMatrix N r : Matrix (Fin N) (Fin N) k).map (algebraMap k (RamanujanSelberg.Ad k)) = 1 := by
  rw [← Matrix.map_mul, ArtinGaloisProofs.SliceLevelBound.blockSwapMatrix_sq hr, Matrix.map_one _ (map_zero _) (map_one _)]

theorem s0_unit (N r : ℕ) (hr : 2 * r ≤ N) :
    IsUnit ((blockSwapMatrix N r : Matrix (Fin N) (Fin N) k).map (algebraMap k (RamanujanSelberg.Ad k))) :=
  ⟨⟨_, _, s0_sq' N r hr, s0_sq' N r hr⟩, rfl⟩

theorem cpt_s0 (w : RamanujanSelberg.Pl k) (N r : ℕ) (hr : 2 * r ≤ N) :
    (cpt w (GlobalChoices.un ((blockSwapMatrix N r : Matrix (Fin N) (Fin N) k).map (algebraMap k (RamanujanSelberg.Ad k))) : RamanujanSelberg.G k N)).val =
      blockSwapMatrix N r := by
  rw [cpt_eq, map_unit_val_of_isUnit _ _ (s0_unit N r hr)]
  refine Matrix.ext fun i j => ?_
  simp only [blockSwapMatrix, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

theorem cpt_x (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) {N r : ℕ} (hr : 2 * r ≤ N) (a : RamanujanSelberg.G k r)
    (b : KernelCoordinateDomain g N r) :
    (cpt (g.Qs v h).w (g.act (GlobalChoices.un ((blockSwapMatrix N r).map (algebraMap k _))) (aH N r a * uH g N r b))).val =
      (upperLeftBlockEmbed N (cpt (g.Qs v h).w a).val * (g.Qs v h).splitLocalYElement N r (prS g v h b).1.1 (prS g v h b).1.2)⁻¹ * blockSwapMatrix N r *
      (upperLeftBlockEmbed N (GeneralLinearGroup.map (eR g (g.Qs v h).w).toRingHom (cpt (conjOf (g.Qs v h).w) a)).val *
        (g.Qs v h).splitLocalYElement N r (-(prS g v h b).1.1) (prS g v h b).2) := by
  have hr' : r ≤ N := by omega
  unfold GlobalChoices.act
  rw [ArtinGaloisProofs.SliceLevelBound.bar_mul, map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, Matrix.coe_units_inv,
    map_mul, Units.val_mul, map_mul, Units.val_mul, component_adelicCorner_eq_upperLeftBlockEmbed g _ hr', splitComponent_adelicUnipotent, cpt_s0 _ N r hr, component_conj_adelicCorner g _ hr',
    splitComponent_conj_adelicUnipotent]

end
end ArtinGaloisProofs.SplitIntegrandFactorisation
