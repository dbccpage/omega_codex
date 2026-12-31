import Gln.ArtinConjecture.GaloisFields.TraceFormula.RankOrbits.RepresentativeMembership
import Gln.ArtinConjecture.GaloisFields.TraceFormula.RankOrbits.PartialSumAdditive
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RankOrbits
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGaloisProofs.LowerMinorVanishing
variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem val_adelicOfRational {M : Matrix (Fin N) (Fin N) k} (h : IsUnit M) :
    ((gQ M : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) = M.map (algebraMap k (RamanujanSelberg.Ad k)) := by
  unfold gQ GlobalChoices.un
  rw [dif_pos (show IsUnit (M.map (algebraMap k (RamanujanSelberg.Ad k))) from h.map (algebraMap k (RamanujanSelberg.Ad k)).mapMatrix)]
  rfl

theorem adelicOfRational_mul {M M' : Matrix (Fin N) (Fin N) k} (h : IsUnit M) (h' : IsUnit M') : gQ (M * M') = gQ M * gQ M' :=
  Units.ext (by rw [Units.val_mul, val_adelicOfRational (h.mul h'), val_adelicOfRational h, val_adelicOfRational h', Matrix.map_mul])

theorem gQ_one_eq_one : gQ (1 : Matrix (Fin N) (Fin N) k) = 1 :=
  Units.ext (by rw [val_adelicOfRational isUnit_one, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)])

theorem gQ_eq_inv_of_mul_eq_one {M M' : Matrix (Fin N) (Fin N) k} (h : M' * M = 1) : gQ M' = (gQ M)⁻¹ := by
  have hM : IsUnit M := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_of_left_inverse h)
  have hM' : IsUnit M' := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_of_right_inverse h)
  rw [eq_inv_iff_mul_eq_one, ← adelicOfRational_mul hM' hM, h, gQ_one_eq_one]

theorem isUnit_cbar_of_isUnit {M : Matrix (Fin N) (Fin N) k} (h : IsUnit M) : IsUnit (conjMatrix₂ M) :=
  h.map (IsCMField.complexConj k).toRingEquiv.toRingHom.mapMatrix

theorem bar_gQ_eq_gQ_cbar (g : GlobalChoices k) {M : Matrix (Fin N) (Fin N) k} (h : IsUnit M) : g.bar (gQ M) = gQ (conjMatrix₂ M) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  simp only [GlobalChoices.bar]
  rw [GeneralLinearGroup.map_apply, val_adelicOfRational h, val_adelicOfRational (isUnit_cbar_of_isUnit h), map_apply, map_apply]
  exact g.hc.2 _

theorem adelicOfRational_mem_rationalGL {M : Matrix (Fin N) (Fin N) k} (h : IsUnit M) : gQ M ∈ RationalGeneralLinear k N := by
  refine ⟨h.unit, Units.ext (Matrix.ext fun i j => ?_)⟩
  rw [GeneralLinearGroup.map_apply, val_adelicOfRational h]
  rfl

theorem adelicOfRational_mem_symmetricSpace (g : GlobalChoices k) {M : Matrix (Fin N) (Fin N) k} (hM : InSymmetricSpace (cmComplexConjugation k) M) : g.InAdelicSymmetricSpace (gQ M) := by
  have h1 : M * conjMatrix₂ M = 1 := hM
  have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_of_right_inverse h1)
  unfold GlobalChoices.InAdelicSymmetricSpace
  rw [bar_gQ_eq_gQ_cbar g hu, ← adelicOfRational_mul hu (isUnit_cbar_of_isUnit hu), h1, gQ_one_eq_one]

theorem adelicScalar_coe_eq_smul_one (t : (RamanujanSelberg.Ad k)ˣ) :
    ((RamanujanSelberg.blockScalarDiagonal N t : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) = (t : RamanujanSelberg.Ad k) • (1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) := by
  refine Matrix.ext fun i j => ?_
  simp [RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal, Matrix.one_apply]

theorem adelicScalar_comm_rank (t : (RamanujanSelberg.Ad k)ˣ) (x : RamanujanSelberg.G k N) : RamanujanSelberg.blockScalarDiagonal N t * x = x * RamanujanSelberg.blockScalarDiagonal N t :=
  Units.ext (by rw [Units.val_mul, Units.val_mul, adelicScalar_coe_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one])

theorem adelicScalar_mul_eq (t t' : (RamanujanSelberg.Ad k)ˣ) : (RamanujanSelberg.blockScalarDiagonal N t : RamanujanSelberg.G k N) * RamanujanSelberg.blockScalarDiagonal N t' = RamanujanSelberg.blockScalarDiagonal N (t * t') :=
  Units.ext (by rw [Units.val_mul, adelicScalar_coe_eq_smul_one, adelicScalar_coe_eq_smul_one, adelicScalar_coe_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, smul_smul, Units.val_mul, mul_comm])

theorem adelicScalar_one₂ : (RamanujanSelberg.blockScalarDiagonal N 1 : RamanujanSelberg.G k N) = 1 :=
  Units.ext (by rw [adelicScalar_coe_eq_smul_one, Units.val_one, one_smul, Units.val_one])

theorem gQ_smul_eq_dia_mul {M : Matrix (Fin N) (Fin N) k} (hM : IsUnit M) (z : kˣ) :
    gQ ((z : k) • M) = RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * gQ M := by
  have hzM : IsUnit ((z : k) • M) := (Matrix.isUnit_iff_isUnit_det _).mpr (by
    rw [det_smul]; exact (z.isUnit.pow _).mul ((Matrix.isUnit_iff_isUnit_det _).mp hM))
  refine Units.ext ?_
  rw [Units.val_mul, adelicScalar_coe_eq_smul_one, val_adelicOfRational hzM, val_adelicOfRational hM, Matrix.smul_mul, Matrix.one_mul]
  ext i j
  simp

end ArtinGaloisProofs.RankOrbits
