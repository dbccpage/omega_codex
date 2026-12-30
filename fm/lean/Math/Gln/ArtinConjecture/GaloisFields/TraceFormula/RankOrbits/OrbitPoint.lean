import Gln.ArtinConjecture.GaloisFields.TraceFormula.RankOrbits.NormOneScalars
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RankOrbits
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGaloisProofs.LowerMinorVanishing
variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem bar_bar_g (g : GlobalChoices k) (hcc : ∀ x, g.c (g.c x) = x) (x : RamanujanSelberg.G k N) : g.bar (g.bar x) = x :=
  Units.ext (Matrix.ext fun i j => by
    simp only [GlobalChoices.bar]; rw [GeneralLinearGroup.map_apply, GeneralLinearGroup.map_apply]; exact hcc _)

theorem bar_mul_g (g : GlobalChoices k) (x y : RamanujanSelberg.G k N) : g.bar (x * y) = g.bar x * g.bar y := by
  simp only [GlobalChoices.bar, map_mul]

theorem bar_inv_g (g : GlobalChoices k) (x : RamanujanSelberg.G k N) : g.bar x⁻¹ = (g.bar x)⁻¹ := by
  simp only [GlobalChoices.bar, map_inv]

theorem act_mem_symmetricSpace_of_mem (g : GlobalChoices k) (hcc : ∀ x, g.c (g.c x) = x) {X : RamanujanSelberg.G k N} (hX : g.InAdelicSymmetricSpace X) (u : RamanujanSelberg.G k N) :
    g.InAdelicSymmetricSpace (g.act X u) := by
  unfold GlobalChoices.InAdelicSymmetricSpace GlobalChoices.act at *
  rw [bar_mul_g, bar_mul_g, bar_inv_g, bar_bar_g g hcc]
  calc u⁻¹ * X * g.bar u * ((g.bar u)⁻¹ * g.bar X * u) = u⁻¹ * (X * g.bar X) * u := by group
    _ = 1 := by rw [hX, mul_one, inv_mul_cancel]

theorem act_scalar_mul_eq_scalar_mul_act (g : GlobalChoices k) (t : (RamanujanSelberg.Ad k)ˣ) (X u : RamanujanSelberg.G k N) : g.act (RamanujanSelberg.blockScalarDiagonal N t * X) u = RamanujanSelberg.blockScalarDiagonal N t * g.act X u := by
  unfold GlobalChoices.act
  rw [← mul_assoc, ← adelicScalar_comm_rank t u⁻¹]
  simp only [mul_assoc]

theorem act_split (g : GlobalChoices k) {S y v : Matrix (Fin N) (Fin N) k} (hS : IsUnit S) (hvy : v * y = 1) (u : RamanujanSelberg.G k N) :
    g.act (gQ (v * S * conjMatrix₂ y)) u = g.act (gQ S) (gQ y * u) := by
  have hy : IsUnit y := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_of_left_inverse hvy)
  have hv : IsUnit v := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_of_right_inverse hvy)
  unfold GlobalChoices.act
  rw [adelicOfRational_mul (hv.mul hS) (isUnit_cbar_of_isUnit hy), adelicOfRational_mul hv hS, gQ_eq_inv_of_mul_eq_one hvy, ← bar_gQ_eq_gQ_cbar g hy, bar_mul_g]
  group

theorem det_eq_one_of_isRankSectionMatrix {r : ℕ} {y : Matrix (Fin N) (Fin N) k} (hy : IsRankSectionMatrix N r y) : y.det = 1 := by
  rw [det_of_isUpperTriangular (unitri_upper hy.1)]
  exact Finset.prod_eq_one fun i _ => hy.1.1 i

theorem inv_mul_of_isRankSectionMatrix {r : ℕ} {y : Matrix (Fin N) (Fin N) k} (hy : IsRankSectionMatrix N r y) : y⁻¹ * y = 1 :=
  nonsing_inv_mul y (by rw [det_eq_one_of_isRankSectionMatrix hy]; exact isUnit_one)

theorem mul_inv_of_isRankSectionMatrix {r : ℕ} {y : Matrix (Fin N) (Fin N) k} (hy : IsRankSectionMatrix N r y) : y * y⁻¹ = 1 :=
  mul_nonsing_inv y (by rw [det_eq_one_of_isRankSectionMatrix hy]; exact isUnit_one)

def RankOrbitPoint {r : ℕ} (a : GL (Fin r) k) (y : Matrix (Fin N) (Fin N) k) : Matrix (Fin N) (Fin N) k :=
  y⁻¹ * sCirc (cmComplexConjugation k) N r a.val * conjMatrix₂ y

theorem Mm_stabiliser_mul {r : ℕ} (a : GL (Fin r) k) {w y : Matrix (Fin N) (Fin N) k} (hw : IsInUnipotentStabiliser₂ (cmComplexConjugation k) N r w) (hy : IsRankSectionMatrix N r y) :
    RankOrbitPoint a (w * y) = RankOrbitPoint a y := by
  have hwd := inv_mul_of_isRankSectionMatrix hw.1
  have hwd' := mul_inv_of_isRankSectionMatrix hw.1
  have hc := st_comm (cmComplexConjugation k) hw a.val
  have key : w⁻¹ * sCirc (cmComplexConjugation k) N r a.val * conjMatrix₂ w = sCirc (cmComplexConjugation k) N r a.val := by
    calc w⁻¹ * sCirc (cmComplexConjugation k) N r a.val * conjMatrix₂ w = w⁻¹ * (sCirc (cmComplexConjugation k) N r a.val * bar (cmComplexConjugation k) w) := by
          rw [Matrix.mul_assoc]; rfl
      _ = w⁻¹ * (w * sCirc (cmComplexConjugation k) N r a.val) := by rw [hc]
      _ = _ := by rw [← Matrix.mul_assoc, hwd, Matrix.one_mul]
  unfold RankOrbitPoint
  rw [Matrix.mul_inv_rev, conjMatrix_mul_eq]
  calc y⁻¹ * w⁻¹ * sCirc (cmComplexConjugation k) N r a.val * (conjMatrix₂ w * conjMatrix₂ y)
      = y⁻¹ * (w⁻¹ * sCirc (cmComplexConjugation k) N r a.val * conjMatrix₂ w) * conjMatrix₂ y := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [key]

theorem inS_Mm {r : ℕ} (hN : 2 * r < N) (a : GL (Fin r) k) {y : Matrix (Fin N) (Fin N) k} (hy : IsRankSectionMatrix N r y) :
    InSymmetricSpace (cmComplexConjugation k) (RankOrbitPoint a y) := by
  have hS := rankRepresentative_mem_symmetricSpace (cmComplexConjugation k) hN (a := a.val) ((Matrix.isUnit_iff_isUnit_det _).mp a.isUnit)
  unfold InSymmetricSpace at *
  have h1 : conjMatrix₂ y * conjMatrix₂ y⁻¹ = 1 := by rw [← conjMatrix_mul_eq, mul_inv_of_isRankSectionMatrix hy, conjMatrix_one_eq]
  show RankOrbitPoint a y * bar (cmComplexConjugation k) (RankOrbitPoint a y) = 1
  unfold RankOrbitPoint
  rw [ArtinGaloisProofs.ka1.bar_mul, ArtinGaloisProofs.ka1.bar_mul, show bar (cmComplexConjugation k) (conjMatrix₂ y) = y from ArtinGaloisProofs.ka1.bar_bar (cmComplexConjugation k) y]
  calc y⁻¹ * sCirc (cmComplexConjugation k) N r a.val * conjMatrix₂ y * (bar (cmComplexConjugation k) y⁻¹ * bar (cmComplexConjugation k) (sCirc (cmComplexConjugation k) N r a.val) * y)
      = y⁻¹ * (sCirc (cmComplexConjugation k) N r a.val * (conjMatrix₂ y * conjMatrix₂ y⁻¹) * bar (cmComplexConjugation k) (sCirc (cmComplexConjugation k) N r a.val)) * y := by
        simp only [Matrix.mul_assoc]; rfl
    _ = 1 := by rw [h1, Matrix.mul_one, hS, Matrix.mul_one, inv_mul_of_isRankSectionMatrix hy]

theorem isUnit_Mm {r : ℕ} (hN : 2 * r < N) (a : GL (Fin r) k) {y : Matrix (Fin N) (Fin N) k} (hy : IsRankSectionMatrix N r y) :
    IsUnit (RankOrbitPoint a y) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_of_right_inverse (inS_Mm hN a hy))

end ArtinGaloisProofs.RankOrbits
