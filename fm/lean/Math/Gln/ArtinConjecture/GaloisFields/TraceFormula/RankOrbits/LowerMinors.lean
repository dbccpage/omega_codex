import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.HeckeOperatorsL2
import Gln.ArtinConjecture.GaloisFields.TraceFormula.RankOrbits.Defs
import Gln.ArtinConjecture.GaloisFields.RealGroups.SymmetricSpaceMinors.CornerMinors
import Gln.ArtinConjecture.GaloisFields.LinearAlgebra.TwistedConjugacyOrbits.RankOneStep
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RankOrbits
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGaloisProofs.LowerMinorVanishing
variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem conjMatrix_mul_eq (A B : Matrix (Fin N) (Fin N) k) : conjMatrix₂ (A * B) = conjMatrix₂ A * conjMatrix₂ B :=
  ArtinGaloisProofs.ka1.bar_mul (cmComplexConjugation k) A B

theorem conjMatrix_one_eq : conjMatrix₂ (1 : Matrix (Fin N) (Fin N) k) = 1 := by
  ext i j; simp [conjMatrix₂, Matrix.one_apply]

theorem unitriangular_cbar {u : Matrix (Fin N) (Fin N) k} (hu : IsUpperUnitriangular₆ u) : IsUpperUnitriangular₆ (conjMatrix₂ u) := unitri_bar (cmComplexConjugation k) hu

theorem ne_zero_of_norm {z : k} (hz : z * IsCMField.complexConj k z = 1) : z ≠ 0 := by
  rintro rfl; simp at hz

theorem norm_mul {z z' : k} (hz : z * IsCMField.complexConj k z = 1) (hz' : z' * IsCMField.complexConj k z' = 1) :
    (z * z') * IsCMField.complexConj k (z * z') = 1 := by
  rw [map_mul]; calc z * z' * (IsCMField.complexConj k z * IsCMField.complexConj k z')
      = (z * IsCMField.complexConj k z) * (z' * IsCMField.complexConj k z') := by ring
    _ = 1 := by rw [hz, hz', one_mul]

theorem comp {M M' T u v u' v' : Matrix (Fin N) (Fin N) k} {z z' : k}
    (h : v * M * conjMatrix₂ u = z • M') (h' : v' * M' * conjMatrix₂ u' = z' • T) :
    (v' * v) * M * conjMatrix₂ (u * u') = (z * z') • T := by
  rw [conjMatrix_mul_eq]
  calc (v' * v) * M * (conjMatrix₂ u * conjMatrix₂ u') = v' * (v * M * conjMatrix₂ u) * conjMatrix₂ u' := by simp only [Matrix.mul_assoc]
    _ = v' * (z • M') * conjMatrix₂ u' := by rw [h]
    _ = z • (v' * M' * conjMatrix₂ u') := by rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = (z * z') • T := by rw [h', smul_smul]

theorem inv_rel {M X u v : Matrix (Fin N) (Fin N) k} {z : k} (hvu : v * u = 1) (h : v * M * conjMatrix₂ u = z • X) :
    M = z • (u * X * conjMatrix₂ v) := by
  have huv : u * v = 1 := mul_eq_one_comm.mp hvu
  have hb : conjMatrix₂ u * conjMatrix₂ v = 1 := by rw [← conjMatrix_mul_eq, huv, conjMatrix_one_eq]
  calc M = (u * v) * M * (conjMatrix₂ u * conjMatrix₂ v) := by rw [huv, hb, Matrix.one_mul, Matrix.mul_one]
    _ = u * (v * M * conjMatrix₂ u) * conjMatrix₂ v := by simp only [Matrix.mul_assoc]
    _ = u * (z • X) * conjMatrix₂ v := by rw [h]
    _ = z • (u * X * conjMatrix₂ v) := by rw [Matrix.mul_smul, Matrix.smul_mul]

theorem lowMinor_rel {M X u v : Matrix (Fin N) (Fin N) k} {z : k} (hu : IsUpperUnitriangular₆ u) (hvu : v * u = 1)
    (h : v * M * conjMatrix₂ u = z • X) (r : ℕ) (hr : r ≤ N) : lowMinor M r hr = z ^ r * lowMinor X r hr := by
  rw [inv_rel hvu h]
  exact lowMinor_act hu (unitriangular_cbar (unitri_inv hu hvu)) X z r hr

theorem lowMinor_one {r : ℕ} (hr1 : 1 ≤ r) (h : 2 * r < N) :
    lowMinor (1 : Matrix (Fin N) (Fin N) k) r (by omega) = 0 := by
  unfold lowMinor
  apply det_eq_zero_of_row_eq_zero (⟨0, by omega⟩ : Fin r)
  intro j
  simp only [of_apply]
  rw [Matrix.one_apply_ne]
  intro he
  simp only [Fin.ext_iff] at he
  omega

theorem lowMinor_sCirc_ne {r : ℕ} (hN : 2 * r < N) {a : Matrix (Fin r) (Fin r) k} (ha : IsUnit a.det) :
    lowMinor (sCirc (cmComplexConjugation k) N r a) r (by omega) ≠ 0 := by
  show (ll (sCirc (cmComplexConjugation k) N r a) r (by omega)).det ≠ 0
  rw [ll_sCirc_eq_bar (cmComplexConjugation k) r hN, det_bar]
  simpa using ha.ne_zero

end ArtinGaloisProofs.RankOrbits
