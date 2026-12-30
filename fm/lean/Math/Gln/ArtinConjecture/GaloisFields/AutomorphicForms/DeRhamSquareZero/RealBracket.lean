import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GaloisChainMap.CoordinatePermutation
set_option autoImplicit false
noncomputable section
open NumberField
open scoped Classical Matrix

namespace ArtinGaloisProofs.DerivationBracketCommutator
open ArtinGalois.Fam ArtinGalois.HarmonicFormComparison ArtinGalois.CuspidalCohomologyInputs ArtinGaloisProofs.GaloisConjugateCochains

variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

theorem finP_eq_one_of_isInfM {m : (D.K →+* ℂ) → Matrix (Fin D.N) (Fin D.N) ℂ} {h : RamanujanSelberg.G D.K D.N}
    (H : IsInfM D j m h) : adelicFinitePart D h = 1 :=
  Units.ext (Matrix.ext fun p q => (H.1 p q).trans (Matrix.one_apply).symm)

theorem twistedCoordinate_mul (ι : D.K →+* ℂ) (h h' : RamanujanSelberg.G D.K D.N) :
    twistedInfiniteCoordinate D j ι (h * h') = twistedInfiniteCoordinate D j ι h * twistedInfiniteCoordinate D j ι h' := by
  rw [twistedCoord_eq_ite, twistedCoord_eq_ite, twistedCoord_eq_ite]; split_ifs <;> simp [map_mul]

theorem twistedCoordinate_one (ι : D.K →+* ℂ) : twistedInfiniteCoordinate D j ι 1 = 1 := by
  rw [twistedCoord_eq_ite]; split_ifs <;> simp

theorem isInfM_mul {m m' : (D.K →+* ℂ) → Matrix (Fin D.N) (Fin D.N) ℂ} {h h' : RamanujanSelberg.G D.K D.N}
    (H : IsInfM D j m h) (H' : IsInfM D j m' h') : IsInfM D j (fun ι => m ι * m' ι) (h * h') := by
  refine ⟨fun p q => ?_, fun ι => ?_⟩
  · have e : adelicFinitePart D (h * h') = 1 := by rw [map_mul, finP_eq_one_of_isInfM D j H, finP_eq_one_of_isInfM D j H', one_mul]
    have := congrArg (fun M : FiniteAdelicGL₁₁ D => M.val p q) e
    exact this.trans Matrix.one_apply
  · rw [twistedCoordinate_mul, Units.val_mul, H.2 ι, H'.2 ι]

theorem rl_zero_apply (ι : D.K →+* ℂ) : rl D j 0 ι = 0 := by
  have := realToLie_smul D j 0 0 ι
  rwa [zero_smul, zero_smul] at this

theorem ex_zero : ex D j 0 = 1 := by
  refine infiniteLift_unique D j (ex_spec D j 0) ⟨fun p q => ?_, fun ι => ?_⟩
  · have := congrArg (fun M : FiniteAdelicGL₁₁ D => M.val p q) (map_one (adelicFinitePart D))
    exact this.trans Matrix.one_apply
  · show (twistedInfiniteCoordinate D j ι 1 : Matrix (Fin D.N) (Fin D.N) ℂ) = NormedSpace.exp (rl D j 0 ι)
    rw [rl_zero_apply, NormedSpace.exp_zero, twistedCoordinate_one, Units.val_one]

theorem exp_neg_conjTranspose (M : Matrix (Fin D.N) (Fin D.N) ℂ) :
    NormedSpace.exp (-Mᴴ) = ((NormedSpace.exp M)ᴴ)⁻¹ := by
  rw [Matrix.exp_neg, Matrix.exp_conjTranspose]

theorem ex_mul_eq (Y₁ Y₂ Y₃ Y₄ : RealLieAlgebraCoordinates D j)
    (h : ∀ i : EmbeddingsInPhi D j, NormedSpace.exp (Matrix.of (Y₁ i)) * NormedSpace.exp (Matrix.of (Y₂ i)) =
      NormedSpace.exp (Matrix.of (Y₃ i)) * NormedSpace.exp (Matrix.of (Y₄ i))) :
    ex D j Y₁ * ex D j Y₂ = ex D j Y₃ * ex D j Y₄ := by
  refine infiniteLift_unique D j (isInfM_mul D j (ex_spec D j Y₁) (ex_spec D j Y₂)) ?_
  have e : (fun ι => NormedSpace.exp (rl D j Y₁ ι) * NormedSpace.exp (rl D j Y₂ ι)) =
      (fun ι => NormedSpace.exp (rl D j Y₃ ι) * NormedSpace.exp (rl D j Y₄ ι)) := by
    funext ι
    by_cases hp : Phi D j ι
    · rw [realToLie_eq_of_cmType D j _ ι hp, realToLie_eq_of_cmType D j _ ι hp, realToLie_eq_of_cmType D j _ ι hp, realToLie_eq_of_cmType D j _ ι hp]; exact h ⟨ι, hp⟩
    · rw [rl_eq_neg_conjTranspose_of_not_phi D j _ ι hp, rl_eq_neg_conjTranspose_of_not_phi D j _ ι hp, rl_eq_neg_conjTranspose_of_not_phi D j _ ι hp, rl_eq_neg_conjTranspose_of_not_phi D j _ ι hp, exp_neg_conjTranspose, exp_neg_conjTranspose,
        exp_neg_conjTranspose, exp_neg_conjTranspose, ← Matrix.mul_inv_rev, ← Matrix.mul_inv_rev, ← Matrix.conjTranspose_mul,
        ← Matrix.conjTranspose_mul, h]
  rw [e]; exact isInfM_mul D j (ex_spec D j Y₃) (ex_spec D j Y₄)

def bR (U V : RealLieAlgebraCoordinates D j) : RealLieAlgebraCoordinates D j := fun ι =>
  (Matrix.of (U ι) * Matrix.of (V ι) - Matrix.of (V ι) * Matrix.of (U ι) : Matrix (Fin D.N) (Fin D.N) ℂ)

theorem of_Y1_eq_inv_two_smul_sub_conjTranspose (Z : ComplexLieAlgebraCoordinates D) (ι : EmbeddingsInPhi D j) :
    Matrix.of (Y1 D j Z ι) = (2 : ℂ)⁻¹ • (Z ι.1 - (Z (cj D ι.1))ᴴ) := by
  ext p q; simp [Y1, div_eq_inv_mul]

theorem of_Y2 (Z : ComplexLieAlgebraCoordinates D) (ι : EmbeddingsInPhi D j) :
    Matrix.of (Y2 D j Z ι) = (2 * Complex.I)⁻¹ • (Z ι.1 + (Z (cj D ι.1))ᴴ) := by
  ext p q; simp [Y2, div_eq_inv_mul]

theorem cI2 : (2 * Complex.I)⁻¹ * (2 * Complex.I)⁻¹ = -(2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ := by
  rw [show (2 * Complex.I)⁻¹ * (2 * Complex.I)⁻¹ = ((2 * Complex.I) * (2 * Complex.I))⁻¹ from
    (mul_inv _ _).symm, show (2 * Complex.I) * (2 * Complex.I) = -4 by ring_nf; rw [Complex.I_sq]; ring]
  norm_num

theorem Y1_bracket (Z Z' : ComplexLieAlgebraCoordinates D) :
    Y1 D j (complexLieBracket D Z Z') = bR D j (Y1 D j Z) (Y1 D j Z') - bR D j (Y2 D j Z) (Y2 D j Z') := by
  funext ι
  apply Matrix.of.injective
  show Matrix.of (Y1 D j (complexLieBracket D Z Z') ι) = Matrix.of (Y1 D j Z ι) * Matrix.of (Y1 D j Z' ι) -
    Matrix.of (Y1 D j Z' ι) * Matrix.of (Y1 D j Z ι) - (Matrix.of (Y2 D j Z ι) * Matrix.of (Y2 D j Z' ι) -
    Matrix.of (Y2 D j Z' ι) * Matrix.of (Y2 D j Z ι))
  rw [of_Y1_eq_inv_two_smul_sub_conjTranspose, of_Y1_eq_inv_two_smul_sub_conjTranspose, of_Y1_eq_inv_two_smul_sub_conjTranspose, of_Y2, of_Y2]
  simp only [complexLieBracket, smul_mul_smul_comm, cI2, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
  simp only [sub_mul, mul_sub, add_mul, mul_add, neg_mul, neg_smul]
  module

theorem Y2_bracket (Z Z' : ComplexLieAlgebraCoordinates D) :
    Y2 D j (complexLieBracket D Z Z') = bR D j (Y1 D j Z) (Y2 D j Z') + bR D j (Y2 D j Z) (Y1 D j Z') := by
  funext ι
  apply Matrix.of.injective
  show Matrix.of (Y2 D j (complexLieBracket D Z Z') ι) = Matrix.of (Y1 D j Z ι) * Matrix.of (Y2 D j Z' ι) -
    Matrix.of (Y2 D j Z' ι) * Matrix.of (Y1 D j Z ι) + (Matrix.of (Y2 D j Z ι) * Matrix.of (Y1 D j Z' ι) -
    Matrix.of (Y1 D j Z' ι) * Matrix.of (Y2 D j Z ι))
  rw [of_Y1_eq_inv_two_smul_sub_conjTranspose, of_Y1_eq_inv_two_smul_sub_conjTranspose, of_Y2, of_Y2, of_Y2]
  simp only [complexLieBracket, smul_mul_smul_comm, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
  have e1 : (2 : ℂ)⁻¹ * (2 * Complex.I)⁻¹ = (2 * Complex.I)⁻¹ * (2 : ℂ)⁻¹ := mul_comm _ _
  have e2 : (2 * Complex.I)⁻¹ = (2 * Complex.I)⁻¹ * 2 * (2 : ℂ)⁻¹ := by field_simp
  simp only [sub_mul, mul_sub, add_mul, mul_add, e1]
  rw [e2]
  module

end ArtinGaloisProofs.DerivationBracketCommutator
