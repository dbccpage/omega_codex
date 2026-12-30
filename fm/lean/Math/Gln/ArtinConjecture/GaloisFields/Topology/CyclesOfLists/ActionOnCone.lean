import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.AnalyticData
set_option autoImplicit false
open Matrix Complex
open scoped ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ListUniversalCoefficients
open ArtinGalois.Z

theorem hermitianCoords_hermitianMatrix_eq_self {N : ℕ} (y : Fin N → Fin N → ℝ) : un (hm y) = y := by
  funext a b; simp [un, hm]; ring

theorem hermitianMatrix_isHermitian {N : ℕ} (y : Fin N → Fin N → ℝ) : (hm y).IsHermitian := by
  ext a b
  apply Complex.ext <;> simp [hm] <;> ring

theorem hermitianMatrix_hermitianCoords_eq_self {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (h : M.IsHermitian) : hm (un M) = M := by
  ext a b
  have hba : M b a = star (M a b) := (h.apply b a).symm
  apply Complex.ext <;> simp [hm, un, hba] <;> ring

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem act_mul (g h : GL (Fin N) K) (x : X.H) : X.act (g * h) x = X.act g (X.act h x) := by
  funext σ
  simp only [Setup.act]
  rw [hermitianMatrix_hermitianCoords_eq_self _ (isHermitian_mul_mul_conjTranspose _ (hermitianMatrix_isHermitian _))]
  simp [Units.val_mul, Matrix.map_mul, conjTranspose_mul, Matrix.mul_assoc]

theorem act_one (x : X.H) : X.act 1 x = x := by
  funext σ
  simp [Setup.act, hermitianCoords_hermitianMatrix_eq_self]

theorem act_cone (g : GL (Fin N) K) (x : X.H) (hx : x ∈ X.cone) : X.act g x ∈ X.cone := by
  intro σ
  simp only [Setup.act]
  rw [hermitianMatrix_hermitianCoords_eq_self _ (isHermitian_mul_mul_conjTranspose _ (hermitianMatrix_isHermitian _))]
  have hu : IsUnit (g.val.map σ.1) := IsUnit.map (σ.1 : K →+* ℂ).mapMatrix g.isUnit
  exact (hx σ).mul_mul_conjTranspose_same (vecMul_injective_iff_isUnit.mpr hu)

def x0 : X.H := fun _ => un 1

theorem x0_cone : x0 X ∈ X.cone := by
  intro σ
  simp only [x0]
  rw [hermitianMatrix_hermitianCoords_eq_self _ isHermitian_one]
  exact PosDef.one

end ArtinGaloisProofs.ListUniversalCoefficients
