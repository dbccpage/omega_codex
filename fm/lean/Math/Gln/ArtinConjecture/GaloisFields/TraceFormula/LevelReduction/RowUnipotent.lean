import Gln.ArtinConjecture.GaloisFields.TraceFormula.LevelReduction.TotalPushforward
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.StepLeftSideReduction
open ArtinGalois.EllipticWhittakerLocal

theorem core_row {K : Type} [Field K] {n : ℕ} (i : ℕ) (A B Z : Matrix (Fin n) (Fin n) K) (yv ξv T sE TB : Fin n → K)
    (hA : A = B - vecMulVec (B *ᵥ ev n i - ev n i) yv - vecMulVec (ev n i) ξv + vecMulVec (B *ᵥ ev n i) sE +
      vecMulVec (ev n i) TB)
    (hZe : Z *ᵥ ev n i = ev n i) (hZs : yv ᵥ* Z = yv + sE) (hsZ : sE ᵥ* Z = sE) (hBr : (yv - ξv) ᵥ* B = yv - ξv)
    (hTB : T ᵥ* B = TB) (h1 : yv ⬝ᵥ ev n i = 0) (h2 : ξv ⬝ᵥ ev n i = 0) (h3 : sE ⬝ᵥ ev n i = 0)
    (h4 : TB ⬝ᵥ ev n i = 0) :
    A * Z * (1 + vecMulVec (ev n i) yv) = (1 + vecMulVec (ev n i) (yv - ξv + T)) * (B * Z) := by
  have hAe : A *ᵥ ev n i = B *ᵥ ev n i := by
    rw [hA]
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, h1, h2, h3, h4, MulOpposite.op_zero,
      zero_smul, sub_zero, add_zero]
  have e1 : A * Z * (1 + vecMulVec (ev n i) yv) = A * Z + vecMulVec (B *ᵥ ev n i) yv := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_vecMulVec, ← Matrix.mulVec_mulVec, hZe, hAe]
  have e2 : A * Z = B * Z - vecMulVec (B *ᵥ ev n i - ev n i) (yv + sE) - vecMulVec (ev n i) (ξv ᵥ* Z) +
      vecMulVec (B *ᵥ ev n i) sE + vecMulVec (ev n i) (TB ᵥ* Z) := by
    rw [hA]
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.vecMulVec_mul, hZs, hsZ]
  have e3 : (1 + vecMulVec (ev n i) (yv - ξv + T)) * (B * Z) =
      B * Z + vecMulVec (ev n i) ((yv - ξv + TB) ᵥ* Z) := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.vecMulVec_mul, ← Matrix.vecMul_vecMul, Matrix.add_vecMul, hBr, hTB]
  rw [e1, e2, e3]
  ext a b
  simp only [Matrix.add_apply, Matrix.sub_apply, vecMulVec_apply, Matrix.add_vecMul, Matrix.sub_vecMul, hZs,
    Pi.add_apply, Pi.sub_apply]
  ring

def tE {K : Type} [Zero K] (n j : ℕ) (t : Fin (n - j) → K) : Fin n → K := fun c =>
  if h : j ≤ c.val then t ⟨c.val - j, by omega⟩ else 0

theorem tE_dotProduct_ev_eq_zero {K : Type} [Field K] (n j : ℕ) (t : Fin (n - j) → K) (i : ℕ) (hi : i < j) :
    tE n j t ⬝ᵥ ev n i = 0 :=
  Finset.sum_eq_zero fun c _ => by
    simp only [tE, ev]; split_ifs <;> first | (exfalso; omega) | simp

theorem oneAddRowMatrix_mul_oneAddRowMatrix {K : Type} [Field K] (n i : ℕ) (a b : Fin n → K) (ha : a ⬝ᵥ ev n i = 0) :
    oneAddRowMatrix n i a * oneAddRowMatrix n i b = oneAddRowMatrix n i (a + b) := by
  simp only [oneAddRowMatrix, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.vecMulVec_mul]
  have h2 : a ᵥ* vecMulVec (ev n i) b = 0 := by
    funext c
    simp only [vecMul, dotProduct, vecMulVec_apply, Pi.zero_apply]
    rw [show (∑ x, a x * (ev n i x * b c)) = (∑ x, a x * ev n i x) * b c by rw [Finset.sum_mul]; simp [mul_assoc]]
    rw [show (∑ x, a x * ev n i x) = a ⬝ᵥ ev n i from rfl, ha, zero_mul]
  rw [h2, vecMulVec_zero, add_zero, vecMulVec_add]
  abel

end ArtinGaloisProofs.StepLeftSideReduction
