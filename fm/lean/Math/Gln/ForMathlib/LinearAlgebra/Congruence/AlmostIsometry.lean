import Gln.ForMathlib.LinearAlgebra.PositiveForm.IntegralVectors
import Gln.ForMathlib.LinearAlgebra.Spectrum.Real

theorem Matrix.dvd_sub_one_of_map_eq_one {ι : Type} [DecidableEq ι] {N : ℕ} {T : Matrix ι ι ℤ}
    (congruent : T.map ((↑) : ℤ → ZMod N) = 1) (i j : ι) : (N : ℤ) ∣ (T - 1) i j := by
  simpa [← ZMod.intCast_zmod_eq_zero_iff_dvd, sub_eq_zero, Matrix.one_apply] using
    congrFun₂ congruent i j

namespace Matrix.PosDef

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℝ} (hQ : Q.PosDef)
include hQ

theorem eq_one_of_isometry_of_map_eq_one {T : Matrix ι ι ℤ} {M : ℕ} (hM : 3 ≤ M)
    (congruent : T.map ((↑) : ℤ → ZMod M) = 1) (isometry : Q.gramCols T = Q) : T = 1 := by
  let S := {X : Matrix ι ι ℤ | Q.gramCols X = Q}
  have finite : S.Finite := (hQ.finite_setOf_int_form_mulVec_le 1).subset fun X hX v => by
    rw [← dotProduct_transpose_mul_mul_mulVec, ← Matrix.gramCols, hX.out, one_mul]
  have stable (X) (hX : X ∈ S) : T * X ∈ S := by simpa [S, gramCols_mul, isometry] using hX
  simpa using mul_eq_mul_of_finite hM (Int.castRingHom _) congruent (B := 1) (by simp) finite
    (fun X hX => ⟨_, stable X hX, (mul_one _).symm⟩) Q.gramCols_one

end Matrix.PosDef
