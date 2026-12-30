import Gln.ForMathlib.LinearAlgebra.Denominator.Basic
import Gln.ForMathlib.LinearAlgebra.Integral.IntegerMatrix
import Gln.ForMathlib.LinearAlgebra.Congruence.Minkowski
import Gln.ForMathlib.LinearAlgebra.PositiveForm.Determinant
import Gln.ForMathlib.Compatibility02.LemmasPart02
later_mathlib

theorem Int.abs_cast_le_sq (m : ℤ) : |(m : ℝ)| ≤ (m : ℝ) ^ 2 := by
  exact_mod_cast Int.natCast_natAbs m ▸ Int.natAbs_le_self_sq m

namespace Matrix

variable {ι κ : Type*} [Fintype ι] {Y : Matrix ι ι ℝ}

theorem PosDef.exists_pos_le_dotProduct_intCast (hY : Y.PosDef) :
    ∃ c > (0 : ℝ), ∀ r : ι → ℤ, r ≠ 0 → c ≤ (Int.cast ∘ r) ⬝ᵥ Y *ᵥ (Int.cast ∘ r) := by
  obtain ⟨c, hc, le⟩ := hY.exists_pos_mul_dotProduct_self_le
  refine ⟨c, hc, fun r hr => ?_⟩
  have one_le : 1 ≤ r ⬝ᵥ r := dotProduct_self_star_pos_iff.2 hr
  calc c ≤ c * (r ⬝ᵥ r : ℤ) := le_mul_of_one_le_right hc.le (mod_cast one_le)
    _ = c * ((Int.cast ∘ r) ⬝ᵥ (Int.cast ∘ r)) := by simp [dotProduct]
    _ ≤ (Int.cast ∘ r) ⬝ᵥ Y *ᵥ (Int.cast ∘ r) := le _

theorem PosDef.finite_setOf_int_dotProduct_mulVec_le (hY : Y.PosDef) (b : ℝ) :
    {r : ι → ℤ | (Int.cast ∘ r) ⬝ᵥ Y *ᵥ (Int.cast ∘ r) ≤ b}.Finite := by
  classical
  have closed := Topology.IsClosedEmbedding.piMap fun _ : ι ↦ Int.isClosedEmbedding_coe_real
  exact (closed.isCompact_preimage (hY.isCompact_setOf_dotProduct_le b)).finite_of_discrete

theorem PosDef.finite_setOf_int_form_mulVec_le (hY : Y.PosDef) (c : ℝ) : {e : Matrix ι ι ℤ |
    ∀ v, (e.map (↑) *ᵥ v) ⬝ᵥ Y *ᵥ (e.map (↑) *ᵥ v) ≤ c * (v ⬝ᵥ Y *ᵥ v)}.Finite := by
  classical
  have columns := Set.Finite.pi' fun j ↦ hY.finite_setOf_int_dotProduct_mulVec_le (c * Y j j)
  refine (columns.preimage transpose_injective.injOn).subset fun e bounded j ↦ ?_
  simpa using! bounded (Pi.single j 1)

open scoped ComplexOrder in
theorem PosDef.map_ofReal [DecidableEq ι] (hY : Y.PosDef) : (Y.map Complex.ofReal).PosDef :=
  hY.posSemidef.map_ofReal.posDef_iff_isUnit.2 (hY.isUnit.map Complex.ofRealHom.mapMatrix)

def gramCols (Q : Matrix ι ι ℝ) (P : Matrix ι κ ℤ) : Matrix κ κ ℝ :=
  (P.map ((↑) : ℤ → ℝ))ᵀ * Q * P.map ((↑) : ℤ → ℝ)

theorem gramCols_apply (Q : Matrix ι ι ℝ) (P : Matrix ι κ ℤ) (i j : κ) :
    Q.gramCols P i j = (Int.cast ∘ P.col i) ⬝ᵥ Q *ᵥ (Int.cast ∘ P.col j) := by
  rw [gramCols, Matrix.mul_assoc]
  rfl

theorem gramCols_one [DecidableEq ι] (Q : Matrix ι ι ℝ) : Q.gramCols (1 : Matrix ι ι ℤ) = Q := by
  simp [gramCols]

theorem gramCols_mul [Fintype κ] {μ : Type*} (Q : Matrix ι ι ℝ) (P : Matrix ι κ ℤ)
    (P' : Matrix κ μ ℤ) : Q.gramCols (P * P') = (Q.gramCols P).gramCols P' := by
  simp only [gramCols, map_mul_intCast_rect, transpose_mul, Matrix.mul_assoc]

theorem PosDef.gramCols [DecidableEq ι] {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) (P : GL ι ℤ) :
    (Q.gramCols P.1).PosDef := by
  have unit : IsUnit (P.1.map ((↑) : ℤ → ℝ)) := P.isUnit.map (Int.castRingHom ℝ).mapMatrix
  exact hQ.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit unit)

theorem det_gramCols [DecidableEq ι] (Y : Matrix ι ι ℝ) (U : GL ι ℤ) :
    (Y.gramCols U.val).det = Y.det := by
  rw [gramCols, det_mul, det_mul, det_transpose, ← Int.cast_det]
  rcases Int.isUnit_iff.1 (isUnits_det_units U) with det_eq | det_eq <;> simp [det_eq]

end Matrix
