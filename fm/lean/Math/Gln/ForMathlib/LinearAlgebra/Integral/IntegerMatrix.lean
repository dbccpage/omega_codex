import Gln.ForMathlib.Compatibility02.Lemmas
import Gln.ForMathlib.Compatibility02.LemmasPart02
later_mathlib

namespace Matrix

instance instIsTorsionFree {m n R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [Module.IsTorsionFree R M] : Module.IsTorsionFree R (Matrix m n M) :=
  inferInstanceAs (Module.IsTorsionFree R (m → n → M))

variable {l m n : Type} [Fintype m]

theorem intCast_comp_mulVec {ι κ R : Type*} [Fintype ι] [Ring R] (A : Matrix κ ι ℤ) (a : ι → ℤ) :
    ((↑) ∘ (A *ᵥ a) : κ → R) = A.map (↑) *ᵥ ((↑) ∘ a) :=
  funext ((Int.castRingHom R).map_mulVec A a)

theorem map_intCast_mul_eq_one {ι κ R : Type*} [Fintype κ] [DecidableEq ι] [Ring R]
    {A : Matrix ι κ ℤ} {B : Matrix κ ι ℤ} (mul_eq : A * B = 1) :
    A.map (Int.cast : ℤ → R) * B.map (Int.cast : ℤ → R) = 1 := by
  simp [← map_mul_intCast_rect, mul_eq]

theorem map_intCast_mul_eq_smul_one [DecidableEq l] {R : Type} [Ring R] {A : Matrix l m ℤ}
    {B : Matrix m l ℤ} {k : ℤ} (mul_eq : A * B = k • 1) :
    A.map (Int.cast : ℤ → R) * B.map (Int.cast : ℤ → R) = k • 1 := by
  rw [← map_mul_intCast_rect, mul_eq, Matrix.map_smul _ _ (by simp),
    Matrix.map_one _ Int.cast_zero Int.cast_one]

theorem mul_left_cancel_of_mulVec_injective {R : Type*} [Semiring R] {A : Matrix l m R}
    (injective : Function.Injective A.mulVec) {X Y : Matrix m n R} (mul_eq : A * X = A * Y) :
    X = Y :=
  ext_col fun j ↦ injective (funext fun i ↦ congrFun₂ mul_eq i j)

theorem bijective_mulVec_map_intCast [DecidableEq m] {ψ : Matrix m m ℤ} (det_ne : ψ.det ≠ 0) :
    Function.Bijective (ψ.map (Int.cast : ℤ → ℝ)).mulVec := by
  have unit : IsUnit (ψ.map (Int.cast : ℤ → ℝ)) := by
    rwa [isUnit_iff_isUnit_det, ← Int.cast_det, isUnit_iff_ne_zero, Int.cast_ne_zero]
  exact ⟨mulVec_injective_of_isUnit unit, mulVec_surjective_iff_isUnit.mpr unit⟩

theorem natAbs_det_nsmul [DecidableEq m] (k : ℕ) (B : Matrix m m ℤ) :
    (k • B).det.natAbs = k ^ Fintype.card m * B.det.natAbs := by
  rw [← natCast_zsmul, det_smul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]

theorem natCard_quotient_range_mulVecLin [DecidableEq m] {B : Matrix m m ℤ} (det_ne : B.det ≠ 0) :
    Nat.card ((m → ℤ) ⧸ B.mulVecLin.range) = B.det.natAbs := by
  rw [← LinearMap.det_toLin' B]
  exact (B.mulVecLin.range.natAbs_det_equiv
    (LinearEquiv.ofInjective _ (mulVec_injective_of_det_ne_zero det_ne))).symm

variable [Fintype l]

theorem exists_mul_eq_smul_one_of_injective [DecidableEq m] {A : Matrix l m ℤ}
    (injective : Function.Injective (A.map (Int.cast : ℤ → ℝ)).mulVec) :
    ∃ (k : ℤ) (B : Matrix m l ℤ), k ≠ 0 ∧ B * A = k • 1 := by
  have posDef : ((Aᵀ * A).map (Int.cast : ℤ → ℝ)).PosDef := by
    simpa [map_mul_intCast_rect, transpose_map] using PosDef.conjTranspose_mul_self _ injective
  have det_pos : (0 : ℝ) < (Aᵀ * A).det := by simpa only [Int.cast_det] using posDef.det_pos
  exact ⟨_, (Aᵀ * A).adjugate * Aᵀ, mod_cast det_pos.ne', by rw [Matrix.mul_assoc, adjugate_mul]⟩

end Matrix
