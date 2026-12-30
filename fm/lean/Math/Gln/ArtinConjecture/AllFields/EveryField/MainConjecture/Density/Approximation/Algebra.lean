import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Defs
noncomputable section
open scoped Matrix
namespace ArtinAllFields.EF.MC.ParallelDensity.ApproximationAlgebra
open ArtinSoluble ArtinSoluble.CA IsLocalRing
open Gal (Mat triangularAlgebraMul opow toMat tri Ot)
variable {n : ℕ} {B C : Type} [CommRing B] [CommRing C] {t μ : Fin n → B} {x y z : Mat n B}

def oinv (t : Fin n → B) (y : Mat n B) : Mat n B := (Ot.of t).symm (Ring.inverse (Ot.of t y))

theorem oinv_eq_of_omul_eq_one (h : triangularAlgebraMul t y z = 1) (h' : triangularAlgebraMul t z y = 1) : oinv t y = z := by
  have a : Ot.of t y * Ot.of t z = 1 := by rw [← Ot.of_algebraMul, h, Ot.of_one]
  have b : Ot.of t z * Ot.of t y = 1 := by rw [← Ot.of_algebraMul, h', Ot.of_one]
  have : Ring.inverse (Ot.of t y) = Ot.of t z := Ring.inverse_unit (⟨_, _, a, b⟩ : (Ot t)ˣ)
  rw [oinv, this, LinearEquiv.symm_apply_apply]

theorem toMat_one_left (y : Mat n B) : toMat (1 : Fin n → B) y = y := by
  ext; simp [Gal.toMat_apply, Gal.wt]

theorem toMat_omul_mul_eq_omul_toMat (μ t : Fin n → B) (x y : Mat n B) :
    toMat μ (triangularAlgebraMul (t * μ) x y) = triangularAlgebraMul t (toMat μ x) (toMat μ y) := by
  ext i k
  simp only [Gal.toMat_apply, Gal.orderMul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h : Gal.cst (t * μ) i m k = Gal.cst t i m k * Gal.cst μ i m k := by
    simp only [Gal.cst, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by split_ifs <;> simp
  rw [h]
  linear_combination (-(Gal.cst t i m k * x i m * y m k)) * Gal.wt_mul μ i m k

theorem toMat_diag (μ : Fin n → B) (y : Mat n B) (i) : toMat μ y i i = y i i := by simp [Gal.toMat_apply]

theorem toMat_tri {up : Bool} (h : y ∈ tri n B up) : toMat μ y ∈ tri n B up := fun i k o => by
  simp [Gal.toMat_apply, Gal.mem_tri.1 h i k o]

theorem omul_mem_tri₂ {up : Bool} (hx : x ∈ tri n B up) (hy : y ∈ tri n B up) : triangularAlgebraMul t x y ∈ tri n B up :=
  Gal.mem_tri.2 fun i k o => by
    rw [Gal.orderMul_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases a : Gal.Out up i m
    · simp [Gal.mem_tri.1 hx i m a]
    have b : Gal.Out up m k := by cases up <;> simp_all [Gal.Out] <;> omega
    simp [Gal.mem_tri.1 hy m k b]

theorem orderMul_diag_of_triangular {up : Bool} (hx : x ∈ tri n B up) (hy : y ∈ tri n B up) (i) : triangularAlgebraMul t x y i i = x i i * y i i := by
  rw [Gal.orderMul_apply, Finset.sum_eq_single i]
  · simp
  · intro m _ hm
    by_cases a : Gal.Out up i m
    · simp [Gal.mem_tri.1 hx i m a]
    have b : Gal.Out up m i := by cases up <;> simp_all [Gal.Out] <;> omega
    simp [Gal.mem_tri.1 hy m i b]
  · simp

theorem tri_transpose {up : Bool} (h : y ∈ tri n B up) : yᵀ ∈ tri n B (!up) := Gal.mem_tri.2 fun i k o =>
  Gal.mem_tri.1 h k i (by cases up <;> simpa [Gal.Out] using o)

theorem omul_omul_cancel_left {a a' : Mat n B} (h : triangularAlgebraMul t a' a = 1) (y : Mat n B) : triangularAlgebraMul t a' (triangularAlgebraMul t a y) = y := by
  rw [← Gal.orderMul_assoc, h, Gal.one_orderMul]

theorem omul_omul_cancel_right {a a' : Mat n B} (h : triangularAlgebraMul t a a' = 1) (y : Mat n B) : triangularAlgebraMul t (triangularAlgebraMul t y a) a' = y := by
  rw [Gal.orderMul_assoc, h, Gal.orderMul_one]

section loc
variable [IsLocalRing B]

theorem near_iff : Near y ↔ y.map (residue B) = 1 := by
  constructor
  · intro h
    ext i k
    have := (residue_eq_zero_iff _).2 (h i k)
    rcases eq_or_ne i k with rfl | ne
    · simpa [sub_eq_zero] using this
    · simpa [Matrix.one_apply_ne ne] using this
  · intro h i k
    refine (residue_eq_zero_iff _).1 ?_
    have := congrFun (congrFun h i) k
    simp only [Matrix.map_apply] at this
    rw [Matrix.sub_apply, map_sub, this]
    rcases eq_or_ne i k with rfl | ne
    · simp
    · simp [Matrix.one_apply_ne ne]

theorem cong_iff {e : ℕ} : Cong e y z ↔ y.map (Ideal.Quotient.mk (maximalIdeal B ^ e)) = z.map (Ideal.Quotient.mk _) := by
  simp only [← Matrix.ext_iff, Matrix.map_apply, Ideal.Quotient.eq]; rfl

theorem near_one : Near (1 : Mat n B) := fun _ _ => by simp

theorem near_omul_of_near (hx : Near x) (hy : Near y) : Near (triangularAlgebraMul t x y) := by
  rw [near_iff] at *; rw [Gal.map_orderMul, hx, hy, Gal.one_orderMul]

theorem near_transpose (hy : Near y) : Near yᵀ := by
  rw [near_iff] at *; rw [Matrix.transpose_map, hy, Matrix.transpose_one]

theorem near_toMat (hy : Near y) : Near (toMat μ y) := by
  rw [near_iff] at *
  rw [Gal.map_toMat, hy, Gal.toMat_one]

theorem exists_inv (h : Near y) : ∃ z, triangularAlgebraMul t y z = 1 ∧ triangularAlgebraMul t z y = 1 := by
  have sur : ∀ w : Mat n B, Near w → Function.Surjective (triangularAlgebraMul t w) := by
    intro w hw
    let L : Mat n B →ₗ[B] Mat n B :=
      { toFun := triangularAlgebraMul t w, map_add' := Gal.orderMul_add t w, map_smul' := fun r a => Gal.orderMul_smul t w a r }
    change Function.Surjective L
    rw [← LinearMap.range_eq_top, eq_top_iff]
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal B) Module.Finite.fg_top
      (by rw [jacobson_eq_maximalIdeal ⊥ bot_ne_top]) fun a _ => ?_
    have e : a = L a + -triangularAlgebraMul t (w - 1) a := by
      have := Gal.add_orderMul t (w - 1) 1 a
      rw [sub_add_cancel, Gal.one_orderMul] at this
      change a = triangularAlgebraMul t w a + _
      rw [this]; abel
    rw [e]
    refine Submodule.add_mem_sup ⟨a, rfl⟩ (neg_mem ?_)
    rw [Matrix.matrix_eq_sum_single (triangularAlgebraMul t (w - 1) a)]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ => ?_
    rw [← mul_one (triangularAlgebraMul t (w - 1) a i k), ← smul_eq_mul, ← Matrix.smul_single]
    refine Submodule.smul_mem_smul ?_ Submodule.mem_top
    rw [Gal.orderMul_apply]
    exact Ideal.sum_mem _ fun m _ => Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (hw i m))
  obtain ⟨z, hz⟩ := sur y h 1
  have nz : Near z := by
    have := congrArg (fun w : Mat n B => w.map (residue B)) hz
    simp only [Gal.map_orderMul, near_iff.1 h, Gal.one_orderMul, Matrix.map_one _ (map_zero _) (map_one _)] at this
    exact near_iff.2 this
  obtain ⟨w, hw⟩ := sur z nz 1
  have : w = y := by rw [← omul_omul_cancel_left hz w, hw, Gal.orderMul_one]
  exact ⟨z, hz, this ▸ hw⟩

theorem omul_oinv_eq_one_of_near (h : Near y) : triangularAlgebraMul t y (oinv t y) = 1 := by
  obtain ⟨z, a, b⟩ := exists_inv (t := t) h; rw [oinv_eq_of_omul_eq_one a b, a]

theorem oinv_omul_eq_one_of_near (h : Near y) : triangularAlgebraMul t (oinv t y) y = 1 := by
  obtain ⟨z, a, b⟩ := exists_inv (t := t) h; rw [oinv_eq_of_omul_eq_one a b, b]

theorem oinv_eq_of_omul_right_eq_one (h : Near y) (e : triangularAlgebraMul t y z = 1) : oinv t y = z := by
  rw [← omul_omul_cancel_left (oinv_omul_eq_one_of_near (t := t) h) z, e, Gal.orderMul_one]

theorem oinv_eq_of_omul_left_eq_one (h : Near y) (e : triangularAlgebraMul t z y = 1) : oinv t y = z := by
  rw [← omul_omul_cancel_right (omul_oinv_eq_one_of_near (t := t) h) z, e, Gal.one_orderMul]

theorem map_oinv_of_near (f : B →+* C) (h : Near y) : (oinv t y).map f = oinv (f ∘ t) (y.map f) :=
  (oinv_eq_of_omul_eq_one (by rw [← Gal.map_orderMul, omul_oinv_eq_one_of_near h]; simp) (by rw [← Gal.map_orderMul, oinv_omul_eq_one_of_near h]; simp)).symm

theorem near_oinv_of_near (h : Near y) : Near (oinv t y) := by
  rw [near_iff, map_oinv_of_near _ h, near_iff.1 h]
  exact oinv_eq_of_omul_eq_one (by simp) (by simp)

theorem orderInv_orderMul (hx : Near x) (hy : Near y) : oinv t (triangularAlgebraMul t x y) = triangularAlgebraMul t (oinv t y) (oinv t x) :=
  oinv_eq_of_omul_right_eq_one (near_omul_of_near hx hy) (by rw [Gal.orderMul_assoc, ← Gal.orderMul_assoc t y, omul_oinv_eq_one_of_near hy, Gal.one_orderMul, omul_oinv_eq_one_of_near hx])

theorem oinv_transpose_of_near (h : Near y) : oinv t yᵀ = (oinv t y)ᵀ :=
  oinv_eq_of_omul_right_eq_one (near_transpose h) (by rw [← Gal.orderMul_transpose, oinv_omul_eq_one_of_near h, Matrix.transpose_one])

theorem oinv_mem_tri_of_near {up : Bool} (h : Near y) (ht : y ∈ tri n B up) : oinv t y ∈ tri n B up := by
  have hd : IsUnit y.det := by
    refine isUnit_of_map_unit (residue B) _ ?_
    rw [RingHom.map_det]
    show IsUnit (Matrix.det (y.map (residue B)))
    rw [near_iff.1 h, Matrix.det_one]; exact isUnit_one
  have : Invertible y := Matrix.invertibleOfIsUnitDet y hd
  have hi : y⁻¹ ∈ tri n B up := by
    cases up
    · have bt : Matrix.BlockTriangular y OrderDual.toDual := fun i k l => Gal.mem_tri.1 ht i k (by simpa [Gal.Out] using l)
      exact Gal.mem_tri.2 fun i k o => Matrix.blockTriangular_inv_of_blockTriangular bt (by simpa [Gal.Out] using o)
    · have bt : Matrix.BlockTriangular y id := fun i k l => Gal.mem_tri.1 ht i k (by simpa [Gal.Out] using l)
      exact Gal.mem_tri.2 fun i k o => Matrix.blockTriangular_inv_of_blockTriangular bt (by simpa [Gal.Out] using o)
  rw [oinv_eq_of_omul_right_eq_one (t := t) h (by rw [Gal.triangularAlgebraMul_eq_mul_of_triangular t ht hi, Matrix.mul_nonsing_inv _ hd])]
  exact hi

def twist (t : Fin n → B) (up : Bool) (y : Mat n B) : Mat n B := if up then y else (oinv t y)ᵀ

theorem near_twist (up : Bool) (h : Near y) : Near (twist t up y) := by
  cases up
  · exact near_transpose (near_oinv_of_near h)
  · exact h

theorem twist_omul_of_near (up : Bool) (hx : Near x) (hy : Near y) :
    twist t up (triangularAlgebraMul t x y) = triangularAlgebraMul t (twist t up x) (twist t up y) := by
  cases up
  · simp [twist, orderInv_orderMul hx hy, Gal.orderMul_transpose]
  · rfl

theorem map_twist (f : B →+* C) (up : Bool) (h : Near y) :
    (twist t up y).map f = if up then y.map f else (oinv (f ∘ t) (y.map f))ᵀ := by
  cases up
  · simp [twist, ← map_oinv_of_near f h, Matrix.transpose_map]
  · rfl

theorem tri_twist (up : Bool) (h : Near y) (ht : y ∈ tri n B true) : twist t up y ∈ tri n B up := by
  cases up
  · exact tri_transpose (oinv_mem_tri_of_near h ht)
  · exact ht

theorem conv_mono {e e' : ℕ} (h : e ≤ e') (c : Cong e' y z) : Cong e y z :=
  fun i k => Ideal.pow_le_pow_right h (c i k)

end loc

end ArtinAllFields.EF.MC.ParallelDensity.ApproximationAlgebra
