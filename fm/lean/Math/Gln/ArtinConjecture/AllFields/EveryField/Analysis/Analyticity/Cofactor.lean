import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.WeightRepresentationProperties
noncomputable section
open scoped Polynomial
namespace ArtinAllFields.EF.An.CofactorAnalyticity
open ArtinSoluble.L.Loc Matrix
abbrev SquareMatrix₁₂ (N : ℕ) (R : Type) : Type := Matrix (Fin N) (Fin N) R
variable {N : ℕ} [NeZero N] {R R' : Type} [CommRing R] [CommRing R'] (𝒱 : Weight N) (u : 𝒱.d) (m : Fin N → ℕ) (f : R →+* R')

def co (y : SquareMatrix₁₂ N R) : R := (𝒱.ρ y).mulVec (𝒱.vec ·) u * ∏ i, (y i 0 * Ring.inverse (y 0 0)) ^ m i
def tl : ℕ := ∑ i with i ≠ 0, 𝒱.hw i
def diagOneScalar (z : R) : SquareMatrix₁₂ N R := diagonal fun i => if i = 0 then 1 else z
def lv (z : R) (y : SquareMatrix₁₂ N R) : SquareMatrix₁₂ N R := of fun i j => if j = 0 then (if i = 0 then 1 else z) * y i 0 else y i j - y i 0 * Ring.inverse (y 0 0) * y 0 j
def cof (X : SquareMatrix₁₂ N R) : SquareMatrix₁₂ N R := adjugate Xᵀ
def lft (X : SquareMatrix₁₂ N R) : SquareMatrix₁₂ N R := Xᵀ.updateRow 0 (Pi.single 0 1)
def rgt (X : SquareMatrix₁₂ N R) : SquareMatrix₁₂ N R := updateRow 1 0 (cof X 0)
def bd (X y : SquareMatrix₁₂ N R) : SquareMatrix₁₂ N R := (lft X)⁻¹ * lv 0 (rgt X * y)
variable {X y : SquareMatrix₁₂ N R}

theorem det_leftFactor_eq_cofactor : (lft X).det = cof X 0 0 := (adjugate_apply _ _ _).symm
theorem rightFactor_mul_apply_zero_zero : (rgt X * y) 0 0 = (cof X * y) 0 0 := by simp [mul_apply, rgt]
theorem leftFactor_inv_mul_apply_zero_zero (h : IsUnit (cof X 0 0)) : ((lft X)⁻¹ * y) 0 0 = y 0 0 := by
  have (y : SquareMatrix₁₂ N R) : (lft X * y) 0 0 = y 0 0 := by simp [mul_apply, lft, Pi.single_apply]
  rw [← this (_ * y), mul_nonsing_inv_cancel_left _ _ (by rwa [det_leftFactor_eq_cofactor])]

theorem cof_eq (h : IsUnit (cof X 0 0)) : cof X = (lft X)⁻¹ * (diagOneScalar X.det * rgt X) := by
  suffices e : lft X * cof X = diagOneScalar X.det * rgt X by rw [← e, nonsing_inv_mul_cancel_left _ _ (by rwa [det_leftFactor_eq_cofactor])]
  ext i j
  rw [diagOneScalar, diagonal_mul]
  by_cases e : i = 0
  · simp [e, mul_apply, lft, rgt, Pi.single_apply]
  · simpa [e, mul_apply, lft, rgt, cof] using congr($(mul_adjugate Xᵀ) i j)

theorem map_inverse {a : R} (h : IsUnit a) : f (Ring.inverse a) = Ring.inverse (f a) :=
  (h.map f).mul_left_cancel (by rw [← f.map_mul, Ring.mul_inverse_cancel _ h, Ring.mul_inverse_cancel _ (h.map f), f.map_one])
theorem map_co (h : IsUnit (y 0 0)) : f (co 𝒱 u m y) = co 𝒱 u m (y.map f) := by
  simp [co, map_inverse f h, ← 𝒱.map_ρ, mulVec, dotProduct]
theorem map_diagonalScalingMatrix (z : R) : (diagOneScalar z : SquareMatrix₁₂ N R).map f = diagOneScalar (f z) := by simp [diagOneScalar, apply_ite f]
theorem map_leviMatrix₃ (h : IsUnit (y 0 0)) (z) : (lv z y).map f = lv (f z) (y.map f) := by
  ext i j; simp [lv, apply_ite f, map_inverse f h]
omit [NeZero N] in
theorem map_cof : (cof X).map f = cof (X.map f) := f.map_adjugate _
omit [NeZero N] in
theorem det_map : (X.map f).det = f X.det := (f.map_det X).symm
theorem map_lft_eq_lft_map : (lft X).map f = lft (X.map f) := by ext i j; simp [lft, updateRow_apply, Pi.single_apply, apply_ite f]
theorem map_rightFactor : (rgt X).map f = rgt (X.map f) := by ext i j; simp [rgt, updateRow_apply, ← map_cof, one_apply, apply_ite f]
omit [NeZero N] in
theorem map_matrix_inv_of_isUnit_det (h : IsUnit X.det) : X⁻¹.map f = (X.map f)⁻¹ :=
  (inv_eq_left_inv (by rw [← Matrix.map_mul, nonsing_inv_mul _ h]; simp)).symm
theorem map_bd (h : IsUnit (cof X 0 0)) (k : IsUnit ((cof X * y) 0 0)) : (bd X y).map f = bd (X.map f) (y.map f) := by
  rw [bd, Matrix.map_mul, map_matrix_inv_of_isUnit_det f (by rwa [det_leftFactor_eq_cofactor]), map_leviMatrix₃ f (by rwa [rightFactor_mul_apply_zero_zero]), Matrix.map_mul, map_lft_eq_lft_map, map_rightFactor, f.map_zero, bd]
theorem lv_apply_zero_zero (z) : lv z y 0 0 = y 0 0 := by simp [lv]
theorem bd_zero (h : IsUnit (cof X 0 0)) : bd X y 0 0 = (cof X * y) 0 0 := by rw [bd, leftFactor_inv_mul_apply_zero_zero h, lv_apply_zero_zero, rightFactor_mul_apply_zero_zero]

theorem rho_diagonal_mul_mulVec_vec (h : IsUnit (y 0 0)) (z : R) : 𝒱.ρ (diagOneScalar z * y : SquareMatrix₁₂ N R) *ᵥ (𝒱.vec ·) = z ^ tl 𝒱 • 𝒱.ρ (lv z y) *ᵥ (𝒱.vec ·) := by
  let b : SquareMatrix₁₂ N R := of fun i j => (if i = 0 then Ring.inverse (y 0 0) * y 0 j else 0) + if i = j then (if j = 0 then 0 else z) else 0
  have o := Ring.inverse_mul_cancel _ h
  have e : diagOneScalar z * y = lv z y * b := by
    ext i j
    rw [diagOneScalar, diagonal_mul]
    simp only [mul_apply, b, of_apply, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases hj : j = 0
    · simp [hj, lv, o]
    by_cases hi : i = 0
    · simp [hj, hi, lv, ← mul_assoc, Ring.mul_inverse_cancel _ h]
    · simp [hj, hi, lv]; ring
  rw [e, 𝒱.ρ.map_mul, ← mulVec_mulVec, show 𝒱.ρ b *ᵥ _ = _ from 𝒱.poly_vec R b fun i j (l : j < i) => by simp [b, l.ne', ((Fin.zero_le j).trans_lt l).ne'], mulVec_smul,
    tl, ← Finset.prod_pow_eq_pow_sum, Finset.prod_filter]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by by_cases hi : i = 0 <;> simp [b, hi, o]

theorem co_cof (h : IsUnit (cof X 0 0)) (k : IsUnit ((cof X * y) 0 0)) :
    co 𝒱 u m (cof X * y) = X.det ^ tl 𝒱 * co 𝒱 u m ((lft X)⁻¹ * lv X.det (rgt X * y)) := by
  rw [← rightFactor_mul_apply_zero_zero] at k
  rw [cof_eq h, mul_assoc, mul_assoc]
  generalize rgt X * y = y, (lft X)⁻¹ = M, X.det = z at k
  have e (i) : (M * (diagOneScalar z * y) : SquareMatrix₁₂ N R) i 0 = (M * lv z y) i 0 := by rw [mul_apply, mul_apply]; simp [diagOneScalar, lv]
  simp only [co, e, 𝒱.ρ.map_mul M, ← mulVec_mulVec, rho_diagonal_mul_mulVec_vec 𝒱 k, mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem dvd_co (h : IsUnit (cof X 0 0)) (k : IsUnit ((cof X * y) 0 0)) :
    X.det ^ (tl 𝒱 + 1) ∣ co 𝒱 u m (cof X * y) - X.det ^ tl 𝒱 * co 𝒱 u m (bd X y) := by
  rw [co_cof 𝒱 u m h k, ← mul_sub, pow_succ]
  refine mul_dvd_mul_left _ ?_
  rw [← rightFactor_mul_apply_zero_zero] at k
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, bd, map_co, map_co, Matrix.map_mul, Matrix.map_mul, map_leviMatrix₃ _ k, map_leviMatrix₃ _ k]
  · simp
  all_goals rwa [leftFactor_inv_mul_apply_zero_zero h, lv_apply_zero_zero]

variable (R) in
theorem exists_proj : ∃ A : 𝒱.d → ℤ, ∀ y : SquareMatrix₁₂ N R, IsUnit (y 0 0) → (𝒱.ρ (lv 0 y) *ᵥ (𝒱.vec ·)) u = (fun v => (A v : R)) ⬝ᵥ 𝒱.ρ y *ᵥ (𝒱.vec ·) := by
  refine ⟨fun v => (𝒱.ρ (diagOneScalar (.X : ℤ[X])) u v).coeff (tl 𝒱), fun y h => ?_⟩
  have M {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (y : SquareMatrix₁₂ N R) (u) : (𝒱.ρ (y.map f) *ᵥ (𝒱.vec ·)) u = f ((𝒱.ρ y *ᵥ (𝒱.vec ·)) u) := by
    simp [← 𝒱.map_ρ, mulVec, dotProduct]
  have k : IsUnit (y.map Polynomial.C 0 0) := h.map Polynomial.C
  have e := congr(($(rho_diagonal_mul_mulVec_vec 𝒱 k .X) u).coeff (0 + tl 𝒱))
  have c : (y.map Polynomial.C).map (Polynomial.evalRingHom 0) = y := by ext; simp
  have d : (diagOneScalar .X : SquareMatrix₁₂ N R[X]) = (diagOneScalar .X).map (Polynomial.mapRingHom (Int.castRingHom R)) := by rw [map_diagonalScalingMatrix]; simp
  rw [Pi.smul_apply, smul_eq_mul, Polynomial.coeff_X_pow_mul, Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coe_evalRingHom, ← M, map_leviMatrix₃ _ k, c,
    𝒱.ρ.map_mul, ← mulVec_mulVec, d, ← 𝒱.map_ρ, mulVec] at e
  simpa [dotProduct, M] using e.symm

end ArtinAllFields.EF.An.CofactorAnalyticity
