import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
import Gln.ArtinConjecture.AllFields.GaloisPoints.DualCocycles.AlgebraRepresentations
import Gln.ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.FirstOrderGroup
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SquareZeroCorrection
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinAllFields.Gal.Pres Polynomial

variable {n : ℕ} {C : Type} [CommRing C]

theorem pow_smul_eq {R₀ : Type} [CommRing R₀] (N : Ideal C) [Module R₀ N] (t : Fin n → C) (ht : ∀ j, ∀ z ∈ N, t j * z = 0)
    (a : MatrixVectorAlgebra n R₀) (Y : Mat n C) (h : ∀ (z : N) i k, ((a.y i k • z : N) : C) = Y i k * z) (m : ℕ) :
    ∀ (z : N) i k, (((a ^ m).y i k • z : N) : C) = opow t Y m i k * z := by
  induction m with
  | zero => intro z i k; by_cases e : i = k <;> simp [e]
  | succ m ih =>
    intro z i k
    have hc (i j k : Fin (n + 1)) (w : C) (hw : w ∈ N) : cst t i j k * w = cst (0 : Fin n → C) i j k * w := by
      let q := Ideal.Quotient.mk (Submodule.annihilator N)
      have e : q ∘ t = q ∘ (0 : Fin n → C) := funext fun l => Ideal.Quotient.eq.2
        (Submodule.mem_annihilator.2 fun z hz => by simpa [smul_eq_mul] using ht l z hz)
      have := map_cst t q i j k
      rw [e, ← map_cst, Ideal.Quotient.eq] at this
      have := Submodule.mem_annihilator.1 this w hw
      rw [smul_eq_mul, sub_mul] at this
      exact sub_eq_zero.1 this
    rw [pow_succ, MatrixVectorAlgebra.mul_y, orderMul_apply, opow_succ, orderMul_apply, Finset.sum_smul, AddSubmonoidClass.coe_finsetSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc (cst t i j k), mul_assoc (cst t i j k), hc i j k _ (N.mul_mem_left (opow t Y m i j * Y j k) z.2), mul_smul,
      mul_smul, cst_zero, cst_zero]
    split_ifs
    · rw [one_smul, ih, h, one_mul, mul_assoc]
    · simp

variable {t : Fin n → C}

theorem opow_reduce [Nontrivial C] (M : Mat n C) (a : ℕ) : ∃ δ : Fin (n + 1) → C, opow t M a = ∑ i, δ i • opow t M i := by
  set P := (toMat t M).charpoly
  have hP : P.Monic := Matrix.charpoly_monic _
  have hd : ((X : C[X]) ^ a %ₘ P).natDegree < n + 1 := by
    have h1 : P.natDegree = n + 1 := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    exact h1 ▸ natDegree_modByMonic_lt _ hP fun e => by simp [e] at h1
  refine ⟨fun i => ((X : C[X]) ^ a %ₘ P).coeff i, (Ot.of t).injective ?_⟩
  have h0 : aeval (Ot.of t M) P = 0 := Ot.aeval_charpoly t M
  simp only [map_sum, map_smul, Ot.of_opow]
  rw [Fin.sum_univ_eq_sum_range (fun i => ((X : C[X]) ^ a %ₘ P).coeff i • Ot.of t M ^ i), ← aeval_eq_sum_range' hd]
  conv_lhs => rw [← aeval_X (R := C) (Ot.of t M), ← map_pow, ← modByMonic_add_div ((X : C[X]) ^ a) P]
  simp [h0]

theorem orderPolyShift_of (η : Fin (n + 1) → C) (y : Mat n C) : Ot.of t (orderPolyShift t η y) = ∑ i, η i • (Ot.of t y - 1) ^ i.1 := by
  simp [orderPolyShift, map_sub]

theorem chart_conj (η : Fin (n + 1) → C) {a b g h : Mat n C} (hab : triangularAlgebraMul t a b = 1) (hba : triangularAlgebraMul t b a = 1)
    (hg : g = 1 + orderPolyShift t η h) : triangularAlgebraMul t (triangularAlgebraMul t a g) b = 1 + orderPolyShift t η (triangularAlgebraMul t (triangularAlgebraMul t a h) b) := by
  have ab : Ot.of t a * Ot.of t b = 1 := by rw [← Ot.of_algebraMul, hab, Ot.of_one]
  have ba : Ot.of t b * Ot.of t a = 1 := by rw [← Ot.of_algebraMul, hba, Ot.of_one]
  have key (x : Ot t) (m : ℕ) : (Ot.of t a * x * Ot.of t b) ^ m = Ot.of t a * x ^ m * Ot.of t b := by
    induction m with
    | zero => simp [ab]
    | succ m ih => rw [pow_succ, pow_succ, ih]; simp only [mul_assoc]; rw [← mul_assoc (Ot.of t b), ba, one_mul]
  apply (Ot.of t).injective
  have e : Ot.of t a * Ot.of t h * Ot.of t b - 1 = Ot.of t a * (Ot.of t h - 1) * Ot.of t b := by
    rw [mul_sub, sub_mul, mul_one, ab]
  rw [hg]
  simp only [Ot.of_algebraMul, map_add, Ot.of_one, orderPolyShift_of, e, key, mul_add, add_mul, mul_one, ab, Finset.mul_sum, Finset.sum_mul,
    mul_smul_comm, smul_mul_assoc]

theorem orderPolyShift_congr (η : Fin (n + 1) → C) (K : Ideal C) (hη : ∀ i, ∀ x ∈ K, η i * x = 0) {y y' : Mat n C}
    (h : ∀ i k, y i k - y' i k ∈ K) : orderPolyShift t η y = orderPolyShift t η y' := by
  ext i k
  simp only [orderPolyShift, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  have e : (y - 1).map (Ideal.Quotient.mk K) = (y' - 1).map (Ideal.Quotient.mk K) :=
    Matrix.ext fun a b => Ideal.Quotient.eq.2 (by simpa using h a b)
  have : (opow t (y - 1) l.1).map (Ideal.Quotient.mk K) = (opow t (y' - 1) l.1).map (Ideal.Quotient.mk K) := by
    rw [map_opow, map_opow, e]
  have := hη l _ (Ideal.Quotient.eq.1 (congrFun₂ this i k))
  rwa [mul_sub, sub_eq_zero] at this

theorem omul_orderPolyShift_eq_zero (η : Fin (n + 1) → C) (Z y : Mat n C) (h : ∀ l i k, η l * Z i k = 0) : triangularAlgebraMul t Z (orderPolyShift t η y) = 0 := by
  ext i k
  simp only [orderMul_apply, orderPolyShift, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Matrix.zero_apply]
  exact Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun l _ => by
    linear_combination cst t i m k * opow t (y - 1) l.1 m k * h l i m

end ArtinAllFieldsProofs.SquareZeroCorrection
