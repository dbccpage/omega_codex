import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Summands.Twist
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.DualNumberPoints.AlgebraPoints
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.BlockDiagonalization.Block
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.BlockDiagonalization.Diagonalization
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.SelmerToDerivation
open Gal Gal.Det Polynomial
open TrivSqZeroExt (inl inr)
variable {n c k : ℕ} {R K : Type} [CommRing R] [Field K]

def bl (h : c + k ≤ n) : MatrixVectorAlgebra n R →+* MatrixVectorAlgebra k R := .mk' ⟨⟨ArtinAllFieldsProofs.SelmerBlockMultiplicativity.blk c k, MatrixVectorAlgebra.ext (Summands₂.submatrix_block_one h) (Summands₂.blockParameter_eq h _)⟩, ArtinAllFieldsProofs.SelmerBlockMultiplicativity.blk_mul h⟩
  fun a b => MatrixVectorAlgebra.ext rfl fun j => by simp [ArtinAllFieldsProofs.SelmerBlockMultiplicativity.blk, Summands₂.blockParameter_eq h]

theorem block_y_eq_submatrix (h : c + k ≤ n) (a : MatrixVectorAlgebra n R) : (bl h a).y = Summands₂.sm c k a.y := rfl
theorem block_u_apply (h : c + k ≤ n) (a : MatrixVectorAlgebra n R) (j) : (bl h a).u j = a.u (Summands₂.ed h j) := Summands₂.blockParameter_eq h _ _
theorem block_du_comm (h : c + k ≤ n) (a b : MatrixVectorAlgebra n R) : bl h (a.du b) = (bl h a).du (bl h b) := MatrixVectorAlgebra.ext rfl fun j => by simp [block_u_apply]

theorem tail_eq (j) (y : Mat n R) : tail j y = Summands₂.mn 0 (j.1 + 1) y := by
  by_cases h : j.1 + 1 < n
  · have := Summands₂.minor_eq (t := 0) ⟨_, h⟩ y
    rwa [minor_zero] at this
  rw [Summands₂.orderMinor_eq_one_of_not_lt h, tail, Finset.filter_false_of_mem fun i _ => by omega, Finset.prod_empty]

theorem submatrixElement_toEl (h : c + k ≤ n) {a : MatrixVectorAlgebra n R} (u : ∀ j, IsUnit (tail j a.y)) : submatrixElement c k 0 (toEl a) = toEl (bl h a) := El.ext rfl <| funext fun j => by
  have lt := j.2
  have u := u ⟨c + k - 1, by omega⟩
  rw [tail_eq, Nat.sub_add_cancel (by omega)] at u
  rw [Summands₂.submatrixElement_e, Summands₂.blockParameter_eq h, toEl_e, toEl_e, toEl_y, block_u_apply, block_y_eq_submatrix, tail_eq, tail_eq, Summands₂.ed_val_eq_add, add_assoc, Summands₂.Ends.orderMinor_eq_block_mul (t := 0) (fun _ _ => rfl) h j.2,
    ← mul_assoc, Ring.mul_inverse_cancel_right _ _ u, show blockParameter₂ c k (0 : Fin n → R) = 0 from funext (Summands₂.blockParameter_eq h _)]

theorem toEl_map_eq_scalarTwistElement (δ : Summands₂.DerivationAlong R K) {a : MatrixVectorAlgebra n R} {w : K} (h : a.map δ.d = w • a.map δ.f) : (toEl a).map δ.d = scalarTwistElement w ((toEl a).map δ.f) := by
  refine El.ext (congrArg MatrixVectorAlgebra.y h) (funext fun j => (Summands₂.HasDerivationWeight.cast (w' := (n - j.1 : ℕ) * w) (r := a.u j * tail j a.y)
    (.mul (w := w) ⟨congrArg (·.u j) h⟩ (.prod (w := w) fun i => ⟨congrArg (·.y i i) h⟩)) ?_).1)
  rw [show Finset.univ.filter (fun i : Fin (n + 1) => j.1 + 1 < i.1) = Finset.Ioi j.succ by ext; simp [Fin.lt_def], Fin.card_Ioi,
    show n - j.1 = n + 1 - 1 - j.succ.1 + 1 by simp; omega, Nat.cast_succ]
  ring

theorem comm_iff {a b : MatrixVectorAlgebra n R} (h : a.y.IsDiag) : a * b = b * a ↔ ∀ i l, a.y i i * b.y i l = b.y i l * a.y l l := by
  obtain ⟨e, h⟩ : ∃ e, a.y = .diagonal e := ⟨_, h.diagonal_diag.symm⟩
  rw [MatrixVectorAlgebra.ext_iff, and_iff_left fun j => by simp [h, j.castSucc_lt_succ.ne, j.castSucc_lt_succ.ne']; ring]
  simp [← Matrix.ext_iff, h, orderMul_apply, Matrix.diagonal_apply]

theorem frame_iff {M : Type} [Ring M] {x J c : M} (u : IsUnit J) (h : x * J = J * c) (b β) :
    (x * b - b * x) * J + x * (J * β - b * J) = (J * β - b * J) * c ↔ c * β = β * c := by
  rw [show (x * b - b * x) * J + x * (J * β - b * J) = x * J * β - b * (x * J) by noncomm_ring, h]
  simp only [sub_mul, mul_assoc, sub_left_inj, u.mul_right_inj]

theorem orderPolyShift_diag (η) (y : Mat n R) (i) : orderPolyShift 0 η y i i = (poly η).eval (y i i - 1) := by
  rw [Summands₂.orderPolyShift_eq]
  refine Summands₂.ind (poly η) (by simp [Summands₂.orderEval_C]) (fun P Q a b => by simp [Summands₂.orderPolyEval_add, a, b]) fun P a => ?_
  rw [Summands₂.orderPolyEval_mul, triangularAlgebraMul_zero_apply_diag, a, Summands₂.orderEval_X]; simp

theorem poly_comm (η) (a : MatrixVectorAlgebra n R) : Commute (MatrixVectorAlgebra.poly η a) a :=
  .sum_left _ _ _ fun _ _ => (((Commute.refl a).sub_left (.one_left a)).pow_left _).smul_left _

theorem exists_of_comm {a b : MatrixVectorAlgebra n K} (s : Function.Injective fun i => a.y i i) (h : Commute b a) : ∃ η, b.y = (MatrixVectorAlgebra.poly η a).y := by
  obtain ⟨η, e⟩ : ∃ η : Fin (n + 1) → K, (Matrix.vandermonde fun i => a.y i i - 1).mulVec η = fun i => b.y i i := Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2
    (Matrix.det_vandermonde_ne_zero_iff.2 ((sub_left_injective (b := 1)).comp s)).isUnit) fun i => b.y i i
  have z (i) : (b - MatrixVectorAlgebra.poly η a).y i i = 0 := by
    rw [MatrixVectorAlgebra.sub_y, Matrix.sub_apply, sub_eq_zero, MatrixVectorAlgebra.poly_y, orderPolyShift_diag, ← congrFun e i, poly, eval_finset_sum, Matrix.mulVec, dotProduct_comm]
    simp only [dotProduct, eval_C_mul, eval_pow, eval_X, Matrix.vandermonde_apply]
  replace h := h.sub_left (poly_comm η a)
  refine ⟨η, sub_eq_zero.1 ?_⟩
  rw [← MatrixVectorAlgebra.sub_y]
  generalize b - MatrixVectorAlgebra.poly η a = x at h z
  ext i l
  induction d : i.1 - l.1 + (l.1 - i.1) using Nat.strong_induction_on generalizing i l with | _ r ih =>
  rcases eq_or_ne i l with rfl | ne
  · exact z i
  have : triangularAlgebraMul 0 x.y a.y i l = triangularAlgebraMul 0 a.y x.y i l := congrArg (·.y i l) h.eq
  rw [orderMul_apply, orderMul_apply, Fintype.sum_eq_single l, Fintype.sum_eq_single i] at this
  · exact by_contra fun o => ne (s (mul_left_cancel₀ (a := x.y i l) o (by simpa [mul_comm] using this.symm)))
  all_goals intro m _; rw [cst_zero]; split_ifs; swap; simp
  · simp [ih _ (by omega) m l rfl]
  · simp [ih _ (by omega) i m rfl]

theorem exists_chart {a a' b b' : MatrixVectorAlgebra n K} {η} (s : Function.Injective fun i => a.y i i) (h : Commute (b.du b') (a.du a')) (e : b.y = 1 + orderPolyShift 0 η a.y) :
    ∃ η' : _ → K, (b.du b').y = 1 + orderPolyShift 0 (fun i => inl (η i) + inr (η' i)) (a.du a').y := by
  obtain ⟨x, x', m⟩ : ∃ x x', b.du b' - (1 + MatrixVectorAlgebra.poly (fun i => inl (η i)) (a.du a')) = MatrixVectorAlgebra.du x x' := ⟨_, _, MatrixVectorAlgebra.eq_dualElement _⟩
  have z : x.y = 0 := by
    let f : DualNumber K →+* K := (TrivSqZeroExt.fstHom K K K).toRingHom
    have d (a b : MatrixVectorAlgebra n K) : (a.du b).y.map f = a.y := congrArg MatrixVectorAlgebra.y (a.du_map_fst b)
    rw [← d x x', ← m, MatrixVectorAlgebra.sub_y, MatrixVectorAlgebra.add_y, Matrix.map_sub _ (map_sub f), Matrix.map_add _ (map_add f), MatrixVectorAlgebra.poly_y, map_orderPolyShift, d, d, e, MatrixVectorAlgebra.one_y,
      Matrix.map_one _ f.map_zero f.map_one]
    exact sub_self _
  have := (h.sub_left ((Commute.one_left _).add_left (poly_comm (fun i => inl (η i)) _))).eq
  rw [m, MatrixVectorAlgebra.dualElement_mul, MatrixVectorAlgebra.dualElement_mul, MatrixVectorAlgebra.central z a', add_comm] at this
  obtain ⟨η', k⟩ := exists_of_comm s (add_left_cancel (ArtinAllFieldsProofs.PointsAsAlgebraElements.dualElement_inj this).2)
  have : (x.du x').y = (MatrixVectorAlgebra.poly (fun i => inr (η' i)) (a.du a')).y := by rw [MatrixVectorAlgebra.poly_inr]; ext1 i l; simp [z, k]
  refine ⟨η', ?_⟩
  rw [sub_eq_iff_eq_add'.1 m, MatrixVectorAlgebra.add_y, this]
  simp only [MatrixVectorAlgebra.add_y, MatrixVectorAlgebra.one_y, MatrixVectorAlgebra.poly_y, orderPolyShift, add_smul, Finset.sum_add_distrib, add_assoc]

theorem chart_eq (δ : Summands₂.DerivationAlong R K) {y η : Fin (n + 1) → R} {a w : K} (s : Function.Injective fun i => δ.f (y i)) (hy : ∀ i, Summands₂.HasDerivationWeight δ a (y i))
    (h : ∀ i, Summands₂.HasDerivationWeight δ w (1 + (poly η).eval (y i - 1))) (i) :
    δ.d (η i) = (w • (1 + poly (δ.f ∘ η)) - a • ((1 + X) * derivative (poly (δ.f ∘ η)))).coeff i := by
  have f (i) (P : R[X]) : (P.map δ.f).eval (δ.f (y i) - 1) = δ.f (P.eval (y i - 1)) := by rw [← eval_map_apply]; simp
  have d (i) (P : R[X]) : ((δ.pol a).d P).eval (δ.f (y i) - 1) = δ.d (P.eval (y i - 1)) := by
    refine Summands₂.ind P (by simp [δ.pol_C]) (fun P Q a b => by simp [a, b]) fun P e => ?_
    simp [Summands₂.DerivationAlong.mul, δ.pol_X, e, f, δ.one, (hy i).1]
  have z : (δ.pol a).d (poly η) - w • (1 + (poly η).map δ.f) = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ ((sub_left_injective (b := 1)).comp s) (fun i => ?_) ?_
    · rw [Function.comp, eval_sub, d, eval_smul, eval_add, f, sub_eq_zero]; simpa [δ.one] using (h i).1
    rw [Fintype.card_fin, Nat.lt_succ_iff, natDegree_le_iff_coeff_eq_zero]
    intro m lt
    simp [δ.coeff_pol, Summands₂.coeff_poly_of_lt _ lt, Summands₂.coeff_poly_of_lt _ (Nat.lt_succ_of_lt lt), coeff_one, show m ≠ 0 by omega]
  rw [← Summands₂.map_poly, ← sub_eq_zero.1 z, δ.pol_d, smul_eq_C_mul, add_sub_cancel_right, δ.coeff_coeffwiseDerivation, Summands₂.coeff_poly]

end ArtinAllFields.EF.RankInduction₂.SelmerToDerivation
