import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.FormalSecant.Sections
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Summands.DiagonalBlocks
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.RealPair
open Gal RankInduction₂ Form Polynomial
variable {n k : ℕ} {κ B B' : Type} [Field κ] [CommRing B] [CommRing B'] {R R' : ArtinLocalAlgebra κ}

theorem toMat_toMat (s t : Fin n → B) (y) : toMat s (toMat t y) = toMat (s * t) y := by
  ext; simp only [toMat_apply, wt, ← mul_assoc, ← Finset.prod_mul_distrib, Pi.mul_apply, ite_mul_ite, mul_one]
@[simp] theorem toMat_id (y : Mat n B) : toMat 1 y = y := by ext; simp [toMat_apply, wt]
theorem omul_one_eq_mul (x y : Mat n B) : triangularAlgebraMul 1 x y = x * y := by simpa using toMat_orderMul 1 x y
theorem toMat_mul (s t : Fin n → B) (x y) : toMat s (triangularAlgebraMul (s * t) x y) = triangularAlgebraMul t (toMat s x) (toMat s y) := by
  ext i k; simp only [toMat_apply, orderMul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [show cst (s * t) i m k = cst s i m k * cst t i m k by simp only [cst, ← Finset.prod_mul_distrib, Pi.mul_apply, ite_mul_ite, mul_one]]
  linear_combination -(cst t i m k * x i m * y m k) * wt_mul s i m k
theorem toMat_upper (t : Fin n → B) {y} (h : y ∈ tri n B true) : toMat t y = y := by
  ext i k; obtain l | l := le_or_gt i k
  · rw [toMat_apply, wt_of_le t l, one_mul]
  · rw [toMat_apply, h i k l, mul_zero]

def ix (i : Fin 2) (a : Fin (n + 1)) : Fin (n + n + 1 + 1) := sh (i * (n + 1)) a
theorem halfIndex_val (i) (a : Fin (n + 1)) : (ix i a).1 = i * (n + 1) + a := Summands₂.sh_val (by fin_cases i <;> simp <;> omega) a
theorem halfIndex_cases (i) (a : Fin (n + 1)) : i.1 = 0 ∧ (ix i a).1 = a ∨ i.1 = 1 ∧ (ix i a).1 = n + 1 + a := by fin_cases i <;> simp [halfIndex_val]
theorem halfIndex_inj {i j} {a b : Fin (n + 1)} : ix i a = ix j b ↔ i = j ∧ a = b := by have := halfIndex_cases i a; have := halfIndex_cases j b; omega
def ixE : Fin 2 × Fin (n + 1) ≃ Fin (n + n + 1 + 1) := .ofBijective (fun a => ix a.1 a.2)
  ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun _ _ e => Prod.ext_iff.2 (halfIndex_inj.1 e), by simp; omega⟩)
theorem exists_ix_eq (x : Fin (n + n + 1 + 1)) : ∃ i a, ix i a = x := ⟨_, _, ixE.apply_symm_apply x⟩
theorem matrix_ext_ix {α : Type} {x y : Mat (n + n + 1) α} (h : ∀ i a j b, x (ix i a) (ix j b) = y (ix i a) (ix j b)) : x = y := by
  ext u v; obtain ⟨i, a, rfl⟩ := exists_ix_eq u; obtain ⟨j, b, rfl⟩ := exists_ix_eq v; apply h

def kron {α : Type} (M : Fin (n + 1) → Fin (n + 1) → Mat 1 α) : Mat (n + n + 1) α :=
  .of fun x y => M (ixE.symm x).2 (ixE.symm y).2 (ixE.symm x).1 (ixE.symm y).1
@[simp] theorem kronecker_halfIndex {α : Type} (M : Fin (n + 1) → _ → Mat 1 α) (i a j b) : kron M (ix i a) (ix j b) = M a b i j := by
  have (i) (a : Fin (n + 1)) : ixE.symm (ix i a) = (i, a) := ixE.symm_apply_apply (i, a)
  simp [kron, this]

variable (n) in
def mid (t : B) : Fin (n + n + 1) → B := fun j => if j.1 = n then t else 1

theorem cst_mid (t : B) (i m j) (a b c : Fin (n + 1)) : cst (mid n t) (ix i a) (ix m b) (ix j c) = cst (n := 1) (fun _ => t) i m j := by
  rw [cst, cst, Fin.prod_univ_one, Fintype.prod_eq_single ⟨n, by omega⟩ fun e h => by simp [mid, Fin.val_ne_of_ne h]]
  have := halfIndex_cases i a; have := halfIndex_cases m b; have := halfIndex_cases j c
  exact if_congr (by simp only [Fin.val_zero]; omega) (if_pos rfl) rfl

theorem kron_mul (t : B) (M N) : triangularAlgebraMul (mid n t) (kron M) (kron N) = kron fun a b => ∑ c, triangularAlgebraMul (fun _ => t) (M a c) (N c b) := matrix_ext_ix fun i a j b => by
  rw [orderMul_apply, ← ixE.sum_comp, Fintype.sum_prod_type_right]
  simp only [ixE, Equiv.ofBijective_apply, kronecker_halfIndex, cst_mid, Matrix.sum_apply, orderMul_apply]

variable (n) in
def scal (N : Mat 1 B) : Mat (n + n + 1) B := kron fun a b => if a = b then N else 0
theorem scal_one : scal n (1 : Mat 1 B) = 1 := matrix_ext_ix fun i a j b => by by_cases h : a = b <;> simp [scal, Matrix.one_apply, halfIndex_inj, h]
theorem scal_mul (t : B) (N M) : triangularAlgebraMul (mid n t) (scal n N) (kron M) = kron fun a b => triangularAlgebraMul (fun _ => t) N (M a b) := by
  rw [scal, kron_mul]; congr! 3 with a b; rw [Fintype.sum_eq_single a fun c h => by simp [h.symm], if_pos rfl]
theorem mul_scal (t : B) (N M) : triangularAlgebraMul (mid n t) (kron M) (scal n N) = kron fun a b => triangularAlgebraMul (fun _ => t) (M a b) N := by
  rw [scal, kron_mul]; congr! 3 with a b; rw [Fintype.sum_eq_single b fun c h => by simp [h], if_pos rfl]

theorem omul_fin_two (t : B) (x y : Mat 1 B) : triangularAlgebraMul (fun _ => t) x y =
    !![x 0 0 * y 0 0 + t * x 0 1 * y 1 0, x 0 0 * y 0 1 + x 0 1 * y 1 1; x 1 0 * y 0 0 + x 1 1 * y 1 0, t * x 1 0 * y 0 1 + x 1 1 * y 1 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [orderMul_apply, cst]

section
variable (c : TwoLegCoordinates R) (P Q : κ[X])
def evaluationAux : κ[X] →ₗ[κ] Mat 1 R :=
  ((Ot.of fun _ => c.t).symm.toLinearMap ∘ₗ (aeval (R := R) (Ot.of (fun _ => c.t) c.T)).toLinearMap).restrictScalars κ ∘ₗ (mapAlgHom (Algebra.ofId κ R)).toLinearMap
theorem polyEval_one : evaluationAux c 1 = 1 := by simp [evaluationAux]
theorem polyEval_X : evaluationAux c X = c.T := by simp [evaluationAux]
theorem polyEval_mul : evaluationAux c (P * Q) = triangularAlgebraMul (fun _ => c.t) (evaluationAux c P) (evaluationAux c Q) := by simp [evaluationAux, Ot.symm_mul]

@[elab_as_elim] theorem poly_ind {Φ : κ[X] → Prop} (one : Φ 1) (lin : ∀ (a : κ) P Q, Φ P → Φ Q → Φ (a • P + Q)) (mul : ∀ P, Φ P → Φ (P * X)) (P) : Φ P :=
  have z : Φ 0 := by simpa using lin (-1) _ _ one one
  P.induction_on (fun a => by simpa [smul_eq_C_mul] using lin a _ _ one z) (by simpa using lin 1) fun _ _ h => by rw [pow_succ, ← mul_assoc]; exact mul _ h

theorem omul_smul_right (t) (a : κ) (x y : Mat n R) : triangularAlgebraMul t x (a • y) = a • triangularAlgebraMul t x y := by rw [← algebraMap_smul R, orderMul_smul, algebraMap_smul]
theorem omul_smul_left (t) (a : κ) (x y : Mat n R) : triangularAlgebraMul t (a • x) y = a • triangularAlgebraMul t x y := by rw [← algebraMap_smul R, smul_orderMul, algebraMap_smul]
theorem turn_lin (t ζ : R) (a : κ) (x y) : TwoLegCoordinates.turn t ζ (a • x + y) = a • TwoLegCoordinates.turn t ζ x + TwoLegCoordinates.turn t ζ y := by
  simp only [TwoLegCoordinates.turn, add_orderMul, orderMul_add, omul_smul_right, omul_smul_left]

theorem polyEval_map (f : R →ₐ[κ] R') : evaluationAux (c.map f) P = (evaluationAux c P).map f := by
  induction P using poly_ind with
  | one => simp [polyEval_one]
  | lin a P Q p q => ext; simp [p, q]
  | mul P p => simp only [polyEval_mul, p, polyEval_X]; exact (map_orderMul _ f.toRingHom _ _).symm

theorem polyEval_act (ζ) : evaluationAux (c.act ζ) P = TwoLegCoordinates.turn c.t ζ (evaluationAux c P) := by
  induction P using poly_ind with
  | one => simp [polyEval_one, turn_eq]; exact Matrix.one_fin_two
  | lin a P Q p q => simp [p, q, turn_lin]
  | mul P p =>
    have : triangularAlgebraMul (n := 1) (fun _ => c.t) !![1, 0; -ζ, 1] !![1, 0; ζ, 1] = 1 := by simp [omul_fin_two]; exact Matrix.one_fin_two.symm
    simp only [polyEval_mul, p, polyEval_X, TwoLegCoordinates.act_t, TwoLegCoordinates.act_T, TwoLegCoordinates.turn, orderMul_assoc]
    rw [← orderMul_assoc _ !![1, 0; -ζ, 1], this, one_orderMul]

variable {c}
theorem polyEval_upper (h : c.T 1 0 = 0) : evaluationAux c P 1 0 = 0 ∧ ∀ i, evaluationAux c P i i = aeval (c.T i i) P := by
  induction P using poly_ind with
  | one => simp [polyEval_one]
  | lin a P Q p q => simp [p, q]
  | mul P p => simp [polyEval_mul, polyEval_X, omul_fin_two, h, p]

theorem polyEval_zero (h : c.T = 0) : evaluationAux c P = P.coeff 0 • 1 := by
  induction P using poly_ind with
  | one => simp [polyEval_one]
  | lin a P Q p q => simp [p, q, add_smul, mul_smul]
  | mul P p => simp [polyEval_mul, polyEval_X, h]

theorem ent_omul_le_mul (t) (x y : Mat n B) : TwoLegCoordinates.ent (triangularAlgebraMul t x y) ≤ TwoLegCoordinates.ent x * TwoLegCoordinates.ent y :=
  ent_le.2 fun i k => by rw [orderMul_apply]; exact Ideal.sum_mem _ fun m _ => Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ (mem_ent x i m)) (mem_ent y m k)
theorem of_ent {x : Mat n B} (h : TwoLegCoordinates.ent x ≤ ⊥) : x = 0 := Matrix.ext (ent_le.1 h)

variable (ok : c.Ok k)
include ok
theorem pev_X_pow_succ : evaluationAux c (X ^ (k + 1)) = 0 := by
  refine of_ent (le_of_le_of_eq ?_ ok.T)
  induction k + 1 with
  | zero => simp
  | succ j h => rw [pow_succ, pow_succ, polyEval_mul, polyEval_X]; exact (ent_omul_le_mul ..).trans (Ideal.mul_mono_left h)

theorem mul_m {x} (h : TwoLegCoordinates.ent x ≤ TwoLegCoordinates.ent c.T ⊔ TwoLegCoordinates.ent c.m) : triangularAlgebraMul (fun _ => c.t) x c.m = 0 ∧ triangularAlgebraMul (fun _ => c.t) c.m x = 0 :=
  have := (Ideal.mul_mono_left h).trans ok.m.le
  ⟨of_ent ((ent_omul_le_mul ..).trans this), of_ent ((ent_omul_le_mul ..).trans (by rwa [mul_comm]))⟩

theorem polyEval_omul_m_eq_coeff_zero_smul : triangularAlgebraMul (fun _ => c.t) (evaluationAux c P) c.m = P.coeff 0 • c.m ∧ triangularAlgebraMul (fun _ => c.t) c.m (evaluationAux c P) = P.coeff 0 • c.m := by
  induction P using poly_ind with
  | one => simp [polyEval_one]
  | lin a P Q p q => simp [p, q, add_smul, mul_smul, add_orderMul, orderMul_add, omul_smul_right, omul_smul_left]
  | mul P p => rw [polyEval_mul, ← orderMul_assoc, orderMul_assoc]; simp [polyEval_X, p, omul_smul_left, mul_m ok le_sup_left]
end

structure IsJetRing (k : ℕ) {U : ArtinLocalAlgebra κ} (w : U) : Prop where
  gen : Algebra.adjoin κ {w} = ⊤
  len : ∀ j, w ^ j = 0 ↔ k + 1 ≤ j

namespace IsJetRing
variable {U : ArtinLocalAlgebra κ} {w : U} (J : IsJetRing k w) {c : TwoLegCoordinates R}
include J

theorem pow : w ^ (k + 1) = 0 := (J.len _).2 le_rfl
theorem onto : Function.Surjective (aeval (R := κ) w) := by rw [← AlgHom.range_eq_top, ← Algebra.adjoin_singleton_eq_range_aeval, J.gen]
theorem r_w : U.r w = 0 := (IsNilpotent.map ⟨_, J.pow⟩ U.r).eq_zero
theorem r_aeval (P : κ[X]) : U.r (aeval w P) = P.coeff 0 := by rw [← aeval_algHom_apply, J.r_w, coeff_zero_eq_aeval_zero]
theorem ext {f g : U →ₐ[κ] R} (h : f w = g w) : f = g := AlgHom.ext_of_adjoin_eq_top J.gen (by simpa)
theorem dvd {P : κ[X]} (h : aeval w P = 0) : X ^ (k + 1) ∣ P := by
  obtain ⟨j, -, a⟩ := (dvd_prime_pow prime_X (k + 1)).1 (minpoly.dvd κ w (by simpa using J.pow))
  exact (pow_dvd_pow _ ((J.len j).1 (by simpa using minpoly.dvd_iff.1 a.dvd))).trans (a.symm.dvd.trans (minpoly.dvd κ w h))
theorem dvd_of_mul {i j} (e : i + j = k + 1) {a} (h : w ^ i * a = 0) : w ^ j ∣ a := by
  obtain ⟨P, rfl⟩ := J.onto a
  have := J.dvd (P := X ^ i * P) (by simpa)
  rw [← e, pow_add, mul_dvd_mul_iff_left (by simp)] at this
  simpa using map_dvd (aeval w) this
theorem top_mul (a) : w ^ k * a = U.r a • w ^ k := by
  obtain ⟨P, rfl⟩ := J.onto a
  rw [J.r_aeval, Algebra.smul_def]; nth_rw 1 [← X_mul_divX_add P]
  simp only [map_add, map_mul, aeval_X, aeval_C]; linear_combination aeval w P.divX * J.pow

theorem exists_sec : ∃ σ : U →ₗ[κ] κ[X], ∀ a, aeval w (σ a) = a :=
  ((aeval w).toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 J.onto)).imp fun _ => LinearMap.congr_fun
def sec : U →ₗ[κ] κ[X] := J.exists_sec.choose
@[simp] theorem aeval_sec (a) : aeval w (J.sec a) = a := J.exists_sec.choose_spec a

theorem exists_hom {a : R} (h : a ^ (k + 1) = 0) : ∃ f : U →ₐ[κ] R, f w = a := by
  have l : RingHom.ker (aeval (R := κ) w).toRingHom ≤ RingHom.ker (aeval (R := κ) a).toRingHom := fun P z => by obtain ⟨Q, rfl⟩ := J.dvd z; simp [h]
  exact ⟨AlgHom.liftOfSurjective _ J.onto _ l, by simpa only [aeval_X] using AlgHom.liftOfSurjective_apply _ J.onto _ l X⟩

variable (c) in
def el : U × κ →ₗ[κ] Mat 1 R := (evaluationAux c ∘ₗ J.sec).coprod (.toSpanSingleton κ _ c.m)
theorem pairElement_eq (a) : J.el c a = a.2 • c.m + evaluationAux c (J.sec a.1) := add_comm _ _
theorem pairElement_map (f : R →ₐ[κ] R') (a) : J.el (c.map f) a = (J.el c a).map f := by ext; simp [pairElement_eq, polyEval_map]
theorem el_act_eq_turn (ζ a) : J.el (c.act ζ) a = TwoLegCoordinates.turn c.t ζ (J.el c a) := by simp [pairElement_eq, polyEval_act, turn_lin]
theorem pairElement_of_matrix_eq_zero (h : c.T = 0) (a) : J.el c a = a.2 • c.m + U.r a.1 • 1 := by rw [pairElement_eq, polyEval_zero _ h, ← J.r_aeval, aeval_sec]
theorem el_lower_entry_eq_zero (h : c.T 1 0 = 0 ∧ c.m 1 0 = 0) (a) : J.el c a 1 0 = 0 := by simp [pairElement_eq, h, polyEval_upper _ h.1]
theorem el_diag_entry_eq (h : c.T 1 0 = 0) {f : U →ₐ[κ] R} {i} (e : f w = c.T i i) (a) : J.el c a i i = a.2 • c.m i i + f a.1 := by
  simp [pairElement_eq, polyEval_upper _ h, ← e, aeval_algHom_apply]

variable (ok : c.Ok k)
include ok
theorem el_aeval_eq_smul_add_pev (P : κ[X]) (b) : J.el c (aeval w P, b) = b • c.m + evaluationAux c P := by
  obtain ⟨Q, h⟩ := J.dvd (P := J.sec (aeval w P) - P) (by simp)
  simp [pairElement_eq, eq_add_of_sub_eq h, polyEval_mul, pev_X_pow_succ ok]
theorem pairElement_one : J.el c (1, 0) = 1 := by simpa [polyEval_one] using J.el_aeval_eq_smul_add_pev ok 1 0
theorem pairElement_mul (a a' b b') : triangularAlgebraMul (fun _ => c.t) (J.el c (a, b)) (J.el c (a', b')) = J.el c (a * a', U.r a * b' + b * U.r a') := by
  obtain ⟨P, rfl⟩ := J.onto a; obtain ⟨Q, rfl⟩ := J.onto a'
  simp only [← map_mul, J.el_aeval_eq_smul_add_pev ok, J.r_aeval, polyEval_mul, add_orderMul, orderMul_add, omul_smul_right, omul_smul_left, polyEval_omul_m_eq_coeff_zero_smul _ ok, mul_m ok le_sup_right]
  module
end IsJetRing

theorem exists_trunc (R : ArtinLocalAlgebra κ) (k : ℕ) : ∃ (U : ArtinLocalAlgebra κ) (j : R →ₐ[κ] U) (π : U →ₐ[κ] R) (y : U), (∀ a, π (j a) = a) ∧ π y = 0 ∧ ∀ a, y ^ k * a = 0 → π a = 0 := by
  let U := AdjoinRoot (X ^ (k + 1) : R[X])
  have := (monic_X_pow (R := R) (k + 1)).finite_adjoinRoot
  have := Module.Finite.trans (R := κ) R U
  let π : U →ₐ[κ] R := AdjoinRoot.liftAlgHom _ (.id κ R) 0 (by simp)
  have e (P) : π (AdjoinRoot.mk _ P) = P.coeff 0 := eval₂_at_zero _
  refine ⟨artinianLocalOf U (R.r.comp π) fun a => ?_, IsScalarTower.toAlgHom κ R U, π, AdjoinRoot.mk _ X, fun a => (e (C a)).trans coeff_C_zero, (e X).trans coeff_X_zero,
    fun a h => ?_⟩ <;> obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective a
  · have n : IsNilpotent (AdjoinRoot.mk _ (P - C (P.coeff 0)) : U) := ⟨k + 1, by rw [← map_pow, AdjoinRoot.mk_eq_zero]; exact pow_dvd_pow_of_dvd X_dvd_sub_C _⟩
    convert (Commute.all _ _).isNilpotent_add n ((nil_of_r (a := P.coeff 0 - algebraMap κ R (R.r (P.coeff 0))) (by simp)).map (algebraMap R U)) using 1
    rw [AlgHom.comp_apply, e, map_sub, map_sub]; exact (sub_add_sub_cancel _ _ _).symm
  · obtain ⟨Q, h⟩ := AdjoinRoot.mk_eq_zero.1 (show (AdjoinRoot.mk _ (X ^ k * P) : U) = 0 from h)
    exact (e P).trans (by simpa [coeff_X_pow_mul'] using congrArg (coeff · k) h)

end ArtinAllFields.EF.LocalAtP.RealPair
