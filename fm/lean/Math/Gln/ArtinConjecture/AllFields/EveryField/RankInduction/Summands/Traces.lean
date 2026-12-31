import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Summands.DiagonalBlocks
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Summands₂
open Gal Polynomial
variable {n k k' : ℕ} {R B : Type} [CommRing R] [CommRing B] {P Q Q' : R[X]}

theorem Mon.trace (m : Mon n Q) (P : R[X]) : ∑ i : Fin (n + 1), ((X ^ i.1 * P) %ₘ Q).coeff i = ((derivative Q * P) %ₘ Q).coeff n := by
  have step (h : R[X]) : (X * h) %ₘ Q = X * (h %ₘ Q) - C ((h %ₘ Q).coeff n) * Q := by
    refine m.mod_eq (X * (h /ₘ Q) + C ((h %ₘ Q).coeff n)) ?_ (by linear_combination X * modByMonic_add_div h Q)
    rintro (_ | i) a
    · omega
    by_cases e : i = n
    · simp [e, m.top]
    · simp [m.coeff a, e, m.coeff_mod h i (by omega)]
  have abel (l : ℕ) : ∑ i ∈ .range l, ((X ^ i * P) %ₘ Q).coeff i =
      l * ((X ^ l * P) %ₘ Q).coeff l + (((∑ i ∈ .range l, C ((derivative Q).coeff i) * X ^ i) * P) %ₘ Q).coeff n := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, pow_succ', mul_assoc, step, add_mul, add_modByMonic, mul_assoc,
        C_mul' _ (X ^ l * P), smul_modByMonic]
      simp only [coeff_add, coeff_sub, coeff_X_mul, coeff_C_mul, coeff_smul, smul_eq_mul, coeff_derivative Q l, Nat.cast_succ]; ring
  have e : poly (fun i : Fin (n + 1) => (derivative Q).coeff i) = derivative Q :=
    poly_coeff fun i a => by simp [coeff_derivative, m.coeff (Nat.lt_succ_of_lt a), a.ne']
  have := abel (n + 1)
  rwa [m.coeff_mod _ _ n.lt_add_one, mul_zero, zero_add, Finset.sum_range, Finset.sum_range, ← poly, e] at this

theorem Mon.res_mul (m : Mon k Q) (m' : Mon k' Q') (M : Mon n (Q * Q')) (e : k + k' + 1 = n) (P : R[X]) :
    ((P * Q') %ₘ (Q * Q')).coeff n = (P %ₘ Q).coeff k := by
  subst e
  have l := natDegree_le_iff_coeff_eq_zero.2 (m.coeff_mod P)
  rw [M.mod_eq (P := P * Q') (r := P %ₘ Q * Q') (P /ₘ Q) (natDegree_le_iff_coeff_eq_zero.1 (natDegree_mul_le_of_le l m'.le :))
    (by linear_combination Q' * modByMonic_add_div P Q), add_assoc, coeff_mul_add_eq_of_natDegree_le l m'.le, m'.top, mul_one]
theorem Mon.trace_mul (m : Mon k Q) (m' : Mon k' Q') (M : Mon n (Q * Q')) (e : k + k' + 1 = n) (P : R[X]) :
    ((derivative (Q * Q') * P) %ₘ (Q * Q')).coeff n = ((derivative Q * P) %ₘ Q).coeff k + ((derivative Q' * P) %ₘ Q').coeff k' := by
  rw [← m.res_mul m' M e, ← m'.res_mul (n := n) m (by rwa [mul_comm]) (by omega), mul_comm Q' Q, ← coeff_add, ← add_modByMonic, derivative_mul]
  congr 2; ring

variable (R B) in
structure DerivationAlong where
  f : R →+* B
  d : R →+ B
  mul : ∀ a b, d (a * b) = f a * d b + f b * d a

variable (δ : DerivationAlong R B) {a w w' : B} {r s : R}
structure HasDerivationWeight (w : B) (r : R) : Prop where eq : δ.d r = w * δ.f r
theorem DerivationAlong.one : δ.d 1 = 0 := by simpa using δ.mul 1 1

def DerivationAlong.cw (P : R[X]) : B[X] := ∑ i ∈ P.support, monomial i (δ.d (P.coeff i))
@[simp] theorem DerivationAlong.coeff_coeffwiseDerivation (P : R[X]) (i) : (δ.cw P).coeff i = δ.d (P.coeff i) := by simp +contextual [cw, coeff_monomial]
def DerivationAlong.pol (a : B) : DerivationAlong R[X] B[X] where
  f := mapRingHom δ.f
  d := .mk' (fun P => δ.cw P + C a * ((1 + X) * derivative (P.map δ.f))) fun P Q => by
    have : δ.cw (P + Q) = δ.cw P + δ.cw Q := by ext; simp
    simp only [this, Polynomial.map_add, derivative_add]; ring
  mul P Q := by
    have : δ.cw (P * Q) = P.map δ.f * δ.cw Q + δ.cw P * Q.map δ.f := by
      ext; simp [coeff_mul, δ.mul, Finset.sum_add_distrib, mul_comm (δ.d _)]
    simp only [AddMonoidHom.mk'_apply, this, Polynomial.map_mul, derivative_mul, coe_mapRingHom]; ring
theorem DerivationAlong.pol_d (P) : (δ.pol a).d P = δ.cw P + C a * ((1 + X) * derivative (P.map δ.f)) := rfl
@[simp] theorem DerivationAlong.pol_f (P) : (δ.pol a).f P = P.map δ.f := rfl
theorem DerivationAlong.coeff_pol (P i) : ((δ.pol a).d P).coeff i = δ.d (P.coeff i) + a * (δ.f (P.coeff (i + 1)) * (i + 1) + δ.f (P.coeff i) * i) := by
  cases i <;> simp [pol_d, add_mul, coeff_derivative]
theorem DerivationAlong.pol_C (r) : (δ.pol a).d (C r) = C (δ.d r) := by ext; simp [pol_d, coeff_C, apply_ite δ.d]
theorem DerivationAlong.pol_X : (δ.pol a).d X = C a * (1 + X) := by
  have : δ.cw X = 0 := by ext; simp [coeff_X, apply_ite δ.d, δ.one]
  simp [pol_d, this]

variable {δ} {ι : Type} {t : Fin n → R} {x y : Mat n R}
namespace HasDerivationWeight
theorem cast (h : HasDerivationWeight δ w r) (e : w = w') : HasDerivationWeight δ w' r := e ▸ h
theorem of_zero (h : δ.d r = 0) : HasDerivationWeight δ 0 r := ⟨by rw [h, zero_mul]⟩
theorem zero : HasDerivationWeight δ w 0 := ⟨by simp⟩
theorem one : HasDerivationWeight δ 0 1 := of_zero δ.one
theorem add (a : HasDerivationWeight δ w r) (b : HasDerivationWeight δ w s) : HasDerivationWeight δ w (r + s) := ⟨by simp [a.1, b.1, mul_add]⟩
theorem sub (a : HasDerivationWeight δ w r) (b : HasDerivationWeight δ w s) : HasDerivationWeight δ w (r - s) := ⟨by simp [a.1, b.1, mul_sub]⟩
theorem mul (a : HasDerivationWeight δ w r) (b : HasDerivationWeight δ w' s) : HasDerivationWeight δ (w + w') (r * s) := ⟨by rw [δ.mul, a.1, b.1, map_mul]; ring⟩
theorem mul₀ (a : HasDerivationWeight δ 0 r) (b : HasDerivationWeight δ w s) : HasDerivationWeight δ w (r * s) := (a.mul b).cast (zero_add _)
theorem sum {s : Finset ι} {r : ι → R} (a : ∀ i, HasDerivationWeight δ w (r i)) : HasDerivationWeight δ w (∑ i ∈ s, r i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero fun i _ => a i
theorem prod {s : Finset ι} {r : ι → R} (a : ∀ i, HasDerivationWeight δ w (r i)) : HasDerivationWeight δ (s.card * w) (∏ i ∈ s, r i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using one
  | cons i s _ h => rw [Finset.prod_cons, Finset.card_cons]; exact ((a i).mul h).cast (by push_cast; ring)
theorem pow (a : HasDerivationWeight δ w r) (m : ℕ) : HasDerivationWeight δ (m * w) (r ^ m) := by simpa using prod (s := .range m) fun _ => a
theorem det [Fintype ι] [DecidableEq ι] {M : Matrix ι ι R} (a : ∀ i k, HasDerivationWeight δ w (M i k)) : HasDerivationWeight δ (Fintype.card ι * w) M.det := by
  rw [Matrix.det_apply']
  exact sum fun σ => mul₀ (of_zero (by rw [← zsmul_one, map_zsmul, δ.one, smul_zero])) (prod fun _ => a _ _)

theorem const (h : HasDerivationWeight δ w r) : HasDerivationWeight (δ.pol a) (C w) (C r) := ⟨by simp [δ.pol_C, h.1]⟩
theorem var : HasDerivationWeight (δ.pol a) (C a) (1 + X) := ⟨by simp [δ.pol_X, DerivationAlong.one]⟩
theorem deriv (h : HasDerivationWeight (δ.pol a) (C w) P) : HasDerivationWeight (δ.pol a) (C w - C a) (derivative P) := by
  have e : δ.cw (derivative P) = derivative (δ.cw P) := by
    ext i; simp only [DerivationAlong.coeff_coeffwiseDerivation, coeff_derivative, ← Nat.cast_succ, ← nsmul_eq_mul', map_nsmul]
  have := congrArg derivative h.1
  constructor
  simp only [DerivationAlong.pol_d, DerivationAlong.pol_f, derivative_add, derivative_mul, derivative_C, derivative_one, derivative_X, derivative_map, e] at this ⊢
  linear_combination this
theorem res {u} (h : HasDerivationWeight (δ.pol a) (C (w + n * a)) P) (q : HasDerivationWeight (δ.pol a) u Q) (m : Mon n Q) : HasDerivationWeight δ w ((P %ₘ Q).coeff n) := by
  have e := h.1
  rw [← modByMonic_add_div P Q, map_add (δ.pol a).d, DerivationAlong.mul, q.1] at e
  simp only [DerivationAlong.pol_f, Polynomial.map_add, Polynomial.map_mul] at e
  have z := m.coeff_mod P
  have := (m.map δ.f).mod_eq (P := 0) (r := (δ.pol a).d (P %ₘ Q) - C (w + n * a) * (P %ₘ Q).map δ.f)
    ((δ.pol a).d (P /ₘ Q) + (u - C (w + n * a)) * (P /ₘ Q).map δ.f)
    (fun i l => by rw [coeff_sub, coeff_C_mul, coeff_map, δ.coeff_pol, z i l, z (i + 1) (by omega)]; simp) (by linear_combination e)
  have := congrArg (coeff · n) this
  simp only [zero_modByMonic, coeff_zero, coeff_sub, coeff_C_mul, coeff_map, δ.coeff_pol, z _ n.lt_add_one, map_zero] at this
  exact ⟨by linear_combination -this⟩
theorem charpoly (h : ∀ i k, HasDerivationWeight δ a (y i k)) : HasDerivationWeight (δ.pol a) (C ((n + 1) * a)) (y - 1).charpoly := by
  refine (det (w := C a) fun i k => ?_).cast (by simp)
  rcases eq_or_ne i k with rfl | e
  · convert var.sub (h i i).const using 1; simp; ring
  · simpa [e] using zero.sub ((h i k).const (a := a))

section
variable (ht : ∀ j, HasDerivationWeight δ 0 (t j))
include ht
theorem mono (Φ : Fin n → Prop) [DecidablePred Φ] : HasDerivationWeight δ 0 (∏ j, if Φ j then t j else 1) :=
  (prod fun j => by split_ifs; exacts [ht j, one]).cast (mul_zero _)
variable (hx : ∀ i k, HasDerivationWeight δ w (x i k))
include hx
protected theorem toMat (i k) : HasDerivationWeight δ w (toMat t x i k) := (mono ht _).mul₀ (hx i k)
omit ht hx in
theorem card (j : Fin n) : Fintype.card {i : Fin (n + 1) // j.1 < i.1} = n - j :=
  (Fintype.card_of_subtype (Finset.Ioi j.castSucc) fun _ => Finset.mem_Ioi).trans (by simp)
protected theorem minor (j : Fin n) : HasDerivationWeight δ ((n - j.1 : ℕ) * w) (minor t j x) :=
  (det fun _ _ => .toMat ht hx _ _).cast (by rw [card])
variable (hy : ∀ i k, HasDerivationWeight δ w' (y i k))
include hy
protected theorem weight_omul (i k) : HasDerivationWeight δ (w + w') (triangularAlgebraMul t x y i k) := by
  simp only [orderMul_apply, cst]; exact sum fun _ => ((mono ht _).mul₀ (hx _ _)).mul (hy _ _)
protected theorem defect (j : Fin n) : HasDerivationWeight δ ((n - j.1 : ℕ) * (w + w')) (defect t j x y) := by
  have ev {w P} (h : HasDerivationWeight (δ.pol 0) (C w) P) : HasDerivationWeight δ w (P.divX.eval (t j)) := by
    rw [eval_eq_sum_range]
    exact sum fun i => (mul (w := w) ⟨by simpa [δ.coeff_pol] using congrArg (coeff · (i + 1)) h.1⟩ ((ht j).pow i)).cast (by simp)
  have u (l) : HasDerivationWeight δ 0 (Function.update t j 1 l) := by rw [Function.update_apply]; split_ifs; exacts [one, ht l]
  refine ev ((det (w := C (w + w')) fun i k => add (const ?_) (mul₀ (of_zero (r := X) (by simp [δ.pol_X])) (const ?_))).cast (by rw [card, C_mul, C_eq_natCast]))
  all_goals simp only [Matrix.mul_apply, Gal.blk, cross, Matrix.of_apply, wt]
  exacts [sum fun _ => mul (.toMat ht hx _ _) (.toMat ht hy _ _), sum fun _ => ((mono u _).mul₀ (hx _ _)).mul (hy _ _)]
omit hy in
protected theorem weight_orderPolyEval (h : HasDerivationWeight (δ.pol w) (C w') P) (i k) : HasDerivationWeight δ w' (orderPolyEval t (x - 1) P i k) := by
  have L (x y : Mat n R) : (triangularAlgebraMul t x y).map δ.d = triangularAlgebraMul (δ.f ∘ t) (x.map δ.f) (y.map δ.d) + triangularAlgebraMul (δ.f ∘ t) (x.map δ.d) (y.map δ.f) := by
    have this (i m k) : δ.d (cst t i m k) = 0 := (mono ht _).1.trans (zero_mul _)
    ext; simp only [Matrix.map_apply, Matrix.add_apply, orderMul_apply, map_sum, ← Finset.sum_add_distrib, δ.mul, this, map_mul, map_cst]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have Z : (x - 1).map δ.d = w • (1 + (x - 1).map δ.f) := by ext; simp [Matrix.one_apply, apply_ite δ.d, δ.one, (hx _ _).1]
  have K (P) : (orderPolyEval t (x - 1) P).map δ.d = orderPolyEval (δ.f ∘ t) ((x - 1).map δ.f) ((δ.pol w).d P) := by
    induction P using ind with
    | c r => ext; simp [δ.pol_C, orderEval_C, Matrix.one_apply, apply_ite δ.d]
    | add P Q a b => simp [orderPolyEval_add, Matrix.map_add, a, b]
    | x P a => simp only [DerivationAlong.mul, δ.pol_X, DerivationAlong.pol_f, map_X, X_mul, orderPolyEval_mul, orderPolyEval_add, orderEval_X, orderEval_C, orderEval_one, L, a, Z, map_orderPolyEval, smul_orderMul, one_orderMul]
  have := K P
  rw [h.1, orderPolyEval_mul, orderEval_C, smul_orderMul, one_orderMul, DerivationAlong.pol_f, ← map_orderPolyEval] at this
  exact ⟨congrFun₂ this i k⟩
end
end HasDerivationWeight

variable (δ) in
structure IsHomogeneousElement (w : B) (g : El n R) : Prop where
  y : ∀ i k, HasDerivationWeight δ w (g.y i k)
  e : ∀ j : Fin n, HasDerivationWeight δ ((n - j.1 : ℕ) * w) (g.e j)
theorem IsHomogeneousElement.cast {g : El n R} (h : IsHomogeneousElement δ w g) (e : w = w') : IsHomogeneousElement δ w' g := e ▸ h
theorem IsHomogeneousElement.one : IsHomogeneousElement δ 0 (1 : El n R) := ⟨fun i k => by rw [El.one_y, Matrix.one_apply]; split_ifs; exacts [.one, .zero], fun _ => .zero⟩
theorem IsHomogeneousElement.mul {g h : El n R} (ht : ∀ j, HasDerivationWeight δ 0 (t j)) (a : IsHomogeneousElement δ w g) (b : IsHomogeneousElement δ w' h) : IsHomogeneousElement δ (w + w') (groupLaw₂ t g h) :=
  ⟨.weight_omul ht a.y b.y, fun j => (((HasDerivationWeight.defect ht a.y b.y j).add (((HasDerivationWeight.minor ht a.y j).mul (b.e j)).cast (mul_add ..).symm)).add
    (((a.e j).mul (.minor ht b.y j)).cast (mul_add ..).symm)).sub ((((ht j).mul₀ (a.e j)).mul (b.e j)).cast (mul_add ..).symm)⟩

end ArtinAllFields.EF.RankInduction₂.Summands₂
