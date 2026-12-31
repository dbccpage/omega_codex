import Gln.Functoriality.SmallRank.LieTheory.WignerLemma.ChevalleyEilenberg
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Defs
open Polynomial Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ChevalleyEilenbergAlgebra
variable {σ A B : Type} [Fintype σ] [DecidableEq σ] [Ring A] [Ring B] [Algebra ℂ B]
theorem IsExteriorTensorAlgebra.poly {φ : A →+* B} {e ι : σ → B} (h : IsExteriorTensorAlgebra φ e ι) :
    IsExteriorTensorAlgebra (mapRingHom φ) (fun a => C (e a)) (fun a => C (ι a)) where
  ee i j := by rw [← C_mul, h.ee, C_neg, C_mul]
  ii i j := by rw [← C_mul, h.ii, C_neg, C_mul]
  ie i j := by rw [← C_mul, h.ie, C_sub, C_mul]; split_ifs <;> simp
  inj := map_injective φ h.inj
  ce x a := by ext k; simp [h.ce]
  ci x a := by ext k; simp [h.ci]
theorem exists_exterior_interior_matrices [Algebra ℂ A] : ∃ (e ι : σ → Matrix (Finset (Fin (Fintype.card σ))) (Finset (Fin (Fintype.card σ))) A),
    IsExteriorTensorAlgebra (Matrix.scalar _) e ι := by
  let f := (algebraMap ℂ A).mapMatrix (m := Finset (Fin (Fintype.card σ)))
  let q := Fintype.equivFin σ
  have c : ∀ (x : A) M, Matrix.scalar _ x * f M = f M * Matrix.scalar _ x := fun x M => by
    ext i j; simp [f, Algebra.commutes]
  refine ⟨fun a => f (eps ℂ (q a)), fun a => f (eps ℂ (q a))ᵀ, ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩,
    fun x y h => Matrix.scalar_inj.1 h, fun x a => c _ _, fun x a => c _ _⟩
  · rw [← map_mul, ← map_mul, ← map_neg, eq_neg_of_add_eq_zero_left (eps_eps (R := ℂ) (q i) (q j))]
  · rw [← map_mul, ← map_mul, ← map_neg, ← transpose_mul, ← transpose_mul, ← transpose_neg,
      eq_neg_of_add_eq_zero_left (eps_eps (R := ℂ) (q j) (q i))]
  · rw [← map_mul, ← map_mul, ← eq_sub_iff_add_eq'.2 (eps_iota (R := ℂ) (q j) (q i)) |>.symm, map_sub]
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
theorem pr_coeff_length_and_coeff_eq_zero {w : σ → ℤ → B[X]} {e : σ → B} (h : ∀ b n, ∃ r, w b n = C (e b) * X + C r) (l : List σ) (n : ℤ) :
    (pr w l n).coeff l.length = el e l ∧ ∀ k > l.length, (pr w l n).coeff k = 0 := by
  induction l generalizing n with
  | nil => exact ⟨by simp [pr, el], fun k hk => by simp [pr, coeff_one]; simp at hk; omega⟩
  | cons b l ih =>
    obtain ⟨r, hr⟩ := h b n
    obtain ⟨i1, i2⟩ := ih (n + 1)
    rw [pr, hr, add_mul, mul_assoc, List.length_cons]
    refine ⟨by simp [i1, i2, el_cons_eq_mul], fun k hk => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp [i2 k (by omega), i2 (k + 1) (by omega)]
def sh (A : Type) [Ring A] : A[X] →+* A[X] :=
  eval₂RingHom' C (X + C (-1)) fun a => ((commute_X _).symm.add_right (by simp))
theorem sh_C (a : A) : sh A (C a) = C a := by simp [sh]
theorem sh_X : sh A X = X - 1 := by simp [sh, sub_eq_add_neg]
theorem sh_eq (p : A[X]) : sh A p = p.comp (X + C (-1)) := rfl
theorem sh_map (φ : A →+* B) (p : A[X]) : sh B (mapRingHom φ p) = mapRingHom φ (sh A p) := by
  simp [sh_eq, map_comp]
theorem el_polynomial_C (e : σ → B) (l : List σ) : el (fun a => (C (e a) : B[X])) l = C (el e l) := by
  induction l with
  | nil => simp [el, pr]
  | cons b l ih => rw [el_cons_eq_mul, el_cons_eq_mul, ih, C_mul]
theorem capelli [Algebra ℂ A] {E : σ → σ → A} (hE : SatisfiesGLCommutationRelations E) (j0 : σ) : ∃ (c : A[X]) (Y : σ → σ → A[X]),
    c.coeff (Fintype.card σ) = 1 ∧ (∀ k > Fintype.card σ, c.coeff k = 0) ∧
    (∀ k a b, E a b * c.coeff k = c.coeff k * E a b) ∧ (∀ j a, (Y j a).coeff (Fintype.card σ) = 0) ∧
    (∀ j k, Y j k * X - ∑ a, Y j a * C (E a k) = if j = k then c else 0) ∧
    ∀ j, (X - (Fintype.card σ : A[X])) * Y j j - ∑ a, C (E a j) * Y j a = c.comp (X + C (-1)) := by
  obtain ⟨e, ι, h0⟩ := exists_exterior_interior_matrices (σ := σ) (A := A)
  set φ : A →+* Matrix (Finset (Fin (Fintype.card σ))) (Finset (Fin (Fintype.card σ))) A := Matrix.scalar _ with hφ
  clear_value φ
  have h := h0.poly
  have hE' : SatisfiesGLCommutationRelations fun a b => (C (E a b) : A[X]) := fun a b c d => by
    simp only [← C_mul, ← C_sub, hE a b c d]; split_ifs <;> simp
  have hx : ∀ y : A[X], X * y = y * X := fun y => X_mul
  obtain ⟨c, hc⟩ := h.exC hE' hx (1 - Fintype.card σ)
  have et : ∀ b, eta (mapRingHom φ) (fun a => C (e a)) (fun a b => C (E a b)) b = C (eta φ e E b) := fun b => by
    simp [eta]
  have hw : ∀ b n, ww (mapRingHom φ) (fun a => C (e a)) (fun a b => C (E a b)) X b n =
      C (e b) * X + C (e b * n - eta φ e E b) := fun b n => by
    rw [ww, et]; simp [mul_add, add_sub_assoc]
  have hs : ∀ l n, sh _ (pr (ww (mapRingHom φ) (fun a => C (e a)) (fun a b => C (E a b)) X) l n) =
      pr (ww (mapRingHom φ) (fun a => C (e a)) (fun a b => C (E a b)) X) l (n - 1) := by
    intro l
    induction l with
    | nil => simp [pr]
    | cons b l ih =>
      intro n
      have k : sh _ (ww (mapRingHom φ) (fun a => C (e a)) (fun a b => C (E a b)) X b n) =
          ww (mapRingHom φ) (fun a => C (e a)) (fun a b => C (E a b)) X b (n - 1) := by
        rw [hw, hw, map_add, map_mul, sh_C, sh_C, sh_X]
        simp only [Int.cast_sub, Int.cast_one, mul_sub, mul_one, map_sub]; abel
      rw [pr, pr, map_mul, ih, k, add_sub_cancel_right, sub_add_cancel]
  have hc' : IsCapelliElement (mapRingHom φ) (fun a => C (e a)) (fun a b => C (E a b)) X (1 - Fintype.card σ - 1) (sh A c) :=
    fun l hl hN => by rw [← hs, hc l hl hN, map_mul, el_polynomial_C, sh_C, sh_map]
  obtain ⟨Y, y1, y2, y3⟩ := h.cof hE' hx hc hc'
  have d := pr_coeff_length_and_coeff_eq_zero (fun b n => ⟨_, hw b n⟩) (j0 :: er j0) (1 - Fintype.card σ)
  rw [hc _ (nodup_cons_er j0) (length_er_add_one j0), el_polynomial_C, List.length_cons, length_er_add_one] at d
  simp only [coeff_C_mul, coe_mapRingHom, coeff_map] at d
  refine ⟨c, Y, h0.eq (nodup_cons_er j0) (by simp [d.1]), fun k hk => h0.zero (nodup_cons_er j0) (d.2 k hk), fun k a b => ?_,
    fun j a => h0.zero (nodup_er_append_singleton j) ?_, fun j k => ?_, fun j => ?_⟩
  · simpa using congrArg (coeff · k) (h.central hE' hx hc a b)
  · have := congrArg (coeff · (Fintype.card σ)) (y1 j a)
    simp only [el_polynomial_C, coeff_C_mul, coeff_mul_C, coe_mapRingHom, coeff_map] at this
    rw [← this, (pr_coeff_length_and_coeff_eq_zero (fun b n => ⟨_, hw b n⟩) _ _).2 _ (by rw [← length_er_add_one j]; omega), zero_mul]
  · rw [← y2 j k, ← length_er_add_one j]; simp
  · rw [← sh_eq, ← y3 j]; simp [sub_eq_add_neg]
def Cov (E : σ → σ → A) (Z : Matrix σ σ A) : Prop := ∀ a b c d,
  E a b * Z c d - Z c d * E a b = (if b = c then Z a d else 0) - (if d = a then Z c b else 0)
theorem Cov.pow {E : σ → σ → A} (hE : SatisfiesGLCommutationRelations E) (i : ℕ) : Cov E (of E ^ i) := by
  induction i with
  | zero => intro a b c d; simp only [pow_zero, one_apply]; by_cases h : c = d <;> by_cases h1 : b = c <;> by_cases h2 : d = a <;>
      simp [h, h1, h2] <;> grind
  | succ i ih =>
    intro a b c d
    have : ∀ x, E a b * ((of E ^ i) c x * E x d) - (of E ^ i) c x * E x d * E a b =
        (E a b * (of E ^ i) c x - (of E ^ i) c x * E a b) * E x d + (of E ^ i) c x * (E a b * E x d - E x d * E a b) := by
      intro x; noncomm_ring
    simp only [pow_succ, mul_apply, of_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, this, ih a b, hE a b]
    simp only [sub_mul, mul_sub, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    split_ifs <;> (try simp) <;> abel
theorem newton [Algebra ℂ A] {E : σ → σ → A} (hE : SatisfiesGLCommutationRelations E) (j0 : σ) : ∃ c : A[X],
    c.coeff (Fintype.card σ) = 1 ∧ (∀ k > Fintype.card σ, c.coeff k = 0) ∧
    (∀ a b, ∑ i ∈ Finset.range (Fintype.card σ + 1), (of E ^ i) a b * c.coeff i = 0) ∧
    ∀ k ≤ Fintype.card σ, ((c - c.comp (X + C (-1))) * X).coeff k =
      ∑ i ∈ Finset.range (Fintype.card σ + 1 - k), c.coeff (k + i) * (of E ^ i).trace := by
  obtain ⟨c, Y, c1, c2, c3, y0, y1, y2⟩ := capelli hE j0
  let Z : ℕ → Matrix σ σ A := fun k => of fun j a => (Y j a * X).coeff k
  have z1 : ∀ k, Z k = c.coeff k • (1 : Matrix σ σ A) + Z (k + 1) * of E := fun k => by
    ext j a
    have := congrArg (coeff · k) (y1 j a)
    simp only [coeff_sub, finset_sum_coeff, coeff_mul_C] at this
    simp only [Z, Matrix.add_apply, Matrix.smul_apply, mul_apply, of_apply, coeff_mul_X, one_apply, eq_add_of_sub_eq this]
    split_ifs <;> simp
  have z2 : ∀ n k, Z k = ∑ i ∈ Finset.range n, c.coeff (k + i) • of E ^ i + Z (k + n) * of E ^ n := by
    intro n k
    induction n with
    | zero => simp
    | succ n ih => rw [ih, z1 (k + n), Finset.sum_range_succ, add_mul, add_assoc, mul_assoc, ← pow_succ', smul_mul_assoc,
        one_mul, add_assoc]
  have z3 : ∀ k ≤ Fintype.card σ, Z k = ∑ i ∈ Finset.range (Fintype.card σ + 1 - k), c.coeff (k + i) • of E ^ i := by
    intro k hk
    have : Z (Fintype.card σ + 1) = 0 := by ext j a; simp [Z, y0]
    rw [z2 (Fintype.card σ + 1 - k) k, show k + (Fintype.card σ + 1 - k) = Fintype.card σ + 1 by omega, this]; simp
  have cp : ∀ k i a b, c.coeff k * (of E ^ i) a b = (of E ^ i) a b * c.coeff k := by
    intro k i
    induction i with
    | zero => intro a b; simp [one_apply]
    | succ i ih => intro a b; simp only [pow_succ, mul_apply, Finset.mul_sum, Finset.sum_mul, of_apply]
                   exact Finset.sum_congr rfl fun x _ => by rw [← mul_assoc, ih, mul_assoc, mul_assoc, c3]
  refine ⟨c, c1, c2, fun a b => ?_, fun k hk => ?_⟩
  · have := congrFun (congrFun (z3 0 (by simp)) a) b
    simpa [Z, Matrix.sum_apply, cp] using this.symm
  have cv : ∀ a, E a j0 * Z k j0 a - Z k j0 a * E a j0 = Z k a a - Z k j0 j0 := by
    intro a
    simp only [z3 k hk, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, c3, mul_assoc, mul_assoc, ← mul_sub, Cov.pow hE]; simp [mul_sub]
  have e : (c - c.comp (X + C (-1))) * X = C (Fintype.card σ : A) * (Y j0 j0 * X) +
      ∑ a, (C (E a j0) * (Y j0 a * X) - Y j0 a * X * C (E a j0)) := by
    have := y1 j0 j0
    rw [if_pos rfl] at this
    rw [← y2 j0]; conv_lhs => rw [← this]
    simp only [sub_mul, Finset.sum_mul, Finset.sum_sub_distrib, X_mul (p := Y j0 j0), mul_assoc, X_mul_C, map_natCast]
    abel
  have t : (Z k).trace = ∑ i ∈ Finset.range (Fintype.card σ + 1 - k), c.coeff (k + i) * (of E ^ i).trace := by
    rw [z3 k hk]; simp [trace_sum]
  rw [e, ← t]
  simp only [coeff_add, finset_sum_coeff, coeff_sub, coeff_C_mul, coeff_mul_C]
  simp only [Z, of_apply] at cv
  simp [cv, Z, trace]
end UnitaryBaseChange.ChevalleyEilenbergAlgebra
