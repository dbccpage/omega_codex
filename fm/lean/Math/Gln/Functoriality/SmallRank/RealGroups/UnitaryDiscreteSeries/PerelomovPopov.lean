import Gln.Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.EnvelopingAlgebraCoproduct
section
open Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.Hs
variable {n : ℕ}
abbrev R (n : ℕ) := MvPolynomial (Fin n) ℂ
def sp : ℕ → I n → R n
  | 0 => fun _ => 1
  | k + 1 => fun a => MvPolynomial.X a * sp k a - ∑ c ∈ Iio a, sp k c
def Lo (n m : ℕ) : Finset (Fin n) := univ.filter fun i => (i : ℕ) < m
theorem Lo_succ (j : Fin n) : Lo n (j + 1) = insert j (Lo n j) := by ext i; simp [Lo, Fin.ext_iff]; omega
theorem Lo_not (j : Fin n) : j ∉ Lo n j := by simp [Lo]
theorem Lo_top : Lo n n = univ := by ext i; simp [Lo]
theorem Lo_zero : Lo n 0 = ∅ := by ext i; simp [Lo]
theorem Lo_eq (j : Fin n) : Lo n j = Iio j := by ext i; simp [Lo]
theorem perelomovPopov_product_identity {A : Type} [CommRing A] (t : A) (x α : Fin n → A)
    (ha : ∀ j, (1 - x j * t) * α j = 1 - t * ∑ i ∈ Iio j, α i) :
    (1 - t * ∑ i, α i) * ∏ i, (1 - x i * t) = ∏ i, (1 - t - x i * t) := by
  have key : ∀ m ≤ n, (1 - t * ∑ i ∈ Lo n m, α i) * ∏ i ∈ Lo n m, (1 - x i * t) = ∏ i ∈ Lo n m, (1 - t - x i * t) :=
    fun m hm => by
    induction m with
    | zero => simp [Lo_zero]
    | succ m ih =>
      have i2 := ih (by omega)
      obtain ⟨j, rfl⟩ : ∃ j : Fin n, m = j := ⟨⟨m, hm⟩, rfl⟩
      have a := ha j
      rw [← Lo_eq] at a
      simp only [Lo_succ, sum_insert (Lo_not j), prod_insert (Lo_not j)]
      linear_combination (1 - t - x j * t) * i2 - t * (∏ i ∈ Lo n j, (1 - x i * t)) * a
  simpa only [Lo_top] using key n le_rfl
section
open PowerSeries
def rs (a : I n) : (R n)⟦X⟧ := mk fun k => sp k a
theorem perelomovPopov_series_recursion (a : I n) : (1 - C (MvPolynomial.X a) * X) * rs a = 1 - X * ∑ c ∈ Iio a, rs c := by
  ext1 k
  rw [sub_mul, mul_assoc]
  cases k with
  | zero => simp [rs, sp]
  | succ k => simp [rs, sp, coeff_succ_X_mul, coeff_one]
theorem perelomovPopov_series_mul_prod : (1 - X * ∑ i, rs i) * ∏ i : Fin n, (1 - C (MvPolynomial.X i) * X) =
    ∏ i : Fin n, (1 - X - C (MvPolynomial.X i) * X : (R n)⟦X⟧) := perelomovPopov_product_identity _ _ _ perelomovPopov_series_recursion
theorem mk_one_pow_mul (c : ℂ) : (mk fun j => c ^ j) * (1 - C c * X) = 1 := by
  ext k
  rw [mul_sub, ← mul_assoc]
  cases k with
  | zero => simp
  | succ k => simp [coeff_succ_mul_X, coeff_one, pow_succ]
theorem aeval_sum_sp_eq_perelomovPopov (lam : Fin n → ℂ) (k) :
    MvPolynomial.aeval (fun i => lam i + ((n : ℂ) - 1) / 2) (∑ a, sp k a) = pp lam k := by
  set l := fun i => lam i + ((n : ℂ) - 1) / 2 with hl
  have h := congrArg (PowerSeries.map (MvPolynomial.aeval l : R n →ₐ[ℂ] ℂ).toRingHom) (perelomovPopov_series_mul_prod (n := n))
  simp only [map_mul, map_prod, map_sub, map_one, map_X, map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.aeval_X] at h
  have e : ∏ i, ((1 : ℂ⟦X⟧) - C (lam i + ((n : ℂ) + 1) / 2) * X) * (PowerSeries.mk fun j => l i ^ j) =
      1 - X * PowerSeries.map (MvPolynomial.aeval l : R n →ₐ[ℂ] ℂ).toRingHom (∑ i, rs i) := by
    rw [prod_mul_distrib, prod_congr rfl (g := fun i => (1 : ℂ⟦X⟧) - X - C (l i) * X) fun i _ => by
      rw [show lam i + ((n : ℂ) + 1) / 2 = l i + 1 by simp only [hl]; ring, map_add, map_one]; ring, ← h, mul_assoc,
      ← prod_mul_distrib, prod_eq_one fun i _ => by rw [mul_comm]; exact mk_one_pow_mul _, mul_one]
    rfl
  unfold pp
  rw [Fintype.card_fin, e]
  simp [coeff_succ_X_mul, coeff_one, rs]
def ε (n k : ℕ) : R n := (-1) ^ k * MvPolynomial.esymm (Fin n) ℂ k
theorem prod_eq (a : (R n)⟦X⟧) : ∏ i : Fin n, (a - C (MvPolynomial.X i) * X) =
    ∑ k ∈ range (n + 1), C (ε n k) * (X ^ k * a ^ (n - k)) := by
  rw [prod_congr rfl (g := fun i => (-1 * X) * C (MvPolynomial.X i) + a) fun i _ => by ring,
    prod_add, sum_powerset, card_univ, Fintype.card_fin]
  refine sum_congr rfl fun k _ => ?_
  simp only [ε, MvPolynomial.esymm, map_sum, map_mul, map_prod, mul_sum, sum_mul]
  refine sum_congr rfl fun s hs => ?_
  rw [prod_mul_distrib, prod_const, prod_const, card_univ_sdiff, Fintype.card_fin, (mem_powersetCard.1 hs).2]
  simp only [map_pow, map_neg, map_one, mul_pow]; ring
theorem ε_mem (S : Subalgebra ℂ (R n)) (h : ∀ k, ∑ a, sp k a ∈ S) : ∀ m ≤ n, ε n m ∈ S := by
  let PP := (PowerSeries.map S.val.toRingHom).range
  have mem : ∀ f, f ∈ PP ↔ ∀ k, coeff k f ∈ S := fun f =>
    ⟨by rintro ⟨g, rfl⟩ k; simp, fun h => ⟨mk fun k => ⟨_, h k⟩, by ext1 k; simp⟩⟩
  have hX : X ∈ PP := ⟨X, map_X _⟩
  have pp := perelomovPopov_series_mul_prod (n := n)
  have hΓ : ∑ i : Fin n, rs i ∈ PP := (mem _).2 fun k => by simpa [rs] using h k
  generalize ∑ i : Fin n, rs i = Γ at pp hΓ
  set G := 1 - X * Γ with hG
  have gP : G ∈ PP := sub_mem (one_mem _) (mul_mem hX hΓ)
  have g0 : coeff 0 G = 1 := by simp [hG]
  have e : ∑ k ∈ range (n + 1), C (ε n k) * (X ^ k * (G - (1 - X) ^ (n - k))) = 0 := by
    have a := prod_eq (n := n) 1
    have b := prod_eq (n := n) (1 - X)
    simp only [one_pow, mul_one] at a b
    simp only [mul_sub, sum_sub_distrib, ← mul_assoc, ← sum_mul] at b ⊢
    rw [← a, ← b, ← pp]; ring
  clear_value G
  have c1 : ∀ k : ℕ, coeff 1 (G - (1 - X) ^ k) = coeff 1 G + k := fun k => by
    simp [coeff_one_pow, coeff_one, coeff_X]
  have key : ∀ m ≤ n, ε n m * (coeff 1 G + (n - m : ℕ)) +
      ∑ k ∈ range m, ε n k * coeff (m + 1 - k) (G - (1 - X) ^ (n - k)) = 0 := fun m hm => by
    have := congrArg (coeff (m + 1)) e
    rw [map_sum, map_zero, ← sum_range_add_sum_Ico _ (show m + 1 ≤ n + 1 by omega), sum_range_succ,
      sum_eq_zero (s := Ico _ _) fun k hk => by
        rw [coeff_C_mul, coeff_X_pow_mul']
        split_ifs with q
        · rw [show m + 1 - k = 0 by have := (mem_Ico.1 hk).1; omega, map_sub, g0]; simp
        · simp,
      add_zero, add_comm, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega), show m + 1 - m = 1 by omega, c1] at this
    rw [← this]; congr 1
    exact sum_congr rfl fun k hk => by rw [coeff_C_mul, coeff_X_pow_mul', if_pos (by have := mem_range.1 hk; omega)]
  have k0 := key 0 (by omega)
  have e0 : ε n 0 = 1 := by simp [ε]
  simp only [e0, one_mul, range_zero, sum_empty, add_zero] at k0
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases m with _ | m
    · rw [e0]; exact one_mem _
    have k := key _ hm
    have : ∑ k ∈ range (m + 1), ε n k * coeff (m + 1 + 1 - k) (G - (1 - X) ^ (n - k)) ∈ S :=
      sum_mem fun k hk => mul_mem (ih k (mem_range.1 hk) (by have := mem_range.1 hk; omega))
        ((mem _).1 (sub_mem gP (pow_mem (sub_mem (one_mem _) hX) _)) _)
    generalize ∑ k ∈ range (m + 1), ε n k * coeff (m + 1 + 1 - k) (G - (1 - X) ^ (n - k)) = s at k this
    have e3 : s = ((m + 1) : ℂ) • ε n (m + 1) := by
      rw [Algebra.smul_def]
      push_cast [Nat.cast_sub hm, Nat.sub_zero] at k k0
      simp only [map_add, map_one, map_natCast]
      linear_combination k - ε n (m + 1) * k0
    have := S.smul_mem this ((m + 1) : ℂ)⁻¹
    rwa [e3, smul_smul, inv_mul_cancel₀ (by norm_cast), one_smul] at this
end
open MvPolynomial in
theorem inv_mem (S : Subalgebra ℂ (R n)) (h : ∀ k, ∑ a, sp k a ∈ S) (Q : R n) (hP : Q.IsSymmetric) : Q ∈ S := by
  obtain ⟨q, e⟩ := esymmAlgHom_surjective ℂ (σ := Fin n) (n := n) (by simp) ⟨Q, hP⟩
  replace e := congrArg Subtype.val e
  rw [esymmAlgHom_apply] at e
  rw [show Q = _ from e.symm]
  clear e hP
  induction q using MvPolynomial.induction_on with
  | C a => simpa using S.algebraMap_mem a
  | add p q a b => simpa using add_mem a b
  | mul_X p i a =>
    simp only [map_mul, aeval_X]
    refine mul_mem a ?_
    convert mul_mem (pow_mem (neg_mem (one_mem S)) (i + 1)) (ε_mem S h (i + 1) i.2) using 1
    rw [ε, ← mul_assoc, ← mul_pow]; simp
end UnitaryWhittaker.Hs
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.Hs
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}
theorem diagonal_matrixUnit_comm (a b : I n) : E a a * E b b = E b b * E a a := by
  rw [← sub_eq_zero, matrixUnit_commutator]; by_cases h : a = b <;> simp [h]
def DiagonalCartanSubalgebra (n : ℕ) : Subalgebra ℂ (GlEnvelopingAlgebra n) := Algebra.adjoin ℂ (Set.range fun a => E a a)
instance : IsMulCommutative (DiagonalCartanSubalgebra n) := Algebra.isMulCommutative_adjoin ℂ (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _; exact diagonal_matrixUnit_comm a b)
open scoped IsMulCommutative in
def ev : R n →ₐ[ℂ] GlEnvelopingAlgebra n := (DiagonalCartanSubalgebra n).val.comp (MvPolynomial.aeval fun i : Fin n =>
  (⟨E i i, Algebra.subset_adjoin ⟨_, rfl⟩⟩ : DiagonalCartanSubalgebra n) + algebraMap ℂ _ ((i : ℕ) : ℂ))
theorem ev_X (i : Fin n) : ev (MvPolynomial.X i) = E i i + algebraMap ℂ _ ((i : ℕ) : ℂ) := by
  simp [ev]
def wt (a : I n) : ℤ := (a : ℕ)
theorem wt_lt {a b : I n} : wt a < wt b ↔ a < b := Int.ofNat_lt
theorem wt_eq {a b : I n} : wt a = wt b ↔ a = b := by simp [wt, Fin.ext_iff]
theorem Sq_diag (k) : EnvelopingMatrixSequence₂ (wt (n := n)) k = diagonal fun a => ev (sp k a) := by
  induction k with
  | zero => simp [EnvelopingMatrixSequence₂, sp]
  | succ k ih =>
    ext a b
    by_cases h : a = b
    swap
    · rw [bd_Sq _ _ _ _ (mt wt_eq.1 h), diagonal_apply_ne _ h]
    subst h
    rw [Sq_succ, ih, Finset.sum_congr rfl (g := fun c => (if c = a then E a a * ev (sp k a) else 0) +
      if c < a then ev (sp k a) - ev (sp k c) else 0) fun c _ => by
        simp only [wt_eq, wt_lt]; by_cases q : c = a <;> simp [q],
      Finset.sum_add_distrib, ← Finset.sum_filter (s := Finset.univ) (· < a), Finset.filter_gt_eq_Iio]
    simp [sp, ev_X, add_mul, add_sub_assoc]
theorem mul_mem_matrixUnitRightIdeal_of_comm {p} {m x : GlEnvelopingAlgebra n} (c : ∀ a b, p a b → E a b * m = m * E a b) (h : x ∈ MatrixUnitRightIdeal p) : m * x ∈ MatrixUnitRightIdeal p := by
  induction h using Submodule.span_induction with
  | mem u hu => obtain ⟨a, b, v, s, rfl⟩ := hu; exact Submodule.subset_span ⟨a, b, m * v, s, by rw [← mul_assoc, ← c a b s, mul_assoc]⟩
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul a b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hb
def CommutesWithLevi₂ (ν : I n → ℤ) (m : GlEnvelopingAlgebra n) : Prop := ∀ a d, ν a = ν d → E a d * m = m * E a d
variable {B : Type} [Ring B] [Algebra ℂ B]
def CentralSymbolSubalgebra (ν : I n → ℤ) (A : GlEnvelopingAlgebra n →ₐ[ℂ] B) (l : I n → ℂ) : Subalgebra ℂ (R n) where
  carrier := {P | ∃ z m, z ∈ Subalgebra.center ℂ (GlEnvelopingAlgebra n) ∧ A z = algebraMap ℂ B (MvPolynomial.aeval l P) ∧ CommutesWithLevi₂ ν m ∧
    z - m ∈ MatrixUnitRightIdeal (fun a b => ν a < ν b) ∧ m - ev P ∈ MatrixUnitRightIdeal fun a b => ν a = ν b ∧ wt a < wt b}
  algebraMap_mem' c := ⟨algebraMap ℂ _ c, algebraMap ℂ _ c, Subalgebra.algebraMap_mem _ c, by simp,
    fun _ _ _ => (Algebra.commutes _ _).symm, by simp, by rw [AlgHom.commutes]; simp⟩
  add_mem' := by
    rintro P P' ⟨z, m, a1, a2, a3, a4, a5⟩ ⟨z', m', b1, b2, b3, b4, b5⟩
    exact ⟨z + z', m + m', add_mem a1 b1, by simp only [map_add, a2, b2],
      fun x y h => by rw [mul_add, add_mul, a3 x y h, b3 x y h],
      by convert add_mem a4 b4 using 1; abel, by convert add_mem a5 b5 using 1; rw [map_add]; abel⟩
  mul_mem' := by
    rintro P P' ⟨z, m, a1, a2, a3, a4, a5⟩ ⟨z', m', b1, b2, b3, b4, b5⟩
    have c := Subalgebra.mem_center_iff.1 b1
    refine ⟨z * z', m' * m, mul_mem a1 b1, by simp only [map_mul, a2, b2],
      fun x y h => by rw [← mul_assoc, b3 x y h, mul_assoc, a3 x y h, mul_assoc], ?_, ?_⟩
    · convert add_mem (matrixUnitRightIdeal_mul_mem a4 z') (matrixUnitRightIdeal_mul_mem b4 m) using 1; rw [sub_mul, sub_mul, c m]; abel
    · convert add_mem (mul_mem_matrixUnitRightIdeal_of_comm (fun x y s => b3 x y s.1) a5) (matrixUnitRightIdeal_mul_mem b5 (ev P)) using 1
      rw [mul_comm P, map_mul]; noncomm_ring
theorem cm_trace {ν : I n → ℤ} (k) : CommutesWithLevi₂ ν (trace (EnvelopingMatrixSequence₂ ν k)) := fun a d h => by
  simpa [trace] using cm_tr (cm_Sq h k) (fun _ => True) Iff.rfl
theorem io_eq_sum_smul_matrixUnit (X : M n) : io X = ∑ a, ∑ b, X a b • E a b := by
  simp only [← map_smul, ← map_sum, smul_single, smul_eq_mul, mul_one, ← matrix_eq_sum_single]
theorem sum_sp_mem_SS_of_trace_pow {ν : I n → ℤ} (mono : ∀ a b, ν a < ν b → wt a < wt b) (A : GlEnvelopingAlgebra n →ₐ[ℂ] B) (lam : I n → ℂ)
    (hA : ∀ k, A (trace (ElementaryImageMatrix io ^ k)) = algebraMap ℂ B (pp lam k)) (k) :
    ∑ a, sp k a ∈ CentralSymbolSubalgebra ν A fun i => lam i + ((n : ℂ) - 1) / 2 := by
  refine ⟨trace (EnvelopingMatrixSequence₂ 0 k), trace (EnvelopingMatrixSequence₂ ν k), Subalgebra.mem_center_iff.2 fun u => ?_, by rw [Sq_zero, hA, aeval_sum_sp_eq_perelomovPopov],
    cm_trace k, ?_, ?_⟩
  · induction u using U_ind with
    | h1 c => exact Algebra.commutes _ _
    | h2 X =>
      rw [io_eq_sum_smul_matrixUnit]
      exact Commute.sum_left _ _ _ fun a _ => Commute.sum_left _ _ _ fun b _ =>
        Commute.smul_left (cm_trace (ν := 0) k a b rfl) _
    | h3 x y a b => rw [mul_assoc, b, ← mul_assoc, a, mul_assoc]
    | h4 x y a b => rw [add_mul, mul_add, a, b]
  · rw [← trace_sub]
    exact Submodule.sum_mem _ fun a _ => by simpa using red (τ := 0) (ν := ν) (by simp) k a a le_rfl
  · rw [map_sum, ← trace_diagonal, ← Sq_diag, ← trace_sub]
    exact Submodule.sum_mem _ fun a _ => red mono k a a le_rfl
def lp (ν : I n → ℤ) : R n := ∑ a, MvPolynomial.C (ν a : ℂ) * MvPolynomial.X a
theorem ev_lp (ν : I n → ℤ) : ev (lp ν) = io (diagonal fun a => (ν a : ℂ)) + algebraMap ℂ _ (∑ a, (ν a : ℂ) * (a : ℕ)) := by
  rw [io_eq_sum_smul_matrixUnit]
  simp only [lp, map_sum, map_mul, ev_X, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, mul_add, Finset.sum_add_distrib,
    diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [Algebra.smul_def]
theorem cm_lp (ν : I n → ℤ) : CommutesWithLevi₂ ν (ev (lp ν)) := fun a d h => by
  rw [ev_lp, mul_add, add_mul, Algebra.commutes, add_left_inj, ← sub_eq_zero, envelopingInclusion_commutator, ← map_zero io]
  congr 1; ext x y
  simp only [Matrix.sub_apply, mul_diagonal, diagonal_mul, single_apply]
  split_ifs with q
  · obtain ⟨rfl, rfl⟩ := q; simp [h]
  · simp
open Polynomial in
theorem key {ν : I n → ℤ} (mono : ∀ a b, ν a < ν b → a < b) (s0 : ∑ a, (ν a : ℂ) = 0) (lam : Fin n → ℂ)
    (A : GlEnvelopingAlgebra n →ₐ[ℂ] B) (hA : ∀ k, A (trace (ElementaryImageMatrix io ^ k)) = algebraMap ℂ B (pp lam k)) :
    ∃ u ∈ MatrixUnitRightIdeal fun a b => ν a < ν b,
      aeval (A (ev (lp ν))) (∏ w : Equiv.Perm (I n), (X - C (∑ a, (ν a : ℂ) * lam (w a)))) = A u := by
  have hl := cm_lp ν
  set Q : (R n)[X] := ∏ w : Equiv.Perm (I n), (X - C (MvPolynomial.rename w (lp ν))) with hQ
  have inv : ∀ k, (Q.coeff k).IsSymmetric := fun k w => by
    have : Q.map (MvPolynomial.rename w : R n →ₐ[ℂ] R n).toRingHom = Q := by
      simp only [hQ, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.rename_rename]
      exact Fintype.prod_equiv (Equiv.mulLeft w) _ _ fun _ => rfl
    conv_rhs => rw [← this, coeff_map]
    rfl
  choose z m h1 h2 h3 h4 h5 using fun k => inv_mem _ (sum_sp_mem_SS_of_trace_pow (fun a b h => wt_lt.2 (mono a b h)) A lam hA) _ (inv k)
  have Q0 : Q.eval (lp ν) = 0 := by
    rw [hQ, eval_prod]; refine Finset.prod_eq_zero (Finset.mem_univ 1) ?_
    simp
  have m0 : ∑ k ∈ Finset.range (Q.natDegree + 1), m k * ev (lp ν) ^ k = 0 := by
    refine hc_inj (p := fun a b => ν a = ν b ∧ wt a < wt b) (fun _ _ h => wt_lt.1 h.2) ?_ fun a b t => ?_
    · rw [← sub_zero (∑ k ∈ _, _), ← map_zero ev, ← Q0, eval_eq_sum_range, map_sum, ← Finset.sum_sub_distrib]
      exact Submodule.sum_mem _ fun k _ => by simpa [sub_mul] using matrixUnitRightIdeal_mul_mem (h5 k) (ev (lp ν) ^ k)
    · exact Commute.sum_right _ _ _ fun k _ => Commute.mul_right (h3 k _ _ t.1.symm) (Commute.pow_right (hl _ _ t.1.symm) k)
  refine ⟨∑ k ∈ Finset.range (Q.natDegree + 1), (z k - m k) * ev (lp ν) ^ k,
    Submodule.sum_mem _ fun k _ => matrixUnitRightIdeal_mul_mem (h4 k) _, ?_⟩
  let f : R n →+* ℂ := (MvPolynomial.aeval (fun i => lam i + ((n : ℂ) - 1) / 2) : R n →ₐ[ℂ] ℂ)
  have : ∏ w : Equiv.Perm (I n), (X - C (∑ a, (ν a : ℂ) * lam (w a))) = Q.map f := by
    simp only [hQ, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
    refine Finset.prod_congr rfl fun w _ => ?_
    congr 2
    simp [f, lp, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, s0]
  rw [this, aeval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le)]
  simp only [sub_mul, Finset.sum_sub_distrib, m0, sub_zero, map_sum, map_mul, map_pow, coeff_map, Algebra.smul_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h2]; rfl
end UnitaryWhittaker.Hs
end
end
