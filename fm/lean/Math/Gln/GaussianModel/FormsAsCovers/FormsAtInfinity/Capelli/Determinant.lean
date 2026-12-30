import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination

namespace FormsAsCovers.Infinity.Capelli

open Finset Equiv

variable {A B : Type*} [Ring A] [Ring B] {n : ℕ}

def HasGLCommutators (L : Matrix (Fin n) (Fin n) A) : Prop := ∀ a b c d,
  L a b * L c d - L c d * L a b = (if a = d then L c b else 0) - if c = b then L a d else 0

variable {L : Matrix (Fin n) (Fin n) A}

def less (L : Matrix (Fin n) (Fin n) A) (z : A) : Matrix (Fin n) (Fin n) A :=
  .of fun a b => L a b - if a = b then z else 0

lemma less_apply (z : A) (a b) : less L z a b = L a b - if a = b then z else 0 := rfl

lemma HasGLCommutators.less (h : HasGLCommutators L) {z : A} (hz : ∀ a b, Commute z (L a b)) : HasGLCommutators (less L z) := by
  intro a b c d
  have e : Capelli.less L z a b * Capelli.less L z c d - Capelli.less L z c d * Capelli.less L z a b =
      L a b * L c d - L c d * L a b := by
    simp only [less_apply]
    split_ifs <;> simp only [mul_sub, sub_mul, (hz _ _).eq, sub_zero] <;> abel
  rw [e, h]
  simp only [less_apply]
  split_ifs <;> abel

def word : {r : ℕ} → Matrix (Fin n) (Fin n) A → (Fin r → Fin n) → (Fin r → Fin n) → A
  | 0, _, _, _ => 1
  | _ + 1, L, i, j => L (i 0) (j 0) * word (less L 1) (i ∘ Fin.succ) (j ∘ Fin.succ)

def minor (L : Matrix (Fin n) (Fin n) A) (i : Fin n → Fin n) : A :=
  ∑ σ : Perm (Fin n), (Perm.sign σ : ℤ) • word L i σ

def cap (L : Matrix (Fin n) (Fin n) A) : A := minor L id

lemma swap_succ {r : ℕ} (a b : Fin r) :
    (swap a.succ b.succ) ∘ Fin.succ = Fin.succ ∘ swap a b := by
  ext1 x
  exact (Fin.succ_injective r).swap_apply a b x

lemma word_swap {r : ℕ} (t : Fin r) (h : HasGLCommutators L) (i j : Fin (r + 1) → Fin n) :
    word L i j + word L (i ∘ swap t.castSucc t.succ) j =
      word L i (j ∘ swap t.castSucc t.succ) +
        word L (i ∘ swap t.castSucc t.succ) (j ∘ swap t.castSucc t.succ) := by
  induction r generalizing L with
  | zero => exact t.elim0
  | succ r ih =>
    cases t using Fin.cases with
    | zero =>
      have e (i : Fin (r + 2) → Fin n) : ((i ∘ swap (0 : Fin (r + 1)).castSucc (0 : Fin (r + 1)).succ) ∘
          Fin.succ) ∘ Fin.succ = (i ∘ Fin.succ) ∘ Fin.succ := by
        ext1 x
        exact congrArg i (swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (Fin.succ_succ_ne_one _))
      simp only [word, e, ← mul_assoc, ← add_mul]
      congr 1
      simp only [Function.comp_apply, Fin.castSucc_zero, swap_apply_left, swap_apply_right, less_apply,
        mul_sub, mul_ite, mul_one, mul_zero]
      linear_combination (norm := abel) h (i 0) (j 0) (i (Fin.succ 0)) (j (Fin.succ 0)) -
        h (i 0) (j (Fin.succ 0)) (i (Fin.succ 0)) (j 0)
    | succ t =>
      have z : swap t.castSucc.succ t.succ.succ 0 = 0 :=
        swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm
      have w (i j : Fin (r + 2) → Fin n) :
        word L i j = L (i 0) (j 0) * word (less L 1) (i ∘ Fin.succ) (j ∘ Fin.succ) := rfl
      rw [← Fin.succ_castSucc, w, w, w, w]
      simp only [Function.comp_apply, z, Function.comp_assoc, swap_succ, ← mul_add]
      exact congrArg _ (ih t (h.less fun _ _ => Commute.one_left _) (i ∘ Fin.succ) (j ∘ Fin.succ))

lemma word_mem (S : Subring A) (h : ∀ a b, L a b ∈ S) {r : ℕ} (i j : Fin r → Fin n) : word L i j ∈ S := by
  induction r generalizing L with
  | zero => exact S.one_mem
  | succ r ih =>
    refine S.mul_mem (h _ _) (ih (fun a b => S.sub_mem (h a b) ?_) _ _)
    split_ifs <;> simp

lemma cap_mem (S : Subring A) (h : ∀ a b, L a b ∈ S) : cap L ∈ S :=
  sum_mem fun _ _ => zsmul_mem (word_mem S h _ _) _

lemma less_map (f : A →+* B) (z : A) : (less L z).map f = less (L.map f) (f z) := by
  ext a b
  simp [less_apply, apply_ite f]

lemma word_map (f : A →+* B) {r : ℕ} (i j : Fin r → Fin n) : f (word L i j) = word (L.map f) i j := by
  induction r generalizing L with
  | zero => exact f.map_one
  | succ r ih => simp [word, ih, less_map]

lemma cap_map (f : A →+* B) : f (cap L) = cap (L.map f) := by
  simp only [cap, minor, map_sum, map_zsmul, word_map]

variable [Algebra ℂ A]

lemma eq_zero_of_neg {x : A} (h : x = -x) : x = 0 := by
  have e : (2 : ℂ) • x = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 h
  simpa using e

theorem minor_perm (h : HasGLCommutators L) (τ : Perm (Fin n)) (i : Fin n → Fin n) :
    minor L (i ∘ τ) = (Perm.sign τ : ℤ) • minor L i := by
  cases n with
  | zero => simp [Subsingleton.elim τ 1]
  | succ n =>
    have m : τ ∈ Submonoid.closure (Set.range fun t : Fin n => swap t.castSucc t.succ) := by
      rw [Perm.mclosure_swap_castSucc_succ]; trivial
    induction m using Submonoid.closure_induction generalizing i with
    | one => simp
    | mul σ τ _ _ a b =>
      rw [Perm.coe_mul, ← Function.comp_assoc, b, a, smul_smul, map_mul, Units.val_mul, mul_comm]
    | mem τ m =>
      obtain ⟨t, rfl⟩ := m
      have s : Perm.sign (swap t.castSucc t.succ) = -1 := Perm.sign_swap Fin.castSucc_lt_succ.ne
      simp only [s, Units.val_neg, Units.val_one, neg_smul, one_smul]
      refine eq_neg_of_add_eq_zero_right (eq_zero_of_neg ?_)
      simp only [minor, ← sum_add_distrib, ← smul_add, ← sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.mulRight (swap t.castSucc t.succ)) _ _ fun σ => ?_
      simp only [coe_mulRight, map_mul, s, mul_neg, mul_one, Units.val_neg, neg_smul, neg_neg, Perm.coe_mul]
      rw [word_swap t h]

theorem exists_adj (h : HasGLCommutators L) (S : Subring A) (m : ∀ a b, L a b ∈ S) (k : Fin n) :
    ∃ w : Fin n → A, (∀ j, w j ∈ S) ∧ ∀ i, ∑ j, L i j * w j = if i = k then cap L else 0 := by
  cases n with
  | zero => exact k.elim0
  | succ n =>
    let t : Fin n → Fin (n + 1) := swap 0 k ∘ Fin.succ
    let u (σ : Perm (Fin (n + 1))) : A :=
      (Perm.sign (swap 0 k) : ℤ) • (Perm.sign σ : ℤ) • word (less L 1) t (σ ∘ Fin.succ)
    refine ⟨fun j => ∑ σ with σ 0 = j, u σ, fun j => sum_mem fun σ _ => ?_, fun i => ?_⟩
    · refine zsmul_mem (zsmul_mem (word_mem S (fun a b => S.sub_mem (m a b) ?_) _ _) _) _
      split_ifs <;> simp
    have e : ∑ j, L i j * ∑ σ with σ 0 = j, u σ = (Perm.sign (swap 0 k) : ℤ) • minor L (Fin.cons i t) := by
      simp only [sum_filter, mul_sum, mul_ite, mul_zero, minor, smul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun σ _ => ?_
      simp only [sum_ite_eq, mem_univ, ite_true, u, mul_smul_comm, word, Fin.cons_zero]
      rfl
    rw [e]
    split_ifs with ik
    · have c : (Fin.cons i t : Fin (n + 1) → _) = id ∘ swap 0 k := by
        ext1 x
        cases x using Fin.cases <;> simp [ik, t]
      rw [c, minor_perm h, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul, cap]
    · obtain ⟨x, hx⟩ := Fin.exists_succ_eq.2 (show swap 0 k i ≠ 0 by
        rwa [Ne, swap_apply_eq_iff, swap_apply_left])
      have c : (Fin.cons i t : Fin (n + 1) → _) ∘ swap 0 x.succ = Fin.cons i t := by
        ext1 y
        refine apply_swap_eq_self ?_ y
        rw [Fin.cons_zero, Fin.cons_succ]
        simp [t, hx]
      have z := minor_perm h (swap 0 x.succ) (Fin.cons i t)
      rw [c, Perm.sign_swap (Fin.succ_ne_zero x).symm] at z
      rw [eq_zero_of_neg (x := minor L (Fin.cons i t)) (by simpa using z), smul_zero]

def capAt (L : Matrix (Fin n) (Fin n) A) (c : ℂ) : A := cap (less L (algebraMap ℂ A c))

lemma less_mem (S : Subalgebra ℂ A) (h : ∀ a b, L a b ∈ S) (c : ℂ) (a b) :
    less L (algebraMap ℂ A c) a b ∈ S := by
  refine S.sub_mem (h a b) ?_
  split_ifs <;> simp

lemma capAt_mem (S : Subalgebra ℂ A) (h : ∀ a b, L a b ∈ S) (c : ℂ) : capAt L c ∈ S :=
  cap_mem S.toSubring (less_mem S h c)

lemma capAt_map [Algebra ℂ B] (f : A →ₐ[ℂ] B) (c : ℂ) : f (capAt L c) = capAt (L.map f) c := by
  have := cap_map (L := less L (algebraMap ℂ A c)) (f : A →+* B)
  rw [less_map] at this
  simpa [capAt] using this

lemma less_eq (c : ℂ) : less L (algebraMap ℂ A c) = L - algebraMap ℂ _ c := by
  ext a b
  simp [less_apply, Matrix.algebraMap_matrix_apply]

variable {M : Type*} [AddCommGroup M] [Module A M] [Module ℂ M] [IsScalarTower ℂ A M]

def HasParameters (L : Matrix (Fin n) (Fin n) A) (μ : Fin n → ℂ) (f : M) : Prop :=
  ∀ c, capAt L c • f = (∏ i, (μ i - c)) • f

open Polynomial

noncomputable def rooted (μ : Fin n → ℂ) : ℂ[X] := ∏ i, (X - C (μ i))

theorem HasParameters.aeval {μ : Fin n → ℂ} {f : M} (e : HasParameters L μ f) (h : HasGLCommutators L) (a k) :
    (aeval L (rooted μ)) a k • f = 0 := by
  let L' := less (L.map C) X
  have h' : HasGLCommutators L' := HasGLCommutators.less (fun a b c d => by
    simpa [apply_ite C] using congrArg C (h a b c d)) fun _ _ => commute_X _
  let P : ℂ[X] := (-1 : ℂ) ^ n • rooted μ
  have co (r) : (cap L').coeff r • f = P.coeff r • f := by
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro φ
    have v : (∑ s ∈ (cap L').support, monomial s (φ ((cap L').coeff s • f))) = P * C (φ f) := by
      refine Polynomial.funext fun c => ?_
      let v : A[X] →+* A := eval₂RingHom' (.id A) (algebraMap ℂ A c) fun x => Algebra.commute_algebraMap_right c _
      have hv (w) : v w = eval₂ (.id A) (algebraMap ℂ A c) w := rfl
      have m := cap_map (L := L') v
      have l : L'.map v = less L (algebraMap ℂ A c) := by
        rw [less_map]
        congr 1
        · ext a b; simp [hv]
        · simp [hv]
      have p : P.eval c = ∏ i, (μ i - c) := by
        simpa [P, rooted, eval_prod, smul_eq_C_mul] using (prod_neg (s := univ) fun i => c - μ i).symm
      have := congrArg φ (e c)
      rw [capAt, ← l, ← m, hv, eval₂_eq_sum, Polynomial.sum, Finset.sum_smul, map_sum] at this
      rw [eval_mul, eval_C, p, ← smul_eq_mul, ← map_smul, ← this, eval_finsetSum]
      refine sum_congr rfl fun s _ => ?_
      rw [← map_pow, ← Algebra.commutes, mul_smul, algebraMap_smul]
      simp [mul_comm]
    have := congrArg (coeff · r) v
    by_cases z : (cap L').coeff r = 0 <;> simpa [coeff_monomial, z, sub_eq_zero] using this
  let ev (i) : A[X] →ₗ[ℂ] A := lsum fun r => LinearMap.mulLeft ℂ ((L ^ r) a i)
  have evm (i r x) : ev i (monomial r x) = (L ^ r) a i * x := by simp [ev, sum_monomial_index]
  have z (j) (w : A[X]) : ∑ i, ev i (L' i j * w) = 0 := by
    induction w using Polynomial.induction_on' with
    | add p q a b => simp [mul_add, sum_add_distrib, a, b]
    | monomial r x =>
      simp only [L', less_apply, Matrix.map_apply, sub_mul, ite_mul, zero_mul, C_mul_monomial, X_mul_monomial,
        map_sub, apply_ite (ev _), evm, map_zero, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
      simp [pow_succ, Matrix.mul_apply, sum_mul, mul_assoc]
  obtain ⟨w, -, hw⟩ := exists_adj h' ⊤ (fun _ _ => trivial) k
  have c : ev k (cap L') = 0 := by
    have : ∑ i, ev i (∑ j, L' i j * w j) = 0 := by
      simp only [map_sum]
      rw [sum_comm]
      simp [z]
    simpa [hw, apply_ite (ev _)] using this
  obtain ⟨N, h₁, h₂⟩ : ∃ N, (cap L').natDegree < N ∧ P.natDegree < N :=
    ⟨(cap L').natDegree + P.natDegree + 1, by omega, by omega⟩
  have : (Polynomial.aeval L P) a k • f = ev k (cap L') • f := by
    rw [(cap L').as_sum_range' N h₁, aeval_eq_sum_range' h₂]
    simp only [map_sum, evm, Matrix.sum_apply, Finset.sum_smul, mul_smul, co, Matrix.smul_apply, smul_assoc]
    exact sum_congr rfl fun r _ => smul_comm _ _ _
  rw [c, zero_smul, map_smul, Matrix.smul_apply, smul_assoc] at this
  simpa using this

end FormsAsCovers.Infinity.Capelli
