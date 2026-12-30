import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.PolynomialContraction.Bijective

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial

variable {R : Type} [CommRing R]

theorem isUnit_eval_contract_X_pow_mul {q : ℕ} {w w' : R} (hq : 3 ≤ q) (hwu : IsUnit w) (hw'u : IsUnit w')
    (hfr : (X - C w) ^ q = X ^ q - C w) (hr : (-w) ^ (q - 1) = 1) {a : ℕ} (ha : a < q)
    {x : R[X]} (hx : x ∈ SpanXXSq R) (h1 : IsUnit (eval w x)) (h2 : IsUnit (eval w' x)) :
    contract q (X ^ a * (X - C w) ^ (q - 1) * x) ∈ SpanXXSq R ∧
      IsUnit (eval w (contract q (X ^ a * (X - C w) ^ (q - 1) * x))) ∧
      IsUnit (eval w' (contract q (X ^ a * (X - C w) ^ (q - 1) * x))) := by
  have hT : contract q (X ^ a * (X - C w) ^ (q - 1) * x) = ContractLetter q a 0 (q - 1) w x := by
    unfold ContractLetter; simp
  have hmem : contract q (X ^ a * (X - C w) ^ (q - 1) * x) ∈ SpanXXSq R :=
    hT ▸ contractLetter_mem_spanXXSq w (by omega) ha (by omega) (by omega) hx
  have hev : eval w (contract q (X ^ a * (X - C w) ^ (q - 1) * x)) =
      (-w) ^ (q - 1) * (w ^ a * eval w x) := by
    have : X ^ a * (X - C w) ^ (q - 1) * x = (X - C w) ^ (q - 1) * (X ^ a * x) := by ring
    rw [this, eval_contract_X_sub_C_pow_mul (by omega) w hfr]; simp
  have hevu : IsUnit (eval w (contract q (X ^ a * (X - C w) ^ (q - 1) * x))) := by
    rw [hev, hr, one_mul]; exact (hwu.pow a).mul h1
  refine ⟨hmem, hevu, ?_⟩
  rcases Nat.lt_or_ge a (q - 1) with ha' | ha'
  · obtain ⟨hd, h0⟩ := natDegree_le_two_and_coeff_zero_of_mem_spanXXSq hx
    have hH : (X ^ a * (X - C w) ^ (q - 1) : R[X]).natDegree ≤ a + (q - 1) := by
      have := natDegree_X_pow_mul_X_sub_C_pow_mul_le q a 0 (q - 1) w; simpa using this
    have hy := contract_eq_of_natDegree_lt_two_mul (q := q) (by omega) (coeff_zero_mul_eq_zero_of_right (X ^ a * (X - C w) ^ (q - 1)) h0)
      (natDegree_mul_le.trans_lt (by omega))
    rw [hy] at hevu ⊢
    simp only [eval_mul, eval_C, eval_X] at hevu ⊢
    exact (isUnit_of_mul_isUnit_left hevu).mul hw'u
  · have : a = q - 1 := by omega
    subst this
    rw [contract_pow_mul_eq_self_of_mem_spanXXSq (by omega) hfr hr hx]; exact h2

theorem neg_c_pow_q_sub_one {q : ℕ} {c : R} (h : CoefficientRingHypotheses R q c) : (-c) ^ (q - 1) = 1 := by
  rw [neg_pow, h.neg1, h.cq, one_mul]

theorem contractLetter_mem_span_isUnit_eval {q : ℕ} {c : R} (h : CoefficientRingHypotheses R q c) {a b e : ℕ} (ha : a < q)
    (hbe : (b = 0 ∧ e = q - 1) ∨ (b = q - 1 ∧ e = 0) ∨ (b = q - 1 ∧ e = q - 1))
    {x : R[X]} (hx : x ∈ SpanXXSq R) (h1 : IsUnit (eval 1 x)) (h2 : IsUnit (eval c x)) :
    ContractLetter q a b e c x ∈ SpanXXSq R ∧ IsUnit (eval 1 (ContractLetter q a b e c x)) ∧
      IsUnit (eval c (ContractLetter q a b e c x)) := by
  have hq := h.q3
  rcases hbe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hT : ContractLetter q a 0 (q - 1) c x = contract q (X ^ a * (X - C c) ^ (q - 1) * x) := by
      unfold ContractLetter; simp
    obtain ⟨m, u1, u2⟩ := isUnit_eval_contract_X_pow_mul hq h.cu isUnit_one h.auxCountIdentity (neg_c_pow_q_sub_one h) ha hx h2 h1
    rw [hT]; exact ⟨m, u2, u1⟩
  · have hT : ContractLetter q a (q - 1) 0 c x = contract q (X ^ a * (X - C 1) ^ (q - 1) * x) := by
      unfold ContractLetter; simp
    obtain ⟨m, u1, u2⟩ := isUnit_eval_contract_X_pow_mul hq isUnit_one h.cu h.fr1 h.neg1 ha hx h1 h2
    rw [hT]; exact ⟨m, u1, u2⟩
  · refine ⟨contractLetter_mem_spanXXSq c (by omega) ha (by omega) (by omega) hx, ?_, ?_⟩
    · rw [eval_one_contractLetter h]
      have h1c : IsUnit (1 - c) := by
        have : 1 - c = -(c - 1) := by ring
        rw [this]; exact h.c1u.neg
      exact ((isUnit_one.neg.pow _).mul (h1c.pow _)).mul h1
    · rw [eval_c_contractLetter h]
      exact ((h.cu.neg.pow _).mul ((h.cu.pow _).mul (h.c1u.pow _))).mul h2

theorem iInf_map_pow_eq_of_surjOn {M : Type} [AddCommGroup M] [Module R M] (f : Module.End R M)
    (L N : Submodule R M) (k : ℕ) (hNL : N ≤ L) (hLN : ∀ x ∈ L, (f ^ k) x ∈ N)
    (hs : ∀ y ∈ N, ∃ x ∈ N, f x = y) : ⨅ m : ℕ, L.map (f ^ m) = N := by
  have iter : ∀ m : ℕ, ∀ y ∈ N, ∃ x ∈ N, (f ^ m) x = y := by
    intro m
    induction m with
    | zero => intro y hy; exact ⟨y, hy, by simp⟩
    | succ m ih =>
      intro y hy
      obtain ⟨x1, hx1, rfl⟩ := hs y hy
      obtain ⟨x, hx, hx'⟩ := ih x1 hx1
      exact ⟨x, hx, by rw [pow_succ', Module.End.mul_apply, hx']⟩
  apply le_antisymm
  · refine (iInf_le _ k).trans ?_
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
    exact hLN x hx
  · refine le_iInf fun m => ?_
    intro y hy
    obtain ⟨x, hx, hxy⟩ := iter m y hy
    exact Submodule.mem_map.2 ⟨x, hNL hx, hxy⟩

theorem finrank_spanXXSq [Nontrivial R] : Module.finrank R (SpanXXSq R) = 2 := by
  have hli : LinearIndependent R ![(X : R[X]), X ^ 2] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    rw [smul_eq_C_mul, smul_eq_C_mul] at hst
    have e1 := congrArg (fun P => P.coeff 1) hst
    have e2 := congrArg (fun P => P.coeff 2) hst
    simp at e1 e2
    exact ⟨e1, e2⟩
  have := finrank_span_eq_card hli
  rw [Matrix.range_cons_cons_empty] at this
  unfold SpanXXSq
  rw [this]; simp

theorem finrank_span_X [Nontrivial R] : Module.finrank R (Submodule.span R {(X : R[X])}) = 1 := by
  have hli : LinearIndependent R ![(X : R[X])] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_one, smul_eq_C_mul] at hg
    have e1 := congrArg (fun P => P.coeff 1) hg
    simp at e1
    rw [Subsingleton.elim i 0]; simpa using e1
  have := finrank_span_eq_card hli
  rw [Matrix.range_cons_empty] at this
  rw [this]; simp

end Hzk
end G
end PadicSections
