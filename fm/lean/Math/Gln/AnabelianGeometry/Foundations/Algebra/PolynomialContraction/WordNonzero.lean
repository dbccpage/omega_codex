import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.PolynomialContraction.Rank

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial

variable {R : Type} [CommRing R] {q : ℕ} {c : R}

theorem spanXXSq_le_degreeLT_four [Nontrivial R] : SpanXXSq R ≤ degreeLT R 4 := by
  unfold SpanXXSq
  rw [Submodule.span_le]
  intro y hy
  rcases hy with rfl | rfl
  · exact mem_degreeLT.2 (degree_X_le.trans_lt (by decide))
  · exact mem_degreeLT.2 ((degree_X_pow_le 2).trans_lt (by decide))

theorem natDegree_le_three_of_mem_degreeLT_four {x : R[X]} (hx : x ∈ degreeLT R 4) : x.natDegree ≤ 3 := by
  rw [mem_degreeLT] at hx
  by_cases h0 : x = 0
  · simp [h0]
  · rw [degree_eq_natDegree h0] at hx
    exact Nat.lt_succ_iff.1 (by exact_mod_cast hx)

variable (T : (Fin 3 → Fin q) → Module.End R R[X])

theorem letter_mapsTo_spanXXSq (h : CoefficientRingHypotheses R q c) (hT : ∀ d x, T d x = ContractLetter q (d 0).val (d 1).val (d 2).val c x)
    (d : Fin 3 → Fin q) : ∀ x ∈ SpanXXSq R, T d x ∈ SpanXXSq R := by
  intro x hx
  rw [hT]
  exact contractLetter_mem_spanXXSq c (by linarith [h.q3]) (d 0).isLt (d 1).isLt (d 2).isLt hx

theorem letter_bijOn_spanXXSq (h : CoefficientRingHypotheses R q c) (hT : ∀ d x, T d x = ContractLetter q (d 0).val (d 1).val (d 2).val c x)
    (d : Fin 3 → Fin q)
    (hd : ((d 0).val = q - 1 ∧ (d 1).val = 1 ∧ (d 2).val = q - 1) ∨
      ((d 0).val = 1 ∧ (d 1).val = q - 1 ∧ (d 2).val = q - 1) ∨
      ((d 0).val = q - 1 ∧ (d 1).val = q - 1 ∧ (d 2).val = 1) ∨
      ((d 0).val = q - 1 ∧ (d 1).val = q - 1 ∧ (d 2).val = q - 1)) :
    Set.BijOn (T d) (SpanXXSq R) (SpanXXSq R) := by
  have hm := letter_mapsTo_spanXXSq T h hT d
  have h1c : IsUnit (1 - c) := by
    have : 1 - c = -(c - 1) := by ring
    rw [this]; exact h.c1u.neg
  rcases hd with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · refine bijOn_spanXXSq_of_eval_of_eigenvector h.cu (T d) hm (l := (-c) ^ (q - 1) * (c ^ (q - 1) * (c - 1) ^ 1)) (mu := -1)
      ((h.cu.neg.pow _).mul ((h.cu.pow _).mul (h.c1u.pow _))) isUnit_one.neg ?_ ?_
    · intro x _; rw [hT, h0, h1, h2, eval_c_contractLetter h]
    · rw [hT, h0, h1, h2, contractLetter_X_mul_X_sub_C h, map_neg, map_one]
  · refine bijOn_spanXXSq_of_eval_eval h.cu h.c1u (T d) hm (l1 := (-1) ^ (q - 1) * (1 - c) ^ (q - 1))
      (lc := (-c) ^ (q - 1) * (c ^ 1 * (c - 1) ^ (q - 1)))
      ((isUnit_one.neg.pow _).mul (h1c.pow _))
      ((h.cu.neg.pow _).mul ((h.cu.pow _).mul (h.c1u.pow _))) ?_ ?_
    · intro x _; rw [hT, h0, h1, h2, eval_one_contractLetter h]
    · intro x _; rw [hT, h0, h1, h2, eval_c_contractLetter h]
  · refine bijOn_spanXXSq_of_eval_of_eigenvector isUnit_one (T d) hm (l := (-1) ^ (q - 1) * (1 - c) ^ 1) (mu := -c)
      ((isUnit_one.neg.pow _).mul (h1c.pow _)) h.cu.neg ?_ ?_
    · intro x _; rw [hT, h0, h1, h2, eval_one_contractLetter h]
    · rw [hT, h0, h1, h2, contractLetter_X_mul_X_sub_one h]
  · refine bijOn_spanXXSq_of_eval_eval h.cu h.c1u (T d) hm (l1 := (-1) ^ (q - 1) * (1 - c) ^ (q - 1))
      (lc := (-c) ^ (q - 1) * (c ^ (q - 1) * (c - 1) ^ (q - 1)))
      ((isUnit_one.neg.pow _).mul (h1c.pow _))
      ((h.cu.neg.pow _).mul ((h.cu.pow _).mul (h.c1u.pow _))) ?_ ?_
    · intro x _; rw [hT, h0, h1, h2, eval_one_contractLetter h]
    · intro x _; rw [hT, h0, h1, h2, eval_c_contractLetter h]

theorem exists_mem_spanXXSq_word_apply_ne_zero [Nontrivial R] (h : CoefficientRingHypotheses R q c)
    (hT : ∀ d x, T d x = ContractLetter q (d 0).val (d 1).val (d 2).val c x)
    (u : List (Fin 3 → Fin q))
    (hu : ∀ d ∈ u, ((d 1).val = 0 ∧ (d 2).val = q - 1) ∨ ((d 1).val = q - 1 ∧ (d 2).val = 0) ∨
      ((d 1).val = q - 1 ∧ (d 2).val = q - 1)) :
    ∃ x ∈ SpanXXSq R, u.foldl (fun B d => T d * B) 1 x ≠ 0 := by
  have key : ∀ (v : List (Fin 3 → Fin q)), (∀ d ∈ v, ((d 1).val = 0 ∧ (d 2).val = q - 1) ∨
      ((d 1).val = q - 1 ∧ (d 2).val = 0) ∨ ((d 1).val = q - 1 ∧ (d 2).val = q - 1)) →
      ∀ B : Module.End R R[X], (∀ x ∈ SpanXXSq R, IsUnit (eval 1 x) → IsUnit (eval c x) →
        B x ∈ SpanXXSq R ∧ IsUnit (eval 1 (B x)) ∧ IsUnit (eval c (B x))) →
      ∀ x ∈ SpanXXSq R, IsUnit (eval 1 x) → IsUnit (eval c x) →
        v.foldl (fun B d => T d * B) B x ∈ SpanXXSq R ∧
          IsUnit (eval 1 (v.foldl (fun B d => T d * B) B x)) ∧
          IsUnit (eval c (v.foldl (fun B d => T d * B) B x)) := by
    intro v
    induction v with
    | nil => intro _ B hB; simpa using hB
    | cons d v ih =>
      intro hv B hB
      rw [List.foldl_cons]
      apply ih (fun d' hd' => hv d' (List.mem_cons_of_mem _ hd'))
      intro x hx h1 h2
      obtain ⟨m, u1, u2⟩ := hB x hx h1 h2
      rw [Module.End.mul_apply, hT]
      exact contractLetter_mem_span_isUnit_eval h (d 0).isLt (hv d List.mem_cons_self) m u1 u2
  have hX : (X : R[X]) ∈ SpanXXSq R := mem_spanXXSq_iff.2 ⟨1, 0, by simp⟩
  obtain ⟨_, u1, _⟩ := key u hu 1 (fun x hx h1 h2 => ⟨hx, h1, h2⟩) X hX (by simp) (by simpa using h.cu)
  refine ⟨X, hX, fun h0 => ?_⟩
  rw [h0, eval_zero] at u1
  exact not_isUnit_zero u1

end Hzk
end G
end PadicSections
