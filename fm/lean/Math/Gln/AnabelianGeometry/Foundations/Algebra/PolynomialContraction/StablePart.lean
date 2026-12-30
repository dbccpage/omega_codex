import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.PolynomialContraction.WordNonzero

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial

variable {R : Type} [CommRing R] {q : ℕ} {c : R}

variable (T : (Fin 3 → Fin q) → Module.End R R[X])

theorem exists_word_finrank_stablePart_eq_one [Nontrivial R] (h : CoefficientRingHypotheses R q c)
    (hT : ∀ d x, T d x = ContractLetter q (d 0).val (d 1).val (d 2).val c x) :
    ∃ u : List (Fin 3 → Fin q), u ≠ [] ∧ (∀ d ∈ u, ((d 1).val = 0 ∧ (d 2).val = q - 1) ∨
      ((d 1).val = q - 1 ∧ (d 2).val = 0) ∨ ((d 1).val = q - 1 ∧ (d 2).val = q - 1)) ∧
      Module.finrank R (⨅ m : ℕ, (degreeLT R 4).map ((u.foldl (fun B d => T d * B) 1) ^ m) :
        Submodule R R[X]) = 1 := by
  have hq := h.q3
  let dA : Fin 3 → Fin q := ![⟨1, by omega⟩, ⟨0, by omega⟩, ⟨q - 1, by omega⟩]
  have hA0 : (dA 0).val = 1 := rfl
  have hA1 : (dA 1).val = 0 := rfl
  have hA2 : (dA 2).val = q - 1 := rfl
  refine ⟨[dA], List.cons_ne_nil _ _, ?_, ?_⟩
  · intro d hd
    rw [List.mem_singleton] at hd
    subst hd
    exact Or.inl ⟨hA1, hA2⟩
  have hTw : [dA].foldl (fun B d => T d * B) 1 = T dA := by simp
  rw [hTw]
  have hTA : ∀ x, T dA x = ContractLetter q 1 0 (q - 1) c x := fun x => by rw [hT, hA0, hA1, hA2]
  have hLr : ∀ y ∈ SpanXXSq R, T dA y =
      C ((X ^ 1 * (X - C 1) ^ 0 * (X - C c) ^ (q - 1) * y).coeff q) * X := by
    intro y hy
    obtain ⟨hd, h0⟩ := natDegree_le_two_and_coeff_zero_of_mem_spanXXSq hy
    rw [hTA]
    unfold ContractLetter
    have := natDegree_X_pow_mul_X_sub_C_pow_mul_le q 1 0 (q - 1) c
    exact contract_eq_of_natDegree_lt_two_mul (by omega) (coeff_zero_mul_eq_zero_of_right _ h0) (natDegree_mul_le.trans_lt (by omega))
  have hX : (X : R[X]) ∈ SpanXXSq R := mem_spanXXSq_iff.2 ⟨1, 0, by simp⟩
  set γ := (X ^ 1 * (X - C 1) ^ 0 * (X - C c) ^ (q - 1) * (X : R[X])).coeff q with hγdef
  have hγ : IsUnit γ := by
    have hev := eval_c_contractLetter h 1 0 (X : R[X])
    rw [← hTA, hLr X hX] at hev
    simp only [eval_mul, eval_C, eval_X] at hev
    have hu : IsUnit (γ * c) := by
      rw [hev]; exact ((h.cu.neg.pow _).mul ((h.cu.pow _).mul (h.c1u.pow _))).mul h.cu
    exact isUnit_of_mul_isUnit_left hu
  rw [iInf_map_pow_eq_of_surjOn (T dA) (degreeLT R 4) (Submodule.span R {(X : R[X])}) 2 ?_ ?_ ?_]
  · exact finrank_span_X
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact spanXXSq_le_degreeLT_four hX
  · intro x hx
    rw [pow_two, Module.End.mul_apply]
    have hx1 : T dA x ∈ SpanXXSq R := by
      rw [hTA]; exact contractLetter_mem_spanXXSq_of_natDegree_le_three c (by omega) le_rfl (by omega) (natDegree_le_three_of_mem_degreeLT_four hx)
    rw [hLr _ hx1, ← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · intro y hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    refine ⟨(a * ↑hγ.unit⁻¹) • X, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
    rw [map_smul, hLr X hX, ← hγdef, smul_eq_C_mul, smul_eq_C_mul, ← mul_assoc, ← map_mul, mul_assoc,
      hγ.val_inv_mul, mul_one]

theorem exists_word_stablePart_eq_span_X_X_sq [Nontrivial R] (h : CoefficientRingHypotheses R q c)
    (hT : ∀ d x, T d x = ContractLetter q (d 0).val (d 1).val (d 2).val c x) :
    ∃ u : List (Fin 3 → Fin q), u ≠ [] ∧ (∀ d ∈ u,
      ((d 0).val = q - 1 ∧ (d 1).val = 1 ∧ (d 2).val = q - 1) ∨
      ((d 0).val = 1 ∧ (d 1).val = q - 1 ∧ (d 2).val = q - 1) ∨
      ((d 0).val = q - 1 ∧ (d 1).val = q - 1 ∧ (d 2).val = 1) ∨
      ((d 0).val = q - 1 ∧ (d 1).val = q - 1 ∧ (d 2).val = q - 1)) ∧
      (⨅ m : ℕ, (degreeLT R 4).map ((u.foldl (fun B d => T d * B) 1) ^ m) :
        Submodule R R[X]) = SpanXXSq R := by
  have hq := h.q3
  let dB : Fin 3 → Fin q := ![⟨q - 1, by omega⟩, ⟨1, by omega⟩, ⟨q - 1, by omega⟩]
  have hB0 : (dB 0).val = q - 1 := rfl
  have hB1 : (dB 1).val = 1 := rfl
  have hB2 : (dB 2).val = q - 1 := rfl
  have hdB : ((dB 0).val = q - 1 ∧ (dB 1).val = 1 ∧ (dB 2).val = q - 1) ∨
      ((dB 0).val = 1 ∧ (dB 1).val = q - 1 ∧ (dB 2).val = q - 1) ∨
      ((dB 0).val = q - 1 ∧ (dB 1).val = q - 1 ∧ (dB 2).val = 1) ∨
      ((dB 0).val = q - 1 ∧ (dB 1).val = q - 1 ∧ (dB 2).val = q - 1) := Or.inl ⟨hB0, hB1, hB2⟩
  refine ⟨[dB], List.cons_ne_nil _ _, ?_, ?_⟩
  · intro d hd
    rw [List.mem_singleton] at hd
    subst hd
    exact hdB
  have hTw : [dB].foldl (fun B d => T d * B) 1 = T dB := by simp
  rw [hTw]
  refine iInf_map_pow_eq_of_surjOn (T dB) (degreeLT R 4) (SpanXXSq R) 1 spanXXSq_le_degreeLT_four ?_ ?_
  · intro x hx
    rw [pow_one, hT, hB0, hB1, hB2]
    exact contractLetter_mem_spanXXSq_of_natDegree_le_three c (by omega) (by omega) (by omega) (natDegree_le_three_of_mem_degreeLT_four hx)
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := (letter_bijOn_spanXXSq T h hT dB hdB).surjOn hy
    exact ⟨x, hx, hxy⟩

end Hzk
end G
end PadicSections
