import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace FiniteFieldGeneratorNonzeroTrace

open Polynomial

variable {kb : Type} [Field kb] [IsAlgClosed kb]

theorem cast_sub_one_ne (Q : ℕ) (hQ2 : 2 ≤ Q) (hQ0 : (Q : kb) = 0) (j : ℕ) (hj : 1 ≤ j) :
    ((Q ^ j - 1 : ℕ) : kb) ≠ 0 := by
  have h1 : 1 ≤ Q ^ j := Nat.one_le_pow _ _ (by omega)
  rw [Nat.cast_sub h1, Nat.cast_pow, hQ0, zero_pow (by omega)]
  simp

theorem prim_exists (Q : ℕ) (hQ2 : 2 ≤ Q) (hQ0 : (Q : kb) = 0) (j : ℕ) (hj : 1 ≤ j) :
    ∃ w : kb, IsPrimitiveRoot w (Q ^ j - 1) := by
  have : NeZero ((Q ^ j - 1 : ℕ) : kb) := ⟨cast_sub_one_ne Q hQ2 hQ0 j hj⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot kb (Q ^ j - 1)

theorem exists_generator_norm_exact_order (Q : ℕ) (hQ2 : 2 ≤ Q) (hQ0 : (Q : kb) = 0) (d : ℕ) (hd : 1 ≤ d) :
    ∃ la : kb, la ≠ 0 ∧ la ^ (Q ^ d) = la ∧
      ∀ e : ℤ, (la ^ ((Q ^ d - 1) / (Q - 1))) ^ e = 1 → ((Q - 1 : ℕ) : ℤ) ∣ e := by
  obtain ⟨w, hw⟩ := prim_exists Q hQ2 hQ0 d hd
  have hpos : 0 < Q ^ d - 1 := by
    have : 2 ≤ Q ^ d := le_trans hQ2 (Nat.le_self_pow (by omega) Q)
    omega
  refine ⟨w, hw.ne_zero hpos.ne', ?_, ?_⟩
  · have h1 : w ^ (Q ^ d - 1) = 1 := hw.pow_eq_one
    have e : Q ^ d = (Q ^ d - 1) + 1 := by omega
    rw [e, pow_succ, h1, one_mul]
  · intro e he
    have hdvd : (Q - 1) ∣ (Q ^ d - 1) := by
      simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow Q 1 d
    have hq : (Q ^ d - 1) / (Q - 1) ≠ 0 := by
      intro h0
      have := Nat.div_mul_cancel hdvd
      rw [h0, zero_mul] at this
      omega
    have h2 := hw.pow_of_dvd hq (Nat.div_dvd_of_dvd hdvd)
    rw [Nat.div_div_self hdvd hpos.ne'] at h2
    exact (h2.zpow_eq_one_iff_dvd e).1 he

theorem trace_ne_exists (Q : ℕ) (hQ2 : 2 ≤ Q) (hQ0 : (Q : kb) = 0) (d m : ℕ) (hd : 1 ≤ d)
    (hm : 1 ≤ m) :
    ∃ a0 : kb, a0 ^ (Q ^ (d * m)) = a0 ∧ ∑ i ∈ Finset.range m, a0 ^ (Q ^ (d * i)) ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨w, hw⟩ := prim_exists Q hQ2 hQ0 (d * m) (Nat.one_le_iff_ne_zero.2 (by positivity))
  set M := Q ^ (d * m) with hMdef
  have hM2 : 2 ≤ M := le_trans hQ2 (Nat.le_self_pow (by positivity) Q)
  let P : kb[X] := ∑ i ∈ Finset.range m, X ^ (Q ^ (d * i))
  have hP0 : P ≠ 0 := by
    intro h
    have hc := congrArg (fun p : kb[X] => p.coeff 1) h
    simp only [P, finsetSum_coeff, coeff_X_pow, coeff_zero] at hc
    rw [Finset.sum_eq_single 0] at hc
    · simp at hc
    · intro i hi hi0
      have : 1 < Q ^ (d * i) := Nat.one_lt_pow (by positivity) (by omega)
      simp [this.ne]
    · intro h0; simp at h0; omega
  have hdeg : P.natDegree ≤ Q ^ (d * (m - 1)) := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    rw [natDegree_X_pow]
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left d (by simp at hi; omega))
  let A : Finset kb := insert 0 ((Finset.range (M - 1)).image fun j => w ^ j)
  have hAcard : A.card = M := by
    have hinj : Set.InjOn (fun j => w ^ j) (Finset.range (M - 1) : Set ℕ) := by
      intro i hi j hj hij
      exact hw.pow_inj (by simpa using hi) (by simpa using hj) hij
    have h0 : (0 : kb) ∉ (Finset.range (M - 1)).image fun j => w ^ j := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro j _ h
      exact hw.ne_zero (by omega) (pow_eq_zero_iff'.1 h |>.1)
    rw [Finset.card_insert_of_notMem h0, Finset.card_image_of_injOn hinj, Finset.card_range]
    omega
  have hA : A ⊆ P.roots.toFinset := by
    intro a ha
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot.def, eval_finsetSum]
    simp only [eval_pow, eval_X]
    apply hcon
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact zero_pow (by positivity)
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
      have h1 : w ^ (M - 1) = 1 := hw.pow_eq_one
      rw [← pow_mul, show j * M = j * (M - 1) + j by
        have : M = (M - 1) + 1 := by omega
        conv_lhs => rw [this]
        ring, pow_add, pow_mul', h1, one_pow, one_mul]
  have h1 := Finset.card_le_card hA
  have h2 := Multiset.toFinset_card_le P.roots
  have h3 := card_roots' P
  have h4 : Q ^ (d * (m - 1)) < M := by
    rw [hMdef]
    exact Nat.pow_lt_pow_right (by omega) (by
      have : d * (m - 1) + d = d * m := by
        rw [← Nat.mul_succ]; congr 1; omega
      omega)
  omega

end FiniteFieldGeneratorNonzeroTrace
end G
end PadicSections
