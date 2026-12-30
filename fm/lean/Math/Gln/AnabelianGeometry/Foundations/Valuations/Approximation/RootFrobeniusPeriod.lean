import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem pow_pow_mul_eq_self_of_fixed₂ {R : Type} [Monoid R] (p : ℕ) {y : R} {a : ℕ} (h : y ^ (p ^ a) = y) (t : ℕ) :
    y ^ (p ^ (a * t)) = y := by
  induction t with
  | zero => simp
  | succ t ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, h]

theorem root_pow_pow_mul_factorial_eq_self {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (n D : ℕ)
    (c : Fin (n + 1) → k) (j0 : Fin (n + 1)) (hc0 : c j0 = 1) (hc : ∀ j, c j ^ (p ^ D) = c j)
    (u : k) (hu : ∑ j, c j * u ^ (j : ℕ) = 0) : u ^ (p ^ (D * n.factorial)) = u := by
  classical
  set P : k[X] := ∑ j : Fin (n + 1), C (c j) * X ^ (j : ℕ) with hP
  have hPe : ∀ v : k, P.eval v = ∑ j, c j * v ^ (j : ℕ) := fun v => by
    simp [P, eval_finsetSum]
  have hP0 : P ≠ 0 := by
    intro h
    have h1 : P.coeff j0 = 1 := by
      simp only [P, finsetSum_coeff, coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single j0]
      · simp [hc0]
      · intro b _ hb
        rw [if_neg]
        intro h'
        exact hb (Fin.ext h'.symm)
      · simp
    rw [h, coeff_zero] at h1
    exact zero_ne_one h1
  have hdeg : P.natDegree ≤ n := by
    apply natDegree_sum_le_of_forall_le
    intro j _
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 j.2)
  have hroot : ∀ i : ℕ, u ^ (p ^ (D * i)) ∈ P.roots.toFinset := fun i => by
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot, hPe]
    calc ∑ j, c j * (u ^ (p ^ (D * i))) ^ (j : ℕ)
        = ∑ j, iterateFrobenius k p (D * i) (c j * u ^ (j : ℕ)) :=
          Finset.sum_congr rfl fun j _ => by
            rw [map_mul, map_pow, iterateFrobenius_def, iterateFrobenius_def, pow_pow_mul_eq_self_of_fixed₂ p (hc j) i]
      _ = iterateFrobenius k p (D * i) (∑ j, c j * u ^ (j : ℕ)) := (map_sum _ _ _).symm
      _ = 0 := by rw [hu, map_zero]
  have hcard : P.roots.toFinset.card < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Nat.lt_succ_of_le ((Multiset.toFinset_card_le _).trans ((card_roots' P).trans hdeg))
  obtain ⟨i, -, i', -, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := fun i : Fin (n + 1) => u ^ (p ^ (D * (i : ℕ)))) (fun i _ => hroot i)
  have key : ∀ a b : ℕ, a < b → b ≤ n → u ^ (p ^ (D * a)) = u ^ (p ^ (D * b)) →
      u ^ (p ^ (D * n.factorial)) = u := by
    intro a b hab hbn h
    have e1 : u ^ (p ^ (D * b)) = (u ^ (p ^ (D * (b - a)))) ^ (p ^ (D * a)) := by
      rw [← pow_mul, ← pow_add, ← mul_add, Nat.sub_add_cancel hab.le]
    rw [e1] at h
    have h2 : u = u ^ (p ^ (D * (b - a))) := by
      have := (iterateFrobenius_inj k p (D * a))
      apply this
      simp only [iterateFrobenius_def]
      exact h
    obtain ⟨t, ht⟩ := Nat.dvd_factorial (by omega : 0 < b - a) (by omega : b - a ≤ n)
    rw [ht, ← mul_assoc]
    exact pow_pow_mul_eq_self_of_fixed₂ p h2.symm t
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h) : (i : ℕ) ≠ i') with h | h
  · exact key i i' h (Nat.lt_succ_iff.1 i'.2) heq
  · exact key i' i h (Nat.lt_succ_iff.1 i.2) heq.symm

end G
end PadicSections
