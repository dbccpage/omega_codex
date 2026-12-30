import Mathlib

namespace PadicSections
namespace G
namespace CyclicPositionMatching

theorem find_eq {α : Type} (p : α → Bool) (R : α → α → Prop)
    (hR : ∀ a b, R a b → p a = true → p b = true → False) :
    ∀ (l : List α), l.Pairwise R → ∀ e ∈ l, p e = true → l.find? p = some e := by
  intro l
  induction l with
  | nil => intro _ e he; simp at he
  | cons a l ih =>
    intro hl e he hpe
    rw [List.pairwise_cons] at hl
    by_cases hea : e = a
    · subst hea; simp [hpe]
    · have he' : e ∈ l := by
        rcases List.mem_cons.mp he with h | h
        · exact absurd h hea
        · exact h
      by_cases hpa : p a = true
      · exact (hR a e (hl.1 e he') hpa hpe).elim
      · rw [List.find?_cons_of_neg (by simpa using hpa)]
        exact ih hl.2 e he' hpe

theorem flatMap_get {α : Type} : ∀ (J : ℕ) (g : Fin J → List α) (j : Fin J) (y : ℕ),
    y < (g j).length →
    ((List.finRange J).flatMap g)[(∑ j' : Fin J, if j' < j then (g j').length else 0) + y]? =
      (g j)[y]? := by
  intro J
  induction J with
  | zero => intro g j; exact j.elim0
  | succ J ih =>
    intro g j y hy
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    cases j using Fin.cases with
    | zero =>
      have hy0 := hy
      simp only [Fin.sum_univ_succ]
      simp only [lt_self_iff_false, if_false, Fin.succ_ne_zero]
      have : ∀ i : Fin J, ¬ (Fin.succ i < (0 : Fin (J + 1))) := fun i => by simp [Fin.not_lt_zero]
      simp only [this, if_false, Finset.sum_const_zero, zero_add]
      rw [List.getElem?_append_left hy0]
    | succ j' =>
      have hy' := hy
      simp only [Fin.sum_univ_succ, Fin.succ_pos, if_true, Fin.succ_lt_succ_iff]
      rw [add_assoc, List.getElem?_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left]
      exact ih (fun i => g i.succ) j' y hy'

theorem getElem_opt_flatten_replicate_mul_add {α : Type} (l : List α) : ∀ (N c x : ℕ), c < N → x < l.length →
    ((List.replicate N l).flatten)[c * l.length + x]? = l[x]? := by
  intro N
  induction N with
  | zero => intro c x hc; omega
  | succ N ih =>
    intro c x hc hx
    rw [List.replicate_succ, List.flatten_cons]
    rcases c with _ | c
    · simp only [zero_mul, zero_add]; rw [List.getElem?_append_left hx]
    · rw [List.getElem?_append_right (by nlinarith)]
      have : (c + 1) * l.length + x - l.length = c * l.length + x := by
        rw [add_mul, one_mul]; omega
      rw [this]; exact ih c x (by omega) hx

theorem match_mem (n st len y : ℕ) (hn : 0 < n) (h : (y % n + n - st % n) % n < len) :
    ∃ x, x < len ∧ (st + x) % n = y % n := by
  refine ⟨(y % n + n - st % n) % n, h, ?_⟩
  have h1 : st + (y % n + n - st % n) % n ≡ st % n + (y % n + n - st % n) [MOD n] :=
    Nat.ModEq.add (Nat.mod_modEq st n).symm (Nat.mod_modEq _ n)
  have h2 : st % n + (y % n + n - st % n) = y % n + n := by
    have := Nat.mod_lt st hn; omega
  rw [h2] at h1
  unfold Nat.ModEq at h1
  rw [h1, Nat.add_mod_right, Nat.mod_mod]

theorem mem_match (n st len x : ℕ) (hn : 0 < n) (hl : len ≤ n) (hx : x < len) :
    ((st + x) % n % n + n - st % n) % n = x := by
  rw [Nat.mod_mod]
  have hs := Nat.mod_lt st hn
  have h1 : ((st + x) % n + n - st % n) + st % n = (st + x) % n + n := by omega
  have h2 : (st + x) % n + n ≡ x + st % n [MOD n] := by
    show ((st + x) % n + n) % n = (x + st % n) % n
    rw [Nat.add_mod_right, Nat.mod_mod, Nat.add_mod_mod, add_comm x]
  rw [← h1] at h2
  have h3 := Nat.ModEq.add_right_cancel' (st % n) h2
  unfold Nat.ModEq at h3
  rw [h3, Nat.mod_eq_of_lt (by omega)]

end CyclicPositionMatching
end G
end PadicSections

