import Std

namespace ComputationReview.RootedTours

-- (before, after) represents the word before ++ [distinguished root] ++ after.
def normalized (view : List α × List α) : List α := view.2 ++ view.1

def presentation (tail : List α) (cut : Nat) : List α × List α :=
  (tail.drop cut, tail.take cut)

theorem erase_start (tail : List α) (cut : Nat) :
    normalized (presentation tail cut) = tail := by
  exact List.take_append_drop cut tail

theorem recover_cut (tail : List α) (cut : Nat) (h : cut ≤ tail.length) :
    (presentation tail cut).2.length = cut := by
  simp [presentation, List.length_take, Nat.min_eq_left h]

theorem recover_presentation (view : List α × List α) :
    presentation (normalized view) view.2.length = view := by
  rcases view with ⟨before, after⟩
  simp [presentation, normalized]

theorem start_bijection (tail : List α) :
    ∀ view : List α × List α, normalized view = tail ↔
      ∃ cut : Fin (tail.length + 1), presentation tail cut.val = view ∧
        ∀ other : Fin (tail.length + 1), presentation tail other.val = view → other = cut := by
  intro view
  constructor
  · intro h
    subst tail
    have b : view.2.length < (normalized view).length + 1 := by
      simp only [normalized, List.length_append]
      omega
    refine ⟨⟨view.2.length, b⟩, recover_presentation view, ?_⟩
    intro cut hc
    apply Fin.ext
    have hlen := recover_cut (normalized view) cut.val (by omega)
    rw [hc] at hlen
    exact hlen.symm
  · rintro ⟨cut, h, _⟩
    rw [← h, erase_start]

def freeSum (weight : Nat) : Nat → Nat
  | 0 => weight
  | n+1 => freeSum weight n + freeSum weight n

theorem unused_bits (weight n : Nat) : freeSum weight n = 2^n * weight := by
  induction n with
  | zero => simp [freeSum]
  | succ n ih => simp [freeSum, ih, Nat.pow_succ, Nat.mul_comm (2^n) 2, Nat.add_mul,
                       Nat.two_mul]

end ComputationReview.RootedTours
