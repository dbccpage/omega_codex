import Mathlib

namespace FormsAsCovers.Summit.Far.Wild

open Finset Filter

variable {L : Type*} [Lattice L] [BoundedOrder L] {dim f : L → ℝ} {u ε : ℝ} (U : ℕ → L)

def covered : ℕ → ℕ → L
  | _, 0 => ⊤
  | 0, _ + 1 => ⊥
  | n + 1, k + 1 => covered n (k + 1) ⊔ covered n k ⊓ U n

theorem covered_le : ∀ n k, covered U n (k + 1) ≤ covered U n k
  | _, 0 => by simp [covered]
  | 0, _ + 1 => bot_le
  | n + 1, k + 1 => sup_le_sup (covered_le ..) (inf_le_inf_right _ (covered_le ..))

variable {U}

theorem sum_covered (pos : 0 ≤ f) (zero : f ⊥ = 0) (sub : ∀ a b, f (a ⊔ b) + f (a ⊓ b) ≤ f a + f b) (n m) :
    ∑ k ∈ range m, f (covered U n (k + 1)) ≤ ∑ j ∈ range n, f (U j) := by
  induction n with
  | zero => simp [covered, zero]
  | succ n i =>
    have := sum_le_sum (s := range m) fun k _ => sub (covered U n (k + 1)) (covered U n k ⊓ U n)
    have e := sum_range_sub (fun k => f (covered U n k ⊓ U n)) m
    simp only [← inf_assoc, inf_eq_left.2 (covered_le U n _), sum_add_distrib, sum_sub_distrib, covered, top_inf_eq, sum_range_succ] at this e ⊢
    linarith [show 0 ≤ f _ from pos (covered U n m ⊓ U n)]

theorem eventually_large {P : ℕ → L → Prop} (mod : ∀ a b, dim (a ⊔ b) + dim (a ⊓ b) = dim a + dim b) (ends : dim ⊥ = 0 ∧ dim ⊤ = 1)
    (pos : 0 ≤ f) (zero : f ⊥ = 0) (sub : ∀ a b, f (a ⊔ b) + f (a ⊓ b) ≤ f a + f b) (lip : ∀ a, f ⊤ - f a ≤ 1 - dim a)
    (made : ∀ n k, P n (covered U n k)) (mem : u ∈ Set.Icc 0 1) (indep : ∀ n a, P n a → dim (a ⊓ U n) = u * dim a) (p : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, n * (u * f ⊤ - ε) ≤ ∑ j ∈ range n, f (U j) := by
  have key (n k : ℕ) (c x : ℝ) (c0 : 0 ≤ c) (l : k + c ≤ x) : c ^ 2 * (1 - dim (covered U n k)) ≤ (x - n * u) ^ 2 + n := by
    induction n generalizing k x with
    | zero => cases k <;> simp [covered, ends, sq_nonneg]; gcongr; exact (le_add_of_nonneg_left (by positivity)).trans l
    | succ n i =>
      obtain _ | k := k
      · simp only [covered, ends, sub_self, mul_zero]; positivity
      have e := mod (covered U n (k + 1)) (covered U n k ⊓ U n)
      rw [← inf_assoc, inf_eq_left.2 (covered_le ..), indep _ _ (made ..), indep _ _ (made ..)] at e
      rw [covered, eq_sub_of_add_eq e]
      have a := mul_le_mul_of_nonneg_left (i _ x l) (sub_nonneg.2 mem.2)
      push_cast at l ⊢
      linarith [mul_le_mul_of_nonneg_left (i k (x - 1) (by linarith)) mem.1, mem.2, sq_nonneg u]
  have one : f ⊤ ≤ 1 := by simpa [zero, ends] using lip ⊥
  have top : 0 ≤ f ⊤ := pos _
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * (1 + 4 / ε ^ 2) / ε), eventually_gt_atTop 0] with n big n0
  obtain lt | le := lt_or_ge u (ε / 2)
  · exact (mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg (by nlinarith)).trans (sum_nonneg fun _ _ => pos _)
  have fl := Nat.floor_le (mul_nonneg n.cast_nonneg (sub_nonneg.2 le))
  have up := Nat.lt_floor_add_one (n * (u - ε / 2))
  generalize ⌊n * (u - ε / 2)⌋₊ = m at fl up
  refine le_trans ?_ ((card_nsmul_le_sum _ _ (f ⊤ - 4 / ε ^ 2 / n) fun k o => ?_).trans (sum_covered pos zero sub n m))
  · have : m * (4 / ε ^ 2 / n) ≤ 4 / ε ^ 2 := by grw [fl, show u - ε / 2 ≤ 1 by linarith [mem.2]]; exact le_of_eq (by field)
    rw [card_range, nsmul_eq_mul]
    nlinarith [(div_le_iff₀ p).1 big, mul_le_mul_of_nonneg_right up.le top, mul_le_mul_of_nonneg_left one (show 0 ≤ n * ε by positivity)]
  · have l := key n (k + 1) (n * ε / 2) (n * u) (by positivity) (by linarith [show ((k + 1 : ℕ) : ℝ) ≤ m from mod_cast mem_range.1 o])
    exact sub_le_comm.1 ((lip _).trans (((le_div_iff₀' (by positivity)).2 l).trans_eq (by field)))

theorem exists_large {P : ℕ → L → Prop} (mod : ∀ a b, dim (a ⊔ b) + dim (a ⊓ b) = dim a + dim b) (ends : dim ⊥ = 0 ∧ dim ⊤ = 1)
    (pos : 0 ≤ f) (zero : f ⊥ = 0) (sub : ∀ a b, f (a ⊔ b) + f (a ⊓ b) ≤ f a + f b) (lip : ∀ a, f ⊤ - f a ≤ 1 - dim a)
    (made : ∀ n k, P n (covered U n k)) (mem : u ∈ Set.Icc 0 1) (indep : ∀ n a, P n a → dim (a ⊓ U n) = u * dim a) (p : 0 < ε) : ∃ n, u * f ⊤ - ε ≤ f (U n) := by
  obtain ⟨n, l, o⟩ := ((eventually_large mod ends pos zero sub lip made mem indep p).and (eventually_ne_atTop 0)).exists
  exact (exists_le_of_sum_le (nonempty_range_iff.2 o) (by rwa [sum_const, card_range, nsmul_eq_mul])).imp fun _ => And.right

end FormsAsCovers.Summit.Far.Wild
