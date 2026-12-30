import Gln.GaussianModel.FiniteCovers.Entropy.Shannon

noncomputable section
namespace FiniteCoverTheory.Cost
open Entropy Real
open scoped BigOperators

variable {Ω I J α β : Type} [Fintype Ω] [Fintype I] [Fintype J] {k : Ω → α} {k' : Ω → β} {b b' B δ : ℝ} {R R' : Ω → Ω → Prop}

def Near (k : Ω → α) (b : ℝ) (R : Ω → Ω → Prop) : Prop := ∃ (β : Type) (c : Ω → β), given c k ≤ b ∧ ∀ s s', c s = c s' → R s s'

variable (I J) in
def carry (B : ℝ) : ℝ := Fintype.card I * (Fintype.card J * logb 2 (B + 2))

theorem carry_nonneg (p : 0 ≤ B) : 0 ≤ carry I J B := by
  have := logb_nonneg one_lt_two (by linarith : 1 ≤ B + 2); unfold carry; positivity

theorem given_pi_le_mul {A : Type} {k : Ω → I → A} (h : ∀ i, given (k · i) k' ≤ b) : given k k' ≤ Fintype.card I * b :=
  (given_pi_le k k').trans ((Finset.sum_le_sum fun i _ => h i).trans_eq (by simp))

theorem abs_floor_sub_floor (x y : ℝ) : |(⌊x⌋ : ℝ) - ⌊y⌋| < |x - y| + 1 := by
  rw [abs_lt]; constructor <;>
    linarith [Int.floor_le x, Int.floor_le y, Int.lt_floor_add_one x, Int.lt_floor_add_one y, le_abs_self (x - y), neg_abs_le (x - y)]

namespace Near

theorem of_given (h : given k' k ≤ b) : Near k b fun s s' => k' s = k' s' := ⟨_, k', h, fun _ _ e => e⟩
theorem refl (k : Ω → α) : Near k 0 fun s s' => k s = k s' := of_given (given_self k).le

variable (h : Near k b R)
include h

theorem mono (l : b ≤ b') : Near k b' R := h.imp fun _ => Exists.imp fun _ a => ⟨a.1.trans l, a.2⟩
theorem impl (l : ∀ s s', R s s' → R' s s') : Near k b R' := h.imp fun _ => Exists.imp fun _ a => ⟨a.1, fun _ _ e => l _ _ (a.2 _ _ e)⟩
theorem trans (l : given k k' ≤ b') : Near k' (b + b') R :=
  h.imp fun _ => Exists.imp fun c a => ⟨(given_triangle c k k').trans (add_le_add a.1 l), a.2⟩

theorem and (h' : Near k b' R') : Near k (b + b') fun s s' => R s s' ∧ R' s s' :=
  have ⟨_, c, a, r⟩ := h; have ⟨_, c', a', r'⟩ := h'
  ⟨_, fun s => (c s, c' s), (given_pair_le ..).trans (add_le_add a a'), fun _ _ e => ⟨r _ _ congr($e.1), r' _ _ congr($e.2)⟩⟩

theorem given_le (e : ∀ s s', R s s' → k' s = k' s') : given k' k ≤ b :=
  have ⟨_, c, a, r⟩ := h; le_trans (given_mono (k' := c) (c' := k) (fun _ _ _ x => e _ _ (r _ _ x)) fun _ _ x => x) a

theorem shrink (X : Ω → I → J → ℝ) (p : 0 ≤ B) (d : 0 < δ) (l : ∀ s s', R s s' → ∀ i j, |X s i j - X s' i j| ≤ B * δ) :
    Near k (b + carry I J B) fun s s' => R s s' ∧ ∀ i j, |X s i j - X s' i j| < δ := by
  obtain ⟨_, c, a, r⟩ := h
  have e (x y : ℝ) : |x / δ - y / δ| = |x - y| / δ := by rw [← sub_div, abs_div, abs_of_pos d]
  refine ⟨_, fun s => (fun i j => ⌊X s i j / δ⌋, c s), ?_, fun s s' x => ⟨r _ _ congr($x.2), fun i j => ?_⟩⟩
  · rw [given_pair, add_comm]
    refine add_le_add a (given_pi_le_mul fun i => given_pi_le_mul fun j => ?_)
    rw [show B + 2 = B + 1 + 1 by ring]
    exact given_le_of_abs_sub_le (by linarith) fun s s' x => (abs_floor_sub_floor ..).le.trans (by
      rw [e, add_le_add_iff_right, div_le_iff₀ d]; exact l _ _ (r _ _ congr($x.1)) i j)
  · rw [← div_lt_one d, ← e]; exact Int.abs_sub_lt_one_of_floor_eq_floor congr($x.1 i j)

theorem int (X : Ω → I → J → ℤ) (p : 0 ≤ B) (l : ∀ s s', R s s' → ∀ i j, |(X s i j : ℝ) - X s' i j| ≤ B) :
    Near k (b + carry I J B) fun s s' => R s s' ∧ X s = X s' :=
  (h.shrink (X · · ·) p one_pos (by simpa using l)).impl fun s s' a =>
    ⟨a.1, funext₂ fun i j => sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast a.2 i j))⟩

theorem floor (X : Ω → I → J → ℝ) (p : 0 ≤ B) (l : ∀ s s', R s s' → ∀ i j, |X s i j - X s' i j| + 1 ≤ B) :
    Near k (b + carry I J B) fun s s' => R s s' ∧ ∀ i j, ⌊X s i j⌋ = ⌊X s' i j⌋ :=
  (h.int (⌊X · · ·⌋) p fun _ _ r i j => (abs_floor_sub_floor ..).le.trans (l _ _ r i j)).impl fun _ _ a => ⟨a.1, congrFun₂ a.2⟩

end Near

theorem exists_dither [Nonempty Ω] (X : Ω → ℝ) {Q : ℕ} (q : 0 < Q) (d : 0 < δ) :
    ∃ θ : ℝ, ∀ q ∈ Finset.Icc 1 Q, pr (fun s => ∃ m : ℤ, |q * (X s + θ) - m| ≤ δ) ≤ 12 * Q ^ 2 * δ := by
  classical
  have q1 : (1 : ℝ) ≤ Q := by exact_mod_cast q
  rcases lt_or_ge 1 (6 * Q * δ) with big | small
  · exact ⟨0, fun _ _ => (prob_le_one₃ _).trans (by nlinarith)⟩
  obtain ⟨K, K0, K1, K2⟩ : ∃ K : ℕ, 0 < K ∧ K * (6 * Q * δ) ≤ 1 ∧ 1 < (K + 1) * (6 * Q * δ) :=
    ⟨⌊1 / (6 * Q * δ)⌋₊, Nat.floor_pos.2 ((one_le_div (by positivity)).2 small), (le_div_iff₀ (by positivity)).1 (Nat.floor_le (by positivity)),
      (div_lt_iff₀ (by positivity)).1 (Nat.lt_floor_add_one _)⟩
  have K0' : (1 : ℝ) ≤ K := by exact_mod_cast K0
  let E (i q : ℕ) (s) := ∃ m : ℤ, |q * (X s + 3 * δ * i) - m| ≤ δ
  have one {q} (m : q ∈ Finset.Icc 1 Q) : ∑ i ∈ .range K, pr (E i q) ≤ 1 := by
    simp only [prob_eq_expect₂]; rw [← Finset.expect_sum_comm]
    refine Finset.expect_le Finset.univ_nonempty fun s _ => ?_
    have no {i j} (l : i < j) (k : j < K) : E i q s → E j q s → False := fun ⟨a, x⟩ ⟨b, y⟩ => by
      have l : (i : ℝ) + 1 ≤ j := by exact_mod_cast l
      have k : (j : ℝ) ≤ K := by exact_mod_cast k.le
      have m : (1 : ℝ) ≤ q ∧ (q : ℝ) ≤ Q := by exact_mod_cast Finset.mem_Icc.1 m
      have u : δ * (1 * 1) ≤ δ * (q * (j - i)) := by gcongr <;> linarith
      have v : δ * (q * (j - i)) ≤ δ * (Q * K) := by gcongr δ * (?_ * ?_) <;> linarith [i.cast_nonneg (α := ℝ)]
      rw [abs_le] at x y
      have c : a < b := by exact_mod_cast (by linarith : (a : ℝ) < b)
      have e : b < a + 1 := by exact_mod_cast (by linarith : (b : ℝ) < a + 1)
      omega
    simp only [Finset.sum_boole, Nat.cast_le_one, Finset.card_le_one, Finset.mem_filter, Finset.mem_range]
    exact fun i a j b => le_antisymm (not_lt.1 fun l => no l a.1 b.2 a.2) (not_lt.1 fun l => no l b.1 a.2 b.2)
  obtain ⟨i, _, h⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 K0.ne') (f := fun i => ∑ q ∈ .Icc 1 Q, pr (E i q))
    (g := fun _ => 12 * Q ^ 2 * δ) (by
      rw [Finset.sum_comm]; refine (Finset.sum_le_sum fun _ => one).trans ?_
      have : 1 ≤ 2 * K * (6 * Q * δ) := K2.le.trans (by gcongr; linarith)
      simp; nlinarith)
  exact ⟨_, fun q m => (Finset.single_le_sum (f := fun q => pr (E i q)) (fun _ _ => prob_nonneg₆ _) m).trans h⟩

end FiniteCoverTheory.Cost
