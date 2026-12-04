import BookedPhase.AQEval

/-!
# Booked-phase Round 2: comparisons, stated as theorems or counterexamples

Core Lean only. Coordinate-prefix booking, syntactic check `bookedAQ`, exact sum `amp`.
No novelty is claimed.
-/

namespace BookedPhase.Compare
open BookedPhase.Kernel BookedPhase.AQEval

/-! ## 1. Cubic monomial hitting set -/

theorem monoAQ_even_short (c : Nat) (l : List Nat) (hc : c % 2 = 0) (hl : l.length ≤ 2) :
    monoAQ (c, l) = true := by
  match l, hl with
  | [], _ => rfl
  | [_], _ => rfl
  | [i, j], _ =>
    show (i == j || c % 2 == 0) = true
    rw [hc]; cases (i == j) <;> rfl

theorem monoAQ_short (c : Nat) (l : List Nat) (hl : l.length ≤ 1) : monoAQ (c, l) = true := by
  match l, hl with
  | [], _ => rfl
  | [_], _ => rfl

theorem booked_hits (k : Nat) (P : Pres) (hc : bookedAQ k P = true) (t : Nat × List Nat)
    (ht : t ∈ P.phase) (h4 : t.1 % 4 ≠ 0) : ((t.2.filter (isFree k)).map (· - k)).length ≤ 2 := by
  simp only [bookedAQ, List.all_eq_true] at hc
  have h := hc t ht
  generalize (t.2.filter (isFree k)).map (· - k) = l at h ⊢
  match l, h with
  | [], _ => simp
  | [_], _ => simp
  | [_, _], _ => simp
  | _ :: _ :: _ :: _, h =>
    simp only [monoAQ] at h
    exact absurd (by simpa using h) h4

def cczClass (P : Pres) : Prop :=
  ∀ t, t ∈ P.phase →
    t.2.length ≤ 1 ∨ (t.2.length = 2 ∧ t.1 % 2 = 0) ∨ (t.2.length = 3 ∧ t.1 % 4 = 2)

theorem filter_short_of_hit (k : Nat) (l : List Nat) (h : ∃ i, i ∈ l ∧ i < k) :
    (l.filter (isFree k)).length < l.length := by
  obtain ⟨i, hi, hk⟩ := h
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨i, hi, by simp [isFree, hk]⟩

theorem hit_of_filter_short (k : Nat) (l : List Nat) (h : (l.filter (isFree k)).length < l.length) :
    ∃ i, i ∈ l ∧ i < k := by
  obtain ⟨i, hi, hf⟩ := List.length_filter_lt_length_iff_exists.mp h
  exact ⟨i, hi, by simpa [isFree] using hf⟩

/-- BOOKING = CUBIC HITTING SET on the Clifford+CCZ class (coordinate prefix). -/
theorem ccz_class_iff (k : Nat) (P : Pres) (hP : cczClass P) :
    bookedAQ k P = true ↔ ∀ t, t ∈ P.phase → t.2.length = 3 → ∃ i, i ∈ t.2 ∧ i < k := by
  constructor
  · intro hc t ht h3
    have hs := booked_hits k P hc t ht
    rcases hP t ht with h | ⟨h, _⟩ | ⟨_, h2⟩
    · omega
    · omega
    · have := hs (by omega)
      rw [List.length_map] at this
      exact hit_of_filter_short k t.2 (by omega)
  · intro hh
    simp only [bookedAQ, List.all_eq_true]
    intro t ht
    have hle := List.length_filter_le (isFree k) t.2
    rcases hP t ht with h | ⟨h, hc⟩ | ⟨h3, h2⟩
    · exact monoAQ_short _ _ (by rw [List.length_map]; omega)
    · exact monoAQ_even_short _ _ hc (by rw [List.length_map]; omega)
    · have := filter_short_of_hit k t.2 (hh t ht h3)
      exact monoAQ_even_short _ _ (by omega) (by rw [List.length_map]; omega)

def quartic : Pres := ⟨4, [], [(2, [0, 1, 2, 3])]⟩
theorem quartic_hit_not_enough : bookedAQ 1 quartic = false ∧ bookedAQ 2 quartic = true := by decide
theorem cs_needs_booking : bookedAQ 0 cs = false ∧ bookedAQ 1 cs = true := by decide
theorem zero_cubic_needs_no_hit : bookedAQ 0 ⟨3, [], [(4, [0, 1, 2])]⟩ = true := by decide

/-! ## 2. Stabilizer-type decompositions: `2^k` is an upper bound, not tight -/

def twoCCZ : Pres := ⟨6, [], [(2, [0, 2, 3]), (2, [1, 4, 5])]⟩

theorem twoCCZ_amp : amp twoCCZ = (36, 0) := by decide
theorem twoCCZ_booking : bookedAQ 2 twoCCZ = true ∧ bookedAQ 1 twoCCZ = false := by decide
theorem twoCCZ_four : (calls 2 4 twoCCZ).length = 4 := by decide
theorem twoCCZ_two_AQ :
    isAQ ⟨5, [], []⟩ = true ∧ isAQ ⟨2, [], []⟩ = true ∧
    gadd (amp ⟨5, [], []⟩) (amp ⟨2, [], []⟩) = amp twoCCZ := by decide

/-! ## 3. Width parameters -/

theorem czGraph_isAQ (P : Pres) (h : ∀ t, t ∈ P.phase → t.1 = 2 ∧ t.2.length = 2) :
    isAQ P = true := by
  simp only [isAQ, List.all_eq_true]
  intro t ht
  obtain ⟨h1, h2⟩ := h t ht
  obtain ⟨c, l⟩ := t
  simp only at h1 h2
  subst h1
  exact monoAQ_even_short 2 l rfl (by omega)

def k4 : Pres := ⟨4, [], [(2, [0, 1]), (2, [0, 2]), (2, [0, 3]), (2, [1, 2]), (2, [1, 3]), (2, [2, 3])]⟩
theorem k4_k0 : isAQ k4 = true ∧ aqE k4 = amp k4 := ⟨by decide, aqE_exact k4 (by decide)⟩

/-! ## 4. Support is invisible to the syntactic certificate -/

def cczEq : Pres := ⟨3, [([0, 1], false), ([1, 2], false)], [(2, [0, 1, 2])]⟩
def cczEqLinear : Pres := ⟨3, [([0, 1], false), ([1, 2], false)], [(2, [0])]⟩
theorem cczEq_support_blind :
    bookedAQ 0 cczEq = false ∧ isAQ cczEqLinear = true ∧ amp cczEq = amp cczEqLinear ∧
    amp cczEq = (0, 0) := by decide

end BookedPhase.Compare
