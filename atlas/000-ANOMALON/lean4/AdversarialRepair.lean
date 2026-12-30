import Mathlib

set_option autoImplicit false

universe u v w

namespace AdversarialRepair

/-- Finite branching is encoded by a `Finset` of possible successors. -/
structure Arena (X : Type u) (A : Type v) where
  enabled : X → A → Prop
  outcomes : X → A → Finset X
  enabled_nonempty : ∀ x a, enabled x a → (outcomes x a).Nonempty
  safe : Set X
  target : Set X
  target_subset : target ⊆ safe

abbrev Controller (X : Type u) (A : Type v) := List X → X → Option A

/-- Finitely many individually bounded properties have a common bound. -/
theorem finite_uniform_bound {X : Type u} {q : ℕ → X → Prop}
    (mono : ∀ {m n : ℕ}, m ≤ n → ∀ x, q m x → q n x)
    (s : Finset X) (h : ∀ x ∈ s, ∃ n, q n x) :
    ∃ n, ∀ x ∈ s, q n x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
      obtain ⟨m, hm⟩ := h a (Finset.mem_insert_self a s)
      obtain ⟨n, hn⟩ := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
      refine ⟨max m n, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with hxa | hxs
      · subst x
        exact mono (Nat.le_max_left m n) a hm
      · exact mono (Nat.le_max_right m n) x (hn x hxs)

namespace Arena

variable {X : Type u} {A : Type v} (g : Arena X A)

def Good (x : X) (a : A) (s : Set X) : Prop :=
  g.enabled x a ∧ (g.outcomes x a).Nonempty ∧
    ∀ y ∈ g.outcomes x a, y ∈ s

def cpre (s : Set X) : Set X :=
  {x | x ∈ g.safe ∧ ∃ a, g.Good x a s}

def reachOp (s : Set X) : Set X := g.target ∪ g.cpre s

def win : ℕ → Set X
  | 0 => g.target
  | n + 1 => win n ∪ g.cpre (win n)

def winning : Set X := {x | ∃ n, x ∈ g.win n}

def losingRegion : Set X := {x | x ∈ g.safe ∧ x ∉ g.winning}

theorem cpre_mono {s t : Set X} (hst : s ⊆ t) : g.cpre s ⊆ g.cpre t := by
  intro x hx
  change x ∈ g.safe ∧ ∃ a, g.Good x a s at hx
  change x ∈ g.safe ∧ ∃ a, g.Good x a t
  rcases hx with ⟨hp, a, he, hn, hall⟩
  exact ⟨hp, a, he, hn, fun y hy => hst (hall y hy)⟩

theorem reachOp_mono {s t : Set X} (hst : s ⊆ t) :
    g.reachOp s ⊆ g.reachOp t := by
  intro x hx
  change x ∈ g.target ∨ x ∈ g.cpre s at hx
  change x ∈ g.target ∨ x ∈ g.cpre t
  rcases hx with ht | hc
  · exact Or.inl ht
  · exact Or.inr (g.cpre_mono hst hc)

theorem win_succ_subset_from (n : ℕ) : g.win n ⊆ g.win (n + 1) := by
  intro x hx
  change x ∈ g.win n ∨ x ∈ g.cpre (g.win n)
  exact Or.inl hx

theorem win_mono {m n : ℕ} (hmn : m ≤ n) : g.win m ⊆ g.win n := by
  induction n with
  | zero =>
      have hm : m = 0 := by omega
      subst m
      exact Set.Subset.rfl
  | succ n ih =>
      by_cases hm : m ≤ n
      · exact (ih hm).trans (g.win_succ_subset_from n)
      · have heq : m = n + 1 := by omega
        subst m
        exact Set.Subset.rfl

theorem win_monotone : Monotone g.win := by
  intro m n hmn
  exact g.win_mono hmn

theorem target_subset_win (n : ℕ) : g.target ⊆ g.win n := by
  exact g.win_mono (Nat.zero_le n)

theorem win_succ_subset_safe (n : ℕ) : g.win n ⊆ g.safe := by
  induction n with
  | zero => exact g.target_subset
  | succ n ih =>
      intro x hx
      change x ∈ g.win n ∨ x ∈ g.cpre (g.win n) at hx
      rcases hx with hw | hc
      · exact ih hw
      · change x ∈ g.safe ∧ ∃ a, g.Good x a (g.win n) at hc
        exact hc.1

theorem win_subset_winning (n : ℕ) : g.win n ⊆ g.winning := by
  intro x hx
  exact ⟨n, hx⟩

theorem winning_subset_safe : g.winning ⊆ g.safe := by
  rintro x ⟨n, hn⟩
  exact g.win_succ_subset_safe n hn

theorem win_subset_reachOp_current (n : ℕ) :
    g.win n ⊆ g.reachOp (g.win n) := by
  induction n with
  | zero =>
      intro x hx
      exact Or.inl hx
  | succ n ih =>
      intro x hx
      change x ∈ g.win n ∨ x ∈ g.cpre (g.win n) at hx
      rcases hx with hw | hc
      · have hreach := ih hw
        change x ∈ g.target ∨ x ∈ g.cpre (g.win n) at hreach
        rcases hreach with ht | hcprev
        · exact Or.inl ht
        · exact Or.inr (g.cpre_mono (g.win_succ_subset_from n) hcprev)
      · exact Or.inr (g.cpre_mono (g.win_succ_subset_from n) hc)

theorem win_succ_eq_reachOp (n : ℕ) :
    g.win (n + 1) = g.reachOp (g.win n) := by
  ext x
  constructor
  · intro hx
    change x ∈ g.win n ∨ x ∈ g.cpre (g.win n) at hx
    rcases hx with hw | hc
    · exact g.win_subset_reachOp_current n hw
    · exact Or.inr hc
  · intro hx
    change x ∈ g.target ∨ x ∈ g.cpre (g.win n) at hx
    rcases hx with ht | hc
    · exact Or.inl (g.target_subset_win n ht)
    · exact Or.inr hc

theorem win_subset_of_prefixed {s : Set X} (hs : g.reachOp s ⊆ s) (n : ℕ) :
    g.win n ⊆ s := by
  induction n with
  | zero =>
      intro x hx
      exact hs (Or.inl hx)
  | succ n ih =>
      rw [g.win_succ_eq_reachOp n]
      exact (g.reachOp_mono ih).trans hs

theorem winning_subset_of_prefixed {s : Set X} (hs : g.reachOp s ⊆ s) :
    g.winning ⊆ s := by
  rintro x ⟨n, hn⟩
  exact g.win_subset_of_prefixed hs n hn

theorem winning_fixed : g.reachOp g.winning = g.winning := by
  apply Set.Subset.antisymm
  · intro x hx
    change x ∈ g.target ∨ x ∈ g.cpre g.winning at hx
    rcases hx with ht | hc
    · exact ⟨0, ht⟩
    · change x ∈ g.safe ∧ ∃ a, g.Good x a g.winning at hc
      rcases hc with ⟨hp, a, he, hn, hall⟩
      obtain ⟨n, hbound⟩ := finite_uniform_bound
        (q := fun n y => y ∈ g.win n)
        (by
          intro m k hmk y hy
          exact g.win_mono hmk hy)
        (g.outcomes x a)
        (by
          intro y hy
          exact hall y hy)
      exact ⟨n + 1, Or.inr ⟨hp, a, he, hn, hbound⟩⟩
  · intro x hx
    rcases hx with ⟨n, hn⟩
    cases n with
    | zero => exact Or.inl hn
    | succ n =>
        rw [g.win_succ_eq_reachOp n] at hn
        exact g.reachOp_mono (g.win_subset_winning n) hn

theorem winning_is_least_fixed_point :
    g.reachOp g.winning = g.winning ∧
      ∀ s : Set X, g.reachOp s = s → g.winning ⊆ s := by
  refine ⟨g.winning_fixed, ?_⟩
  intro s hs
  apply g.winning_subset_of_prefixed
  exact hs.subset

theorem exists_stable_layer [Fintype X] [Fintype A] :
    ∃ n, g.win (n + 1) = g.win n := by
  classical
  let relevant : Finset X := Finset.univ.filter (fun x => x ∈ g.winning)
  obtain ⟨n, hbound⟩ := finite_uniform_bound
    (q := fun n x => x ∈ g.win n)
    (by
      intro m k hmk x hx
      exact g.win_mono hmk hx)
    relevant
    (by
      intro x hx
      change x ∈ Finset.univ.filter (fun y => y ∈ g.winning) at hx
      have hxw : x ∈ g.winning := (Finset.mem_filter.mp hx).2
      rcases hxw with ⟨k, hk⟩
      exact ⟨k, hk⟩)
  have hcover : g.winning ⊆ g.win n := by
    intro x hx
    have hxrel : x ∈ relevant := by
      change x ∈ Finset.univ.filter (fun y => y ∈ g.winning)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    exact hbound x hxrel
  have heq : g.win n = g.winning := by
    apply Set.Subset.antisymm
    · exact g.win_subset_winning n
    · exact hcover
  refine ⟨n, ?_⟩
  calc
    g.win (n + 1) = g.reachOp (g.win n) := g.win_succ_eq_reachOp n
    _ = g.reachOp g.winning := congrArg g.reachOp heq
    _ = g.winning := g.winning_fixed
    _ = g.win n := heq.symm

theorem stable_layer_eq_winning {k : ℕ}
    (hk : g.win (k + 1) = g.win k) : g.win k = g.winning := by
  have hpref : g.reachOp (g.win k) ⊆ g.win k := by
    rw [← g.win_succ_eq_reachOp k, hk]
  apply Set.Subset.antisymm
  · exact g.win_subset_winning k
  · exact g.winning_subset_of_prefixed hpref

theorem stable_layer_is_least_fixed_point {k : ℕ}
    (hk : g.win (k + 1) = g.win k) :
    g.reachOp (g.win k) = g.win k ∧
      ∀ s : Set X, g.reachOp s = s → g.win k ⊆ s := by
  constructor
  · rw [g.stable_layer_eq_winning hk]
    exact g.winning_fixed
  · intro s hs
    rw [g.stable_layer_eq_winning hk]
    exact g.winning_is_least_fixed_point.2 s hs

theorem finite_stable_value_is_least_fixed_point [Fintype X] [Fintype A] :
    ∃ n, g.win (n + 1) = g.win n ∧
      g.reachOp (g.win n) = g.win n ∧
      ∀ s : Set X, g.reachOp s = s → g.win n ⊆ s := by
  obtain ⟨n, hn⟩ := g.exists_stable_layer
  exact ⟨n, hn, g.stable_layer_is_least_fixed_point hn⟩

/-- A history-dependent controller and universal environment guarantee, bounded by n. -/
def GuaranteesWithin (g : Arena X A) (σ : Controller X A) :
    ℕ → List X → X → Prop
  | 0, _, x => x ∈ g.target
  | n + 1, h, x =>
      x ∈ g.target ∨
        (x ∈ g.safe ∧ ∃ a, σ h x = some a ∧ g.enabled x a ∧
          ∀ y ∈ g.outcomes x a,
            GuaranteesWithin g σ n (x :: h) y)

theorem guaranteesWithin_safe (σ : Controller X A) (n : ℕ) :
    ∀ h x, g.GuaranteesWithin σ n h x → x ∈ g.safe := by
  induction n with
  | zero =>
      intro h x hx
      exact g.target_subset hx
  | succ n ih =>
      intro h x hx
      rcases hx with ht | ⟨hp, a, ha, he, hall⟩
      · exact g.target_subset ht
      · exact hp

theorem win_of_guaranteesWithin (σ : Controller X A) (n : ℕ) :
    ∀ h x, g.GuaranteesWithin σ n h x → x ∈ g.win n := by
  induction n with
  | zero =>
      intro h x hx
      exact hx
  | succ n ih =>
      intro h x hx
      rw [g.win_succ_eq_reachOp n]
      rcases hx with ht | ⟨hp, a, ha, he, hall⟩
      · exact Or.inl ht
      · exact Or.inr ⟨hp, a, he, g.enabled_nonempty x a he,
          fun y hy => ih (x :: h) y (hall y hy)⟩

/-- The rank is the first layer containing a winning state. -/
noncomputable def rank (x : X) : ℕ := by
  classical
  exact if h : ∃ n, x ∈ g.win n then Nat.find h else 0

theorem mem_win_rank {x : X} (hx : x ∈ g.winning) :
    x ∈ g.win (g.rank x) := by
  classical
  change ∃ n, x ∈ g.win n at hx
  unfold rank
  rw [dif_pos hx]
  exact Nat.find_spec hx

theorem rank_le_of_mem_win {x : X} {n : ℕ} (hx : x ∈ g.win n) :
    g.rank x ≤ n := by
  classical
  have hw : ∃ m, x ∈ g.win m := ⟨n, hx⟩
  unfold rank
  rw [dif_pos hw]
  exact Nat.find_min' hw hx

theorem mem_win_iff_rank {x : X} {n : ℕ} :
    x ∈ g.win n ↔ x ∈ g.winning ∧ g.rank x ≤ n := by
  constructor
  · intro hx
    exact ⟨⟨n, hx⟩, g.rank_le_of_mem_win hx⟩
  · rintro ⟨hx, hn⟩
    exact g.win_mono hn (g.mem_win_rank hx)

theorem rank_zero_iff_target {x : X} (hx : x ∈ g.winning) :
    g.rank x = 0 ↔ x ∈ g.target := by
  constructor
  · intro hr
    have hzero : x ∈ g.win 0 := by
      simpa [hr] using g.mem_win_rank hx
    exact hzero
  · intro ht
    have hle : g.rank x ≤ 0 := g.rank_le_of_mem_win ht
    omega

theorem exists_rank_decreasing_action {x : X} (hx : x ∈ g.winning)
    (ht : x ∉ g.target) :
    ∃ a, g.Good x a {y | y ∈ g.winning ∧ g.rank y < g.rank x} := by
  have hmin := g.mem_win_rank hx
  cases hr : g.rank x with
  | zero =>
      have htarget : x ∈ g.target := by
        rw [hr] at hmin
        exact hmin
      exact (ht htarget).elim
  | succ k =>
      have hcurrent : x ∈ g.win (k + 1) := by simpa [hr] using hmin
      rw [g.win_succ_eq_reachOp k] at hcurrent
      rcases hcurrent with htarget | hc
      · exact (ht htarget).elim
      · change x ∈ g.safe ∧ ∃ a, g.Good x a (g.win k) at hc
        rcases hc with ⟨hp, a, he, hn, hall⟩
        refine ⟨a, he, hn, ?_⟩
        intro y hy
        have hyk : y ∈ g.win k := hall y hy
        refine ⟨⟨k, hyk⟩, ?_⟩
        exact Nat.lt_succ_of_le (g.rank_le_of_mem_win hyk)

noncomputable def memoryless (x : X) : Option A := by
  classical
  exact if h : x ∈ g.winning ∧ x ∉ g.target then
    some (Classical.choose (g.exists_rank_decreasing_action h.1 h.2))
  else none

theorem memoryless_decreases {x : X} (hx : x ∈ g.winning)
    (ht : x ∉ g.target) :
    ∃ a, g.memoryless x = some a ∧
      g.Good x a {y | y ∈ g.winning ∧ g.rank y < g.rank x} := by
  classical
  let h : x ∈ g.winning ∧ x ∉ g.target := ⟨hx, ht⟩
  refine ⟨Classical.choose (g.exists_rank_decreasing_action h.1 h.2), ?_, ?_⟩
  · simp [memoryless, h]
  · exact Classical.choose_spec (g.exists_rank_decreasing_action h.1 h.2)

theorem memoryless_guarantees (n : ℕ) : ∀ h x,
    x ∈ g.win n →
      g.GuaranteesWithin (fun _ => g.memoryless) n h x := by
  induction n with
  | zero =>
      intro h x hx
      exact hx
  | succ n ih =>
      intro h x hx
      classical
      by_cases ht : x ∈ g.target
      · exact Or.inl ht
      · obtain ⟨a, ha, he, hn, hall⟩ :=
          g.memoryless_decreases (x := x) (⟨n + 1, hx⟩) ht
        refine Or.inr ⟨g.win_succ_subset_safe (n + 1) hx, a, ha, he, ?_⟩
        intro y hy
        obtain ⟨hyw, hlt⟩ := hall y hy
        have hle : g.rank y ≤ n := by
          have hxrank := g.rank_le_of_mem_win hx
          omega
        exact ih (x :: h) y (g.mem_win_iff_rank.mpr ⟨hyw, hle⟩)

theorem memoryless_wins_from_winning {x : X} (hx : x ∈ g.winning) :
    g.GuaranteesWithin (fun _ => g.memoryless) (g.rank x) [] x := by
  exact g.memoryless_guarantees (g.rank x) [] x (g.mem_win_rank hx)

theorem win_iff_strategy_within (n : ℕ) (h : List X) (x : X) :
    x ∈ g.win n ↔ ∃ σ : Controller X A, g.GuaranteesWithin σ n h x := by
  constructor
  · intro hx
    exact ⟨fun _ => g.memoryless, g.memoryless_guarantees n h x hx⟩
  · rintro ⟨σ, hs⟩
    exact g.win_of_guaranteesWithin σ n h x hs

theorem winning_iff_bounded_strategy (h : List X) (x : X) :
    x ∈ g.winning ↔
      ∃ σ : Controller X A, ∃ n, g.GuaranteesWithin σ n h x := by
  constructor
  · rintro ⟨n, hx⟩
    exact ⟨fun _ => g.memoryless, n, g.memoryless_guarantees n h x hx⟩
  · rintro ⟨σ, n, hs⟩
    exact ⟨n, g.win_of_guaranteesWithin σ n h x hs⟩

end Arena

/-- A trap certificate: every controller action admits an outcome either outside
safety or still inside the certified region. -/
structure IsObstructionRegion {X : Type u} {A : Type v}
    (g : Arena X A) (r : Set X) : Prop where
  subset_safe : r ⊆ g.safe
  avoids_target : ∀ x ∈ r, x ∉ g.target
  reply : ∀ x ∈ r, ∀ a, g.enabled x a →
    ∃ y, y ∈ g.outcomes x a ∧ (y ∉ g.safe ∨ y ∈ r)

namespace Arena

variable {X : Type u} {A : Type v} (g : Arena X A)

theorem obstruction_disjoint_win {r : Set X} (hr : IsObstructionRegion g r) :
    ∀ n x, x ∈ r → x ∉ g.win n := by
  intro n
  induction n with
  | zero =>
      intro x hx hw
      exact hr.avoids_target x hx hw
  | succ n ih =>
      intro x hx hw
      rw [g.win_succ_eq_reachOp n] at hw
      rcases hw with ht | hc
      · exact hr.avoids_target x hx ht
      · change x ∈ g.safe ∧ ∃ a, g.Good x a (g.win n) at hc
        rcases hc with ⟨hp, a, he, hn, hall⟩
        obtain ⟨y, hy, hbad⟩ := hr.reply x hx a he
        rcases hbad with hunsafe | hregion
        · exact hunsafe (g.win_succ_subset_safe n (hall y hy))
        · exact ih y hregion (hall y hy)

theorem obstruction_subset_losing {r : Set X}
    (hr : IsObstructionRegion g r) : r ⊆ g.losingRegion := by
  intro x hx
  refine ⟨hr.subset_safe hx, ?_⟩
  intro hwin
  rcases hwin with ⟨n, hn⟩
  exact g.obstruction_disjoint_win hr n x hx hn

theorem losingRegion_is_obstruction :
    IsObstructionRegion g g.losingRegion := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact hx.1
  · intro x hx ht
    exact hx.2 ⟨0, ht⟩
  · intro x hx a he
    by_contra hnone
    have hall : ∀ y, y ∈ g.outcomes x a → y ∈ g.winning := by
      intro y hy
      by_cases hsafe : y ∈ g.safe
      · by_cases hwin : y ∈ g.winning
        · exact hwin
        · exact False.elim (hnone ⟨y, hy, Or.inr ⟨hsafe, hwin⟩⟩)
      · exact False.elim (hnone ⟨y, hy, Or.inl hsafe⟩)
    have hcpre : x ∈ g.cpre g.winning :=
      ⟨hx.1, a, he, g.enabled_nonempty x a he, hall⟩
    have hwin : x ∈ g.winning := by
      have hreach : x ∈ g.reachOp g.winning := Or.inr hcpre
      rw [g.winning_fixed] at hreach
      exact hreach
    exact hx.2 hwin

theorem losingRegion_is_greatest_obstruction :
    IsObstructionRegion g g.losingRegion ∧
      ∀ r, IsObstructionRegion g r → r ⊆ g.losingRegion := by
  exact ⟨g.losingRegion_is_obstruction,
    fun r hr => g.obstruction_subset_losing hr⟩

theorem environment_reply_for_safe_losing {x : X}
    (hsafe : x ∈ g.safe) (hlosing : x ∉ g.winning)
    (a : A) (he : g.enabled x a) :
    ∃ y, y ∈ g.outcomes x a ∧ y ∉ g.winning := by
  obtain ⟨_, _, hreply⟩ := g.losingRegion_is_obstruction
  obtain ⟨y, hy, hbad⟩ := hreply x ⟨hsafe, hlosing⟩ a he
  refine ⟨y, hy, ?_⟩
  rcases hbad with hunsafe | hregion
  · intro hywin
    exact hunsafe (g.winning_subset_safe hywin)
  · exact hregion.2

theorem losing_state_certificate {x : X} (hlosing : x ∉ g.winning) :
    x ∉ g.safe ∨
      (x ∈ g.losingRegion ∧ IsObstructionRegion g g.losingRegion) := by
  by_cases hsafe : x ∈ g.safe
  · exact Or.inr ⟨⟨hsafe, hlosing⟩, g.losingRegion_is_obstruction⟩
  · exact Or.inl hsafe

theorem obstruction_prevents_guarantee {r : Set X}
    (hr : IsObstructionRegion g r) {x : X} (hx : x ∈ r) :
    ∀ (σ : Controller X A) (h : List X),
      ¬ ∃ n, g.GuaranteesWithin σ n h x := by
  intro σ h hs
  rcases hs with ⟨n, hn⟩
  exact g.obstruction_disjoint_win hr n x hx
    (g.win_of_guaranteesWithin σ n h x hn)

end Arena

/-- A one-step action certificate, with target states already successful. -/
def OneStepWinningAction {X : Type u} {A : Type v}
    (g : Arena X A) (x : X) (a : A) : Prop :=
  x ∈ g.target ∨ g.Good x a g.target

/-- Old actions are preserved exactly; extra actions may be added freely. -/
structure AddsActions {X : Type u} {A : Type v} {B : Type w}
    (old : Arena X A) (new : Arena X B) where
  old_actions : A → B
  same_safe : old.safe = new.safe
  same_target : old.target = new.target
  enabled_old : ∀ x a, old.enabled x a ↔ new.enabled x (old_actions a)
  outcomes_old : ∀ x a,
    old.outcomes x a = new.outcomes x (old_actions a)

/-- The new arena keeps all enabled actions but only removes possible successors;
itself being an arena guarantees every retained enabled action remains nonempty. -/
structure RestrictsOutcomes {X : Type u} {A : Type v}
    (old : Arena X A) (restricted : Arena X A) where
  same_safe : old.safe = restricted.safe
  same_target : old.target = restricted.target
  same_enabled : ∀ x a, old.enabled x a ↔ restricted.enabled x a
  outcomes_subset : ∀ x a,
    restricted.outcomes x a ⊆ old.outcomes x a

namespace Arena

variable {X : Type u} {A : Type v} (g : Arena X A)

theorem cpre_subset_adds_actions {B : Type w} {h : Arena X B}
    (e : AddsActions g h) (s : Set X) : g.cpre s ⊆ h.cpre s := by
  intro x hx
  change x ∈ g.safe ∧ ∃ a, g.Good x a s at hx
  rcases hx with ⟨hp, a, he, hn, hall⟩
  have hp' : x ∈ h.safe := by rw [← e.same_safe]; exact hp
  have he' : h.enabled x (e.old_actions a) := (e.enabled_old x a).mp he
  have hn' : (h.outcomes x (e.old_actions a)).Nonempty := by
    rw [← e.outcomes_old x a]
    exact hn
  have hall' : ∀ y ∈ h.outcomes x (e.old_actions a), y ∈ s := by
    intro y hy
    apply hall y
    rw [e.outcomes_old x a]
    exact hy
  exact ⟨hp', e.old_actions a, he', hn', hall'⟩

theorem win_mono_adds_actions {B : Type w} {h : Arena X B}
    (e : AddsActions g h) (n : ℕ) : g.win n ⊆ h.win n := by
  induction n with
  | zero =>
      intro x hx
      change x ∈ g.target at hx
      change x ∈ h.target
      rw [← e.same_target]
      exact hx
  | succ n ih =>
      intro x hx
      change x ∈ g.win n ∨ x ∈ g.cpre (g.win n) at hx
      change x ∈ h.win n ∨ x ∈ h.cpre (h.win n)
      rcases hx with hw | hc
      · exact Or.inl (ih hw)
      · exact Or.inr (h.cpre_mono ih
          (g.cpre_subset_adds_actions e (g.win n) hc))

theorem winning_mono_adds_actions {B : Type w} {h : Arena X B}
    (e : AddsActions g h) : g.winning ⊆ h.winning := by
  rintro x ⟨n, hx⟩
  exact ⟨n, g.win_mono_adds_actions e n hx⟩

theorem cpre_subset_restricts_outcomes {h : Arena X A}
    (r : RestrictsOutcomes g h) (s : Set X) :
    g.cpre s ⊆ h.cpre s := by
  intro x hx
  change x ∈ g.safe ∧ ∃ a, g.Good x a s at hx
  rcases hx with ⟨hp, a, he, hn, hall⟩
  have hp' : x ∈ h.safe := by rw [← r.same_safe]; exact hp
  have he' : h.enabled x a := (r.same_enabled x a).mp he
  have hn' : (h.outcomes x a).Nonempty := h.enabled_nonempty x a he'
  have hall' : ∀ y ∈ h.outcomes x a, y ∈ s := by
    intro y hy
    exact hall y (r.outcomes_subset x a hy)
  exact ⟨hp', a, he', hn', hall'⟩

theorem win_mono_restricts_outcomes {h : Arena X A}
    (r : RestrictsOutcomes g h) (n : ℕ) : g.win n ⊆ h.win n := by
  induction n with
  | zero =>
      intro x hx
      change x ∈ g.target at hx
      change x ∈ h.target
      rw [← r.same_target]
      exact hx
  | succ n ih =>
      intro x hx
      change x ∈ g.win n ∨ x ∈ g.cpre (g.win n) at hx
      change x ∈ h.win n ∨ x ∈ h.cpre (h.win n)
      rcases hx with hw | hc
      · exact Or.inl (ih hw)
      · exact Or.inr (h.cpre_mono ih
          (g.cpre_subset_restricts_outcomes r (g.win n) hc))

theorem winning_mono_restricts_outcomes {h : Arena X A}
    (r : RestrictsOutcomes g h) : g.winning ⊆ h.winning := by
  rintro x ⟨n, hx⟩
  exact ⟨n, g.win_mono_restricts_outcomes r n hx⟩

end Arena

/-- Deterministic old arena: false reaches target in one step. -/
def simpleOld : Arena Bool Unit where
  enabled := fun _ _ => True
  outcomes := fun _ _ => {true}
  enabled_nonempty := by
    intro x a he
    exact ⟨true, by simp⟩
  safe := Set.univ
  target := {true}
  target_subset := by
    intro x hx
    trivial

def expandedOutcomes (x : Bool) (_ : Unit) : Finset Bool :=
  if x = false then {false, true} else {true}

/-- Adding the false self-loop outcome destroys the old guaranteed repair. -/
def simpleExpanded : Arena Bool Unit where
  enabled := fun _ _ => True
  outcomes := expandedOutcomes
  enabled_nonempty := by
    intro x a he
    by_cases hx : x = false
    · subst x
      exact ⟨true, by simp [expandedOutcomes]⟩
    · exact ⟨true, by simp [expandedOutcomes, hx]⟩
  safe := Set.univ
  target := {true}
  target_subset := by
    intro x hx
    trivial

theorem old_outcomes_included_in_expanded :
    ∀ x a, simpleOld.outcomes x a ⊆ simpleExpanded.outcomes x a := by
  intro x a y hy
  simp [simpleOld] at hy
  subst hy
  by_cases hx : x = false <;> simp [simpleExpanded, expandedOutcomes, hx]

theorem simpleOld_false_wins : (false : Bool) ∈ simpleOld.win 1 := by
  rw [simpleOld.win_succ_eq_reachOp]
  right
  change false ∈ simpleOld.safe ∧
    ∃ a, simpleOld.Good false a (simpleOld.win 0)
  refine ⟨by simp [simpleOld], (), ?_⟩
  refine ⟨trivial, ⟨true, by simp [simpleOld]⟩, fun y hy => ?_⟩
  have hy' : y = true := by simpa [simpleOld] using hy
  subst hy'
  exact rfl

theorem simpleExpanded_false_is_losing :
    (false : Bool) ∉ simpleExpanded.winning := by
  have hob : IsObstructionRegion simpleExpanded {false} := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      have hxf : x = false := by simpa using hx
      subst x
      simp [simpleExpanded]
    · intro x hx ht
      have hxf : x = false := by simpa using hx
      subst x
      simp [simpleExpanded] at ht
    · intro x hx a he
      have hxf : x = false := by simpa using hx
      subst x
      refine ⟨false, ?_, Or.inr (by simp)⟩
      simp [simpleExpanded, expandedOutcomes]
  have hlosing : (false : Bool) ∈ simpleExpanded.losingRegion :=
    simpleExpanded.obstruction_subset_losing hob (by simp)
  exact hlosing.2

theorem adding_outcomes_can_destroy_winning :
    (false : Bool) ∈ simpleOld.winning ∧
      (false : Bool) ∉ simpleExpanded.winning := by
  exact ⟨⟨1, simpleOld_false_wins⟩, simpleExpanded_false_is_losing⟩

def ExistsPathWithin {X : Type u} {A : Type v} (g : Arena X A) :
    ℕ → X → Prop
  | 0, x => x ∈ g.target
  | n + 1, x =>
      x ∈ g.target ∨
        (x ∈ g.safe ∧ ∃ a, g.enabled x a ∧
          ∃ y, y ∈ g.outcomes x a ∧ ExistsPathWithin g n y)

theorem simpleExpanded_has_existential_path :
    ExistsPathWithin simpleExpanded 1 (false : Bool) := by
  right
  refine ⟨by simp [simpleExpanded], (), ?_⟩
  refine ⟨by simp [simpleExpanded], true, ?_, ?_⟩
  · simp [simpleExpanded, expandedOutcomes]
  · simp [ExistsPathWithin, simpleExpanded, expandedOutcomes]

theorem simpleExpanded_no_guaranteeing_strategy :
    ¬ ∃ σ : Controller Bool Unit, ∃ n,
      simpleExpanded.GuaranteesWithin σ n [] false := by
  rintro ⟨σ, n, hs⟩
  exact simpleExpanded_false_is_losing
    ⟨n, simpleExpanded.win_of_guaranteesWithin σ n [] false hs⟩

/-- The states 0 and 1 have the same observation but need opposite actions. -/
def observationOutcomes (x : Fin 3) (a : Bool) : Finset (Fin 3) :=
  if x = 2 then {2}
  else if x = 0 then (if a then {0} else {2})
  else (if a then {2} else {1})

def observationArena : Arena (Fin 3) Bool where
  enabled := fun _ _ => True
  outcomes := observationOutcomes
  enabled_nonempty := by
    intro x a he
    fin_cases x <;> cases a <;> simp [observationOutcomes]
  safe := Set.univ
  target := {2}
  target_subset := by
    intro x hx
    trivial

theorem observationArena_each_state_has_a_winning_action :
    ∀ x : Fin 3, ∃ a : Bool, OneStepWinningAction observationArena x a := by
  intro x
  fin_cases x
  · exact ⟨false, by
      simp [OneStepWinningAction, Arena.Good, observationArena, observationOutcomes]⟩
  · exact ⟨true, by
      simp [OneStepWinningAction, Arena.Good, observationArena, observationOutcomes]⟩
  · exact ⟨false, by
      simp [OneStepWinningAction, Arena.Good, observationArena, observationOutcomes]⟩

theorem observationArena_no_common_action :
    ¬ ∃ a : Bool,
      OneStepWinningAction observationArena (0 : Fin 3) a ∧
      OneStepWinningAction observationArena (1 : Fin 3) a := by
  rintro ⟨a, hzero, hone⟩
  cases a with
  | false =>
      have hbad : ¬ OneStepWinningAction observationArena (1 : Fin 3) false := by
        simp [OneStepWinningAction, Arena.Good, observationArena, observationOutcomes]
      exact hbad hone
  | true =>
      have hbad : ¬ OneStepWinningAction observationArena (0 : Fin 3) true := by
        simp [OneStepWinningAction, Arena.Good, observationArena, observationOutcomes]
      exact hbad hzero

def observation (x : Fin 3) : Bool := if x = 2 then true else false

theorem observationArena_no_observation_policy_wins_both
    (π : Bool → Bool) :
    ¬ (OneStepWinningAction observationArena (0 : Fin 3)
          (π (observation 0)) ∧
       OneStepWinningAction observationArena (1 : Fin 3)
          (π (observation 1))) := by
  intro h
  apply observationArena_no_common_action
  refine ⟨π (observation 0), h.1, ?_⟩
  simpa [observation] using h.2

#print axioms AdversarialRepair.Arena.winning_fixed
#print axioms AdversarialRepair.Arena.exists_stable_layer
#print axioms AdversarialRepair.Arena.win_iff_strategy_within
#print axioms AdversarialRepair.Arena.memoryless_wins_from_winning
#print axioms AdversarialRepair.Arena.losingRegion_is_greatest_obstruction
#print axioms AdversarialRepair.Arena.winning_mono_adds_actions
#print axioms AdversarialRepair.Arena.winning_mono_restricts_outcomes
#print axioms AdversarialRepair.simpleExpanded_no_guaranteeing_strategy
#print axioms AdversarialRepair.observationArena_no_observation_policy_wins_both
