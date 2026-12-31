import AdversarialRepair
import GeneralRepairAndGames

set_option autoImplicit false

/-!
# The two adversarial repair game developments, joined

AuthorityEffect: None.

`GeneralRepairAndGames.lean` states finite-branching games without Mathlib: the successors of an
action are a `List`. `AdversarialRepair.lean` states them with a `Finset`. This file translates
arenas in both directions and derives Mathlib-side theorems from the core ones. The core theorem
occurs in each derivation. The Mathlib-side definition `memoryless` itself uses
`exists_rank_decreasing_action`, so statements about `memoryless` mention that proof.

`Matches m c` says that a `Finset` arena and a `List` arena have the same enabled actions, safe
states, target states and successor members. `toCore` turns any `Finset` arena into a matching
`List` arena (the order is picked by choice), and `toFinsetArena` does the reverse (equality of
states is decided classically). Going
`Finset` to `List` to `Finset` gives back the arena. Going the other way forgets order and
repetition of successors: `toFinsetArena_not_injective`.

For matching arenas the good actions, predecessor sets, winning layers, winning and losing
regions, guarantee predicate, obstruction regions, ranks and memoryless controllers agree. The
controller types are the same type. Both developments ask that an enabled action has at least one
successor, ask nothing of a disabled action, and repeat nonemptiness inside `Good`. Neither needs
a finite state type for the game theorems; finiteness of states is used for a stable layer only.

Terms. The core theorems are stated for state and action types in the lowest universe (`Type`),
so every result here is for those. The Mathlib-side theorems are universe polymorphic; larger
universes are not reached from the core.

Not covered: the core `detArena` reduction and the two core countermodels on infinite branching
and on empty successor lists have no Mathlib-side counterpart. These Mathlib-side declarations
are not derived here: `finite_uniform_bound`, `cpre_mono`, `reachOp_mono`,
`win_succ_subset_from`, `win_monotone`, `target_subset_win`, `win_subset_winning`, `win_subset_reachOp_current`,
`win_subset_of_prefixed`, `winning_subset_of_prefixed`, `mem_win_iff_rank`, `rank_zero_iff_target`,
`memoryless_decreases`, `cpre_subset_adds_actions`, `win_mono_adds_actions`,
`cpre_subset_restricts_outcomes`, `win_mono_restricts_outcomes`,
`old_outcomes_included_in_expanded`, `simpleOld_false_wins` (winning within one step) and
`simpleExpanded_has_existential_path`.
-/

namespace CoreGamesBridge

namespace G
export AnomalonV000.GeneralRepairAndGames (Arena Controller IsObstructionRegion
  OneStepWinningAction adding_outcomes_can_destroy_winning
  observationArena_no_observation_policy_wins_both)
export AnomalonV000.GeneralRepairAndGames.Arena (Good cpre reachOp win winning losingRegion
  win_mono win_subset_safe winning_subset_safe win_succ_eq_reachOp winning_fixed
  winning_is_least_fixed_point exists_stable_layer stable_layer_is_least_fixed_point
  GuaranteesWithin win_of_guaranteesWithin rank mem_win_rank rank_le_of_mem_win
  exists_rank_decreasing_action memoryless memoryless_guarantees memoryless_wins_from_winning
  win_iff_strategy_within winning_iff_bounded_strategy obstruction_disjoint_win
  losingRegion_is_greatest_obstruction obstruction_prevents_guarantee AddsActions
  RestrictsOutcomes winning_mono_adds_actions winning_mono_restricts_outcomes)
end G

namespace M
export AdversarialRepair (Arena Controller IsObstructionRegion OneStepWinningAction AddsActions
  RestrictsOutcomes simpleOld simpleExpanded observationArena observation)
end M

variable {X A : Type}

/-! ## Translation -/

/-- The two arenas describe the same game. -/
structure Matches (m : M.Arena X A) (c : G.Arena X A) : Prop where
  enabled : ∀ x a, m.enabled x a ↔ c.enabled x a
  outcomes : ∀ x a y, y ∈ m.outcomes x a ↔ y ∈ c.outcomes x a
  safe : ∀ x, x ∈ m.safe ↔ c.safe x
  target : ∀ x, x ∈ m.target ↔ c.target x

noncomputable def toCore (m : M.Arena X A) : G.Arena X A where
  enabled := m.enabled
  outcomes x a := (m.outcomes x a).toList
  enabled_nonempty x a h := by
    obtain ⟨y, hy⟩ := m.enabled_nonempty x a h
    exact List.ne_nil_of_mem (Finset.mem_toList.2 hy)
  safe := m.safe
  target := m.target
  target_subset _ h := m.target_subset h

open Classical in
noncomputable def toFinsetArena (c : G.Arena X A) : M.Arena X A where
  enabled := c.enabled
  outcomes x a := (c.outcomes x a).toFinset
  enabled_nonempty x a h := by
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (c.enabled_nonempty x a h)
    exact ⟨y, List.mem_toFinset.2 hy⟩
  safe := c.safe
  target := c.target
  target_subset x h := c.target_subset x h

theorem matches_toCore (m : M.Arena X A) : Matches m (toCore m) where
  enabled _ _ := Iff.rfl
  outcomes _ _ _ := Finset.mem_toList.symm
  safe _ := Iff.rfl
  target _ := Iff.rfl

theorem matches_toFinsetArena (c : G.Arena X A) : Matches (toFinsetArena c) c where
  enabled _ _ := Iff.rfl
  outcomes _ _ _ := by classical exact List.mem_toFinset
  safe _ := Iff.rfl
  target _ := Iff.rfl

theorem toFinsetArena_toCore (m : M.Arena X A) : toFinsetArena (toCore m) = m := by
  classical
  obtain ⟨enabled, outcomes, ne, safe, target, sub⟩ := m
  unfold toFinsetArena toCore
  congr
  funext x a
  ext y
  simp

/-- A one-state arena whose successor list is `l`. -/
def loopArena (l : List Unit) (hl : l ≠ []) : G.Arena Unit Unit where
  enabled _ _ := True
  outcomes _ _ := l
  enabled_nonempty _ _ _ := hl
  safe _ := True
  target _ := True
  target_subset _ _ := trivial

theorem toFinsetArena_not_injective :
    ∃ c d : G.Arena Unit Unit, c ≠ d ∧ toFinsetArena c = toFinsetArena d := by
  classical
  refine ⟨loopArena [()] (by simp), loopArena [(), ()] (by simp), fun h => ?_, ?_⟩
  · have := congrArg (fun g : G.Arena Unit Unit => (g.outcomes () ()).length) h
    simp [loopArena] at this
  · unfold toFinsetArena loopArena
    congr
    funext x a
    ext y
    simp

/-! ## What matching arenas share -/

section Matching

variable {m : M.Arena X A} {c : G.Arena X A} (h : Matches m c)
include h

theorem good_iff (x : X) (a : A) (s : Set X) : m.Good x a s ↔ G.Good c x a s := by
  refine and_congr (h.enabled x a) (and_congr ?_ (forall_congr' fun y =>
    imp_congr (h.outcomes x a y) Iff.rfl))
  constructor
  · rintro ⟨y, hy⟩
    exact List.ne_nil_of_mem ((h.outcomes x a y).1 hy)
  · intro hne
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne
    exact ⟨y, (h.outcomes x a y).2 hy⟩

theorem cpre_eq (s : Set X) : m.cpre s = G.cpre c s :=
  funext fun x => propext <|
    and_congr (h.safe x) (exists_congr fun a => good_iff h x a s)

theorem reachOp_eq (s : Set X) : m.reachOp s = G.reachOp c s :=
  funext fun x => propext <| or_congr (h.target x) (Iff.of_eq (congrFun (cpre_eq h s) x))

theorem win_eq (n : ℕ) : m.win n = G.win c n := by
  induction n with
  | zero => exact funext fun x => propext (h.target x)
  | succ n ih =>
    funext x
    show (x ∈ m.win n ∨ x ∈ m.cpre (m.win n)) = (G.win c n x ∨ G.cpre c (G.win c n) x)
    rw [cpre_eq h, ih]
    rfl

theorem mem_win_iff (n : ℕ) (x : X) : x ∈ m.win n ↔ G.win c n x :=
  Iff.of_eq (congrFun (win_eq h n) x)

theorem winning_eq : m.winning = G.winning c :=
  funext fun x => propext (exists_congr fun n => mem_win_iff h n x)

theorem mem_winning_iff (x : X) : x ∈ m.winning ↔ G.winning c x :=
  Iff.of_eq (congrFun (winning_eq h) x)

theorem losingRegion_eq : m.losingRegion = G.losingRegion c :=
  funext fun x => propext (and_congr (h.safe x) (not_congr (mem_winning_iff h x)))

theorem guaranteesWithin_iff (σ : M.Controller X A) (n : ℕ) :
    ∀ hist x, m.GuaranteesWithin σ n hist x ↔ G.GuaranteesWithin c σ n hist x := by
  induction n with
  | zero => exact fun _ x => h.target x
  | succ n ih =>
    intro hist x
    refine or_congr (h.target x) (and_congr (h.safe x) (exists_congr fun a =>
      and_congr Iff.rfl (and_congr (h.enabled x a) (forall_congr' fun y =>
        imp_congr (h.outcomes x a y) (ih (x :: hist) y)))))

theorem obstructionRegion_iff (r : Set X) :
    M.IsObstructionRegion m r ↔ G.IsObstructionRegion c r := by
  constructor
  · intro hr
    refine ⟨fun x hx => (h.safe x).1 (hr.subset_safe hx),
      fun x hx ht => hr.avoids_target x hx ((h.target x).2 ht), fun x hx a he => ?_⟩
    obtain ⟨y, hy, hbad⟩ := hr.reply x hx a ((h.enabled x a).2 he)
    exact ⟨y, (h.outcomes x a y).1 hy, hbad.imp_left fun hns hs => hns ((h.safe y).2 hs)⟩
  · intro hr
    refine ⟨fun x hx => (h.safe x).2 (hr.subset_safe x hx),
      fun x hx ht => hr.avoids_target x hx ((h.target x).1 ht), fun x hx a he => ?_⟩
    obtain ⟨y, hy, hbad⟩ := hr.reply x hx a ((h.enabled x a).1 he)
    exact ⟨y, (h.outcomes x a y).2 hy, hbad.imp_left fun hns hs => hns ((h.safe y).1 hs)⟩

theorem oneStep_iff (x : X) (a : A) :
    M.OneStepWinningAction m x a ↔ G.OneStepWinningAction c x a := by
  refine or_congr (h.target x) ?_
  have : m.target = c.target := funext fun y => propext (h.target y)
  rw [this]
  exact good_iff h x a c.target

theorem rank_eq (x : X) : m.rank x = G.rank c x := by
  classical
  by_cases hx : x ∈ m.winning
  · have hc : G.winning c x := (mem_winning_iff h x).1 hx
    have hm : ∃ n, x ∈ m.win n := hx
    unfold AdversarialRepair.Arena.rank
    rw [dite_eq_left hm]
    exact Nat.le_antisymm
      (Nat.find_min' hm ((mem_win_iff h _ x).2 (G.mem_win_rank c hc)))
      (G.rank_le_of_mem_win c ((mem_win_iff h _ x).1 (Nat.find_spec hm)))
  · have hm : ¬ ∃ n, x ∈ m.win n := hx
    have hc : ¬ ∃ n, G.win c n x := fun hw => hx ((mem_winning_iff h x).2 hw)
    unfold AdversarialRepair.Arena.rank AnomalonV000.GeneralRepairAndGames.Arena.rank
    rw [dite_eq_right hm, dite_eq_right hc]

theorem memoryless_eq (x : X) : m.memoryless x = G.memoryless c x := by
  have choose_congr : ∀ {p q : A → Prop} (hp : ∃ a, p a) (hq : ∃ a, q a), p = q →
      Classical.choose hp = Classical.choose hq := by
    intro p q hp hq e
    subst e
    rfl
  have hcond : (x ∈ m.winning ∧ x ∉ m.target) ↔ (G.winning c x ∧ ¬ c.target x) :=
    and_congr (mem_winning_iff h x) (not_congr (h.target x))
  unfold AdversarialRepair.Arena.memoryless AnomalonV000.GeneralRepairAndGames.Arena.memoryless
  by_cases hm : x ∈ m.winning ∧ x ∉ m.target
  · rw [dite_eq_left hm, dite_eq_left (hcond.1 hm)]
    refine congrArg some (choose_congr _ _ (funext fun a => propext ?_))
    have hs : {y | y ∈ m.winning ∧ m.rank y < m.rank x} =
        (fun y => G.winning c y ∧ G.rank c y < G.rank c x) :=
      funext fun y => propext <| and_congr (mem_winning_iff h y)
        (by rw [rank_eq h y, rank_eq h x])
    rw [hs]
    exact good_iff h x a _
  · rw [dite_eq_right hm, dite_eq_right (mt hcond.2 hm)]

end Matching

/-! ## Mathlib-side theorems from the core -/

variable (g : M.Arena X A)

theorem win_mono_from_core {i j : ℕ} (hij : i ≤ j) : g.win i ⊆ g.win j := by
  rw [win_eq (matches_toCore g), win_eq (matches_toCore g)]
  exact G.win_mono (toCore g) hij

theorem win_succ_eq_reachOp_from_core (n : ℕ) : g.win (n + 1) = g.reachOp (g.win n) := by
  have h := matches_toCore g
  rw [reachOp_eq h, win_eq h, win_eq h]
  exact funext fun x => propext (G.win_succ_eq_reachOp (toCore g) n x)

theorem win_succ_subset_safe_from_core (n : ℕ) : g.win n ⊆ g.safe := by
  have h := matches_toCore g
  exact fun x hx => G.win_subset_safe (toCore g) n x ((mem_win_iff h n x).1 hx)

theorem winning_subset_safe_from_core : g.winning ⊆ g.safe := by
  have h := matches_toCore g
  exact fun x hx => G.winning_subset_safe (toCore g) x ((mem_winning_iff h x).1 hx)

theorem winning_fixed_from_core : g.reachOp g.winning = g.winning := by
  have h := matches_toCore g
  rw [reachOp_eq h, winning_eq h]
  exact funext fun x => propext (G.winning_fixed (toCore g) x)

theorem winning_is_least_fixed_point_from_core :
    g.reachOp g.winning = g.winning ∧
      ∀ s : Set X, g.reachOp s = s → g.winning ⊆ s := by
  have h := matches_toCore g
  refine ⟨winning_fixed_from_core g, fun s hs => ?_⟩
  rw [reachOp_eq h] at hs
  rw [winning_eq h]
  exact (G.winning_is_least_fixed_point (toCore g)).2 s
    (fun x => Iff.of_eq (congrFun hs x))

theorem exists_stable_layer_from_core [Fintype X] [Fintype A] :
    ∃ n, g.win (n + 1) = g.win n := by
  have h := matches_toCore g
  obtain ⟨n, hn⟩ := G.exists_stable_layer (toCore g) Finset.univ.toList
    (fun x => Finset.mem_toList.2 (Finset.mem_univ x))
  refine ⟨n, ?_⟩
  rw [win_eq h, win_eq h]
  exact funext fun x => propext (hn x)

theorem stable_layer_is_least_fixed_point_from_core {k : ℕ}
    (hk : g.win (k + 1) = g.win k) :
    g.reachOp (g.win k) = g.win k ∧
      ∀ s : Set X, g.reachOp s = s → g.win k ⊆ s := by
  have h := matches_toCore g
  rw [win_eq h, win_eq h] at hk
  have core := G.stable_layer_is_least_fixed_point (toCore g) (k := k)
    (fun x => Iff.of_eq (congrFun hk x))
  refine ⟨?_, fun s hs => ?_⟩
  · rw [reachOp_eq h, win_eq h]
    exact funext fun x => propext (core.1 x)
  · rw [reachOp_eq h] at hs
    rw [win_eq h]
    exact core.2 s (fun x => Iff.of_eq (congrFun hs x))

theorem stable_layer_eq_winning_from_core {k : ℕ}
    (hk : g.win (k + 1) = g.win k) : g.win k = g.winning := by
  have least := stable_layer_is_least_fixed_point_from_core g hk
  exact Set.Subset.antisymm (fun x hx => ⟨k, hx⟩)
    ((winning_is_least_fixed_point_from_core g).2 (g.win k) least.1)

theorem finite_stable_value_is_least_fixed_point_from_core [Fintype X] [Fintype A] :
    ∃ n, g.win (n + 1) = g.win n ∧
      g.reachOp (g.win n) = g.win n ∧
      ∀ s : Set X, g.reachOp s = s → g.win n ⊆ s := by
  obtain ⟨n, hn⟩ := exists_stable_layer_from_core g
  exact ⟨n, hn, stable_layer_is_least_fixed_point_from_core g hn⟩

theorem guaranteesWithin_safe_from_core (σ : M.Controller X A) (n : ℕ) :
    ∀ hist x, g.GuaranteesWithin σ n hist x → x ∈ g.safe := by
  intro hist x hx
  have h := matches_toCore g
  exact win_succ_subset_safe_from_core g n <| (mem_win_iff h n x).2 <|
    G.win_of_guaranteesWithin (toCore g) σ n hist x ((guaranteesWithin_iff h σ n hist x).1 hx)

theorem win_of_guaranteesWithin_from_core (σ : M.Controller X A) (n : ℕ) :
    ∀ hist x, g.GuaranteesWithin σ n hist x → x ∈ g.win n := by
  intro hist x hx
  have h := matches_toCore g
  exact (mem_win_iff h n x).2 <|
    G.win_of_guaranteesWithin (toCore g) σ n hist x ((guaranteesWithin_iff h σ n hist x).1 hx)

theorem mem_win_rank_from_core {x : X} (hx : x ∈ g.winning) : x ∈ g.win (g.rank x) := by
  have h := matches_toCore g
  rw [rank_eq h]
  exact (mem_win_iff h _ x).2 (G.mem_win_rank (toCore g) ((mem_winning_iff h x).1 hx))

theorem rank_le_of_mem_win_from_core {x : X} {n : ℕ} (hx : x ∈ g.win n) : g.rank x ≤ n := by
  have h := matches_toCore g
  rw [rank_eq h]
  exact G.rank_le_of_mem_win (toCore g) ((mem_win_iff h n x).1 hx)

theorem exists_rank_decreasing_action_from_core {x : X} (hx : x ∈ g.winning)
    (ht : x ∉ g.target) :
    ∃ a, g.Good x a {y | y ∈ g.winning ∧ g.rank y < g.rank x} := by
  have h := matches_toCore g
  obtain ⟨a, ha⟩ := G.exists_rank_decreasing_action (toCore g) ((mem_winning_iff h x).1 hx) ht
  refine ⟨a, (good_iff h x a _).2 ?_⟩
  have hs : {y | y ∈ g.winning ∧ g.rank y < g.rank x} =
      (fun y => G.winning (toCore g) y ∧ G.rank (toCore g) y < G.rank (toCore g) x) :=
    funext fun y => propext <| and_congr (mem_winning_iff h y)
      (by rw [rank_eq h y, rank_eq h x])
  rw [hs]
  exact ha

theorem memoryless_guarantees_from_core (n : ℕ) : ∀ hist x,
    x ∈ g.win n → g.GuaranteesWithin (fun _ => g.memoryless) n hist x := by
  intro hist x hx
  have h := matches_toCore g
  have e : g.memoryless = G.memoryless (toCore g) := funext (memoryless_eq h)
  rw [e]
  exact (guaranteesWithin_iff h _ n hist x).2
    (G.memoryless_guarantees (toCore g) n hist x ((mem_win_iff h n x).1 hx))

theorem memoryless_wins_from_winning_from_core {x : X} (hx : x ∈ g.winning) :
    g.GuaranteesWithin (fun _ => g.memoryless) (g.rank x) [] x := by
  have h := matches_toCore g
  have e : g.memoryless = G.memoryless (toCore g) := funext (memoryless_eq h)
  rw [e, rank_eq h]
  exact (guaranteesWithin_iff h _ _ _ x).2
    (G.memoryless_wins_from_winning (toCore g) ((mem_winning_iff h x).1 hx))

theorem win_iff_strategy_within_from_core (n : ℕ) (hist : List X) (x : X) :
    x ∈ g.win n ↔ ∃ σ : M.Controller X A, g.GuaranteesWithin σ n hist x := by
  have h := matches_toCore g
  exact (mem_win_iff h n x).trans <|
    (G.win_iff_strategy_within (toCore g) n hist x).trans <|
      exists_congr fun σ => (guaranteesWithin_iff h σ n hist x).symm

theorem winning_iff_bounded_strategy_from_core (hist : List X) (x : X) :
    x ∈ g.winning ↔ ∃ σ : M.Controller X A, ∃ n, g.GuaranteesWithin σ n hist x := by
  have h := matches_toCore g
  exact (mem_winning_iff h x).trans <|
    (G.winning_iff_bounded_strategy (toCore g) hist x).trans <|
      exists_congr fun σ => exists_congr fun n => (guaranteesWithin_iff h σ n hist x).symm

theorem obstruction_disjoint_win_from_core {r : Set X} (hr : M.IsObstructionRegion g r) :
    ∀ n x, x ∈ r → x ∉ g.win n := by
  intro n x hx hw
  have h := matches_toCore g
  exact G.obstruction_disjoint_win (toCore g) ((obstructionRegion_iff h r).1 hr) n x hx
    ((mem_win_iff h n x).1 hw)

theorem losingRegion_is_greatest_obstruction_from_core :
    M.IsObstructionRegion g g.losingRegion ∧
      ∀ r, M.IsObstructionRegion g r → r ⊆ g.losingRegion := by
  have h := matches_toCore g
  have core := G.losingRegion_is_greatest_obstruction (toCore g)
  refine ⟨?_, fun r hr => ?_⟩
  · rw [losingRegion_eq h]
    exact (obstructionRegion_iff h _).2 core.1
  · rw [losingRegion_eq h]
    exact core.2 r ((obstructionRegion_iff h r).1 hr)

theorem losingRegion_is_obstruction_from_core : M.IsObstructionRegion g g.losingRegion :=
  (losingRegion_is_greatest_obstruction_from_core g).1

theorem obstruction_subset_losing_from_core {r : Set X} (hr : M.IsObstructionRegion g r) :
    r ⊆ g.losingRegion :=
  (losingRegion_is_greatest_obstruction_from_core g).2 r hr

theorem environment_reply_for_safe_losing_from_core {x : X}
    (hsafe : x ∈ g.safe) (hlosing : x ∉ g.winning) (a : A) (he : g.enabled x a) :
    ∃ y, y ∈ g.outcomes x a ∧ y ∉ g.winning := by
  obtain ⟨y, hy, hbad⟩ :=
    (losingRegion_is_obstruction_from_core g).reply x ⟨hsafe, hlosing⟩ a he
  exact ⟨y, hy, hbad.elim (fun hns hw => hns (winning_subset_safe_from_core g hw))
    (fun hl => hl.2)⟩

theorem losing_state_certificate_from_core {x : X} (hlosing : x ∉ g.winning) :
    x ∉ g.safe ∨ (x ∈ g.losingRegion ∧ M.IsObstructionRegion g g.losingRegion) := by
  by_cases hsafe : x ∈ g.safe
  · exact Or.inr ⟨⟨hsafe, hlosing⟩, losingRegion_is_obstruction_from_core g⟩
  · exact Or.inl hsafe

theorem obstruction_prevents_guarantee_from_core {r : Set X}
    (hr : M.IsObstructionRegion g r) {x : X} (hx : x ∈ r) :
    ∀ (σ : M.Controller X A) (hist : List X), ¬ ∃ n, g.GuaranteesWithin σ n hist x := by
  intro σ hist ⟨n, hn⟩
  have h := matches_toCore g
  exact G.obstruction_prevents_guarantee (toCore g) ((obstructionRegion_iff h r).1 hr) hx σ hist
    ⟨n, (guaranteesWithin_iff h σ n hist x).1 hn⟩

theorem winning_mono_adds_actions_from_core {B : Type} {k : M.Arena X B}
    (e : M.AddsActions g k) : g.winning ⊆ k.winning := by
  have e' : G.AddsActions (toCore g) (toCore k) :=
    { old_actions := e.old_actions
      same_safe := e.same_safe
      same_target := e.same_target
      enabled_old := e.enabled_old
      outcomes_old := fun x a => congrArg Finset.toList (e.outcomes_old x a) }
  intro x hx
  exact (mem_winning_iff (matches_toCore k) x).2
    (G.winning_mono_adds_actions (toCore g) e' x ((mem_winning_iff (matches_toCore g) x).1 hx))

theorem winning_mono_restricts_outcomes_from_core {k : M.Arena X A}
    (r : M.RestrictsOutcomes g k) : g.winning ⊆ k.winning := by
  have r' : G.RestrictsOutcomes (toCore g) (toCore k) :=
    { same_safe := r.same_safe
      same_target := r.same_target
      same_enabled := r.same_enabled
      outcomes_subset := fun x a _ hy =>
        Finset.mem_toList.2 (r.outcomes_subset x a (Finset.mem_toList.1 hy)) }
  intro x hx
  exact (mem_winning_iff (matches_toCore k) x).2
    (G.winning_mono_restricts_outcomes (toCore g) r' x
      ((mem_winning_iff (matches_toCore g) x).1 hx))

/-! ## The two countermodels -/

def coreOld : G.Arena Bool Unit where
  enabled := fun _ _ => True
  outcomes := fun _ _ => [true]
  enabled_nonempty := fun _ _ _ => List.cons_ne_nil _ _
  safe := fun _ => True
  target := fun x => x = true
  target_subset := fun _ _ => trivial

def coreExpanded : G.Arena Bool Unit where
  enabled := fun _ _ => True
  outcomes := fun x _ => if x = false then [false, true] else [true]
  enabled_nonempty := fun x _ _ => by cases x <;> simp
  safe := fun _ => True
  target := fun x => x = true
  target_subset := fun _ _ => trivial

theorem matches_simpleOld : Matches M.simpleOld coreOld where
  enabled _ _ := Iff.rfl
  outcomes _ _ y := by simp [AdversarialRepair.simpleOld, coreOld]
  safe _ := Iff.rfl
  target _ := Iff.rfl

theorem matches_simpleExpanded : Matches M.simpleExpanded coreExpanded where
  enabled _ _ := Iff.rfl
  outcomes x _ y := by
    cases x <;> simp [AdversarialRepair.simpleExpanded, AdversarialRepair.expandedOutcomes,
      coreExpanded]
  safe _ := Iff.rfl
  target _ := Iff.rfl

theorem adding_outcomes_can_destroy_winning_from_core :
    (false : Bool) ∈ M.simpleOld.winning ∧ (false : Bool) ∉ M.simpleExpanded.winning := by
  have core := G.adding_outcomes_can_destroy_winning
  exact ⟨(mem_winning_iff matches_simpleOld false).2 core.1,
    fun hw => core.2.1 ((mem_winning_iff matches_simpleExpanded false).1 hw)⟩

theorem simpleExpanded_false_is_losing_from_core :
    (false : Bool) ∉ M.simpleExpanded.winning :=
  adding_outcomes_can_destroy_winning_from_core.2

theorem simpleExpanded_no_guaranteeing_strategy_from_core :
    ¬ ∃ σ : M.Controller Bool Unit, ∃ n,
      M.simpleExpanded.GuaranteesWithin σ n [] false := by
  rintro ⟨σ, n, hs⟩
  exact G.adding_outcomes_can_destroy_winning.2.2
    ⟨σ, n, (guaranteesWithin_iff matches_simpleExpanded σ n [] false).1 hs⟩

def coreObservation : G.Arena (Fin 3) Bool where
  enabled := fun _ _ => True
  outcomes := fun x a =>
    if x.val = 2 then [⟨2, by omega⟩]
    else if x.val = 0 then (if a then [⟨0, by omega⟩] else [⟨2, by omega⟩])
    else (if a then [⟨2, by omega⟩] else [⟨1, by omega⟩])
  enabled_nonempty := fun x a _ => by
    cases x with | mk xv hxv =>
      have : xv = 0 ∨ xv = 1 ∨ xv = 2 := by omega
      rcases this with rfl | rfl | rfl <;> cases a <;> simp
  safe := fun _ => True
  target := fun x => x.val = 2
  target_subset := fun _ _ => trivial

theorem matches_observation : Matches M.observationArena coreObservation where
  enabled _ _ := Iff.rfl
  outcomes x a y := by
    fin_cases x <;> cases a <;>
      simp [AdversarialRepair.observationArena, AdversarialRepair.observationOutcomes,
        coreObservation]
  safe _ := Iff.rfl
  target x := by
    show x = 2 ↔ x.val = 2
    exact Fin.ext_iff

theorem observationArena_each_state_has_a_winning_action_from_core :
    ∀ x : Fin 3, ∃ a : Bool, M.OneStepWinningAction M.observationArena x a := by
  intro x
  obtain ⟨a, ha⟩ := G.observationArena_no_observation_policy_wins_both.1 x
  exact ⟨a, (oneStep_iff matches_observation x a).2 ha⟩

theorem observationArena_no_observation_policy_wins_both_from_core (π : Bool → Bool) :
    ¬ (M.OneStepWinningAction M.observationArena (0 : Fin 3) (π (M.observation 0)) ∧
       M.OneStepWinningAction M.observationArena (1 : Fin 3) (π (M.observation 1))) :=
  fun ⟨h0, h1⟩ => G.observationArena_no_observation_policy_wins_both.2 π
    ⟨(oneStep_iff matches_observation _ _).1 h0, (oneStep_iff matches_observation _ _).1 h1⟩

theorem observationArena_no_common_action_from_core :
    ¬ ∃ a : Bool, M.OneStepWinningAction M.observationArena (0 : Fin 3) a ∧
      M.OneStepWinningAction M.observationArena (1 : Fin 3) a :=
  fun ⟨a, h⟩ => observationArena_no_observation_policy_wins_both_from_core (fun _ => a) h

/-! ## The derived statements are the Mathlib-side statements

Each `example` compiles only if the derived theorem and the original have the same type. -/

example : @win_mono_from_core = @AdversarialRepair.Arena.win_mono := rfl
example : @win_succ_eq_reachOp_from_core = @AdversarialRepair.Arena.win_succ_eq_reachOp := rfl
example : @win_succ_subset_safe_from_core = @AdversarialRepair.Arena.win_succ_subset_safe := rfl
example : @winning_subset_safe_from_core = @AdversarialRepair.Arena.winning_subset_safe := rfl
example : @winning_fixed_from_core = @AdversarialRepair.Arena.winning_fixed := rfl
example : @winning_is_least_fixed_point_from_core = @AdversarialRepair.Arena.winning_is_least_fixed_point := rfl
example : @exists_stable_layer_from_core = @AdversarialRepair.Arena.exists_stable_layer := rfl
example : @stable_layer_is_least_fixed_point_from_core = @AdversarialRepair.Arena.stable_layer_is_least_fixed_point := rfl
example : @stable_layer_eq_winning_from_core = @AdversarialRepair.Arena.stable_layer_eq_winning := rfl
example : @finite_stable_value_is_least_fixed_point_from_core = @AdversarialRepair.Arena.finite_stable_value_is_least_fixed_point := rfl
example : @guaranteesWithin_safe_from_core = @AdversarialRepair.Arena.guaranteesWithin_safe := rfl
example : @win_of_guaranteesWithin_from_core = @AdversarialRepair.Arena.win_of_guaranteesWithin := rfl
example : @mem_win_rank_from_core = @AdversarialRepair.Arena.mem_win_rank := rfl
example : @rank_le_of_mem_win_from_core = @AdversarialRepair.Arena.rank_le_of_mem_win := rfl
example : @exists_rank_decreasing_action_from_core = @AdversarialRepair.Arena.exists_rank_decreasing_action := rfl
example : @memoryless_guarantees_from_core = @AdversarialRepair.Arena.memoryless_guarantees := rfl
example : @memoryless_wins_from_winning_from_core = @AdversarialRepair.Arena.memoryless_wins_from_winning := rfl
example : @win_iff_strategy_within_from_core = @AdversarialRepair.Arena.win_iff_strategy_within := rfl
example : @winning_iff_bounded_strategy_from_core = @AdversarialRepair.Arena.winning_iff_bounded_strategy := rfl
example : @obstruction_disjoint_win_from_core = @AdversarialRepair.Arena.obstruction_disjoint_win := rfl
example : @losingRegion_is_greatest_obstruction_from_core = @AdversarialRepair.Arena.losingRegion_is_greatest_obstruction := rfl
example : @losingRegion_is_obstruction_from_core = @AdversarialRepair.Arena.losingRegion_is_obstruction := rfl
example : @obstruction_subset_losing_from_core = @AdversarialRepair.Arena.obstruction_subset_losing := rfl
example : @environment_reply_for_safe_losing_from_core = @AdversarialRepair.Arena.environment_reply_for_safe_losing := rfl
example : @losing_state_certificate_from_core = @AdversarialRepair.Arena.losing_state_certificate := rfl
example : @obstruction_prevents_guarantee_from_core = @AdversarialRepair.Arena.obstruction_prevents_guarantee := rfl
example : @winning_mono_adds_actions_from_core = @AdversarialRepair.Arena.winning_mono_adds_actions := rfl
example : @winning_mono_restricts_outcomes_from_core = @AdversarialRepair.Arena.winning_mono_restricts_outcomes := rfl
example : @adding_outcomes_can_destroy_winning_from_core = @AdversarialRepair.adding_outcomes_can_destroy_winning := rfl
example : @simpleExpanded_false_is_losing_from_core = @AdversarialRepair.simpleExpanded_false_is_losing := rfl
example : @simpleExpanded_no_guaranteeing_strategy_from_core = @AdversarialRepair.simpleExpanded_no_guaranteeing_strategy := rfl
example : @observationArena_each_state_has_a_winning_action_from_core = @AdversarialRepair.observationArena_each_state_has_a_winning_action := rfl
example : @observationArena_no_observation_policy_wins_both_from_core = @AdversarialRepair.observationArena_no_observation_policy_wins_both := rfl
example : @observationArena_no_common_action_from_core = @AdversarialRepair.observationArena_no_common_action := rfl

end CoreGamesBridge

#print axioms CoreGamesBridge.winning_is_least_fixed_point_from_core
#print axioms CoreGamesBridge.memoryless_wins_from_winning_from_core
#print axioms CoreGamesBridge.win_iff_strategy_within_from_core
#print axioms CoreGamesBridge.losingRegion_is_greatest_obstruction_from_core
#print axioms CoreGamesBridge.winning_mono_adds_actions_from_core
#print axioms CoreGamesBridge.observationArena_no_observation_policy_wins_both_from_core
#print axioms CoreGamesBridge.toFinsetArena_not_injective
