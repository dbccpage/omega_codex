import WitnessedDifference.IdentificationObstruction

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/CarryingMapObstruction.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# Carrying maps along changes without removal, and the split number

Source: legacy repository H3V7N5QF, full revision e38945d146faaa2c60dcae96cb6b6c6c5123bf38, paths
`lean4/Second/Carry.lean` (`Step3.carries`, `Reach3.carries`, `Reach3.obstruction_persists`,
`Reach3.identify_images_obstructed`, `Reach3.split_mono`), `lean4/Second/Step.lean`
(`Step3`, `Step3.ne_remove`) and `lean4/Second/Answers.lean`
(`removal_answer_outcome_unreachable`). The sources use Mathlib (`Finset`); this module is a
Lean 4.33 core-only restatement on lists.

Layer: structural obstruction (persistence of a loop obstruction along a change system, and a
bound that does not decrease). Not an operational specification, not a performed witnessing.

Carrier (admitted choice). A state `St` has a term list `T`, an assertion list `A` of pairs
of `Nat`, and two names `a`, `b` of `Nat`; `x r y` is asserted when `(x, y) ∈ A`. Equality of
states is used only for the outcome in `removal_answer_unreachable`; the removal of an assertion is a relation (`Removes`) stated by
membership, so list order and repetition do not matter. The change system `Step3` has three
changes without removal: add a new term, add a new assertion between two different present
terms, identify two present terms between which nothing is asserted (`identify` replaces `v`
by `u` everywhere, drops `v` from the terms and carries the names). `Reach s t` is a finite
sequence of such changes; the number of changes is not recorded (the legacy index is dropped).

Content. `Carries q s t` says `q` sends terms to terms, asserted pairs to asserted pairs and
names to names. Every change (`Step3.carries`) and so every sequence (`Reach.carries`) has a
carrying map. Consequences: a legal state stays legal along a sequence and conversely a loop
never disappears (`Reach.legal_iff`, `no_return_to_legal`); an asserted pair `u r v` keeps
the images related (`obstruction_persists`) so identifying the images is still obstructed
(`identify_images_obstructed`, via `identification_obstructed_iff` of the imported module);
no change equals a removal (`Step3.ne_remove`), and the outcome of removing `a r b` and then
identifying `a` and `b` is reached by no sequence (`removal_answer_unreachable`).

Split number. Task: split the colours of terms into classes so that no asserted pair lies
inside one class. Comparison class: colourings `c : Nat → Fin k`. Cost measure: `k`. Admission:
as in the legacy, the colouring is defined on all of `Nat` (not only on the terms present); only
the endpoints of asserted pairs matter, so this is the same as colouring the endpoints. `Split s k`
states that a `k`-colouring exists, and `split_mono` states: a `k`-split of the later state gives
a `k`-split of the earlier. `least_split_mono` states that if `k` is least for `s` and `k'` is
least for `t` then `k ≤ k'` (a lower-bound statement over the colourings, no search is defined).
`split_zero_false` states that `Split s 0` never holds, so the least number is at least 1.

Admissions, by name: `S0_lean_core_host`; `M3_step_history_dynamics` (the change system
`Step3` and `Reach` as given step histories); `DecidableEq Nat` inside `merge`; the chosen
carrier above; the colouring of all of `Nat`.

Negative fixtures (decided or explicit witnesses): `fixture_split_rises` (a path is
2-split, adding the closing pair makes it need 3, so the later state may need strictly more
and the direction of `split_mono` cannot be reversed); `fixture_removal_lowers_split` (a
removal lowers the split number, so `split_mono` is false for a change system with removal);
`fixture_removal_reachable_without_pair` (if `a r b` is not asserted, the removal-answer
outcome is reached, so the asserted hypothesis of `removal_answer_unreachable` is needed);
`fixture_instance` (the hypotheses of the persistence theorems are jointly satisfiable);
`fixture_least_split` (the hypotheses of `least_split_mono` are jointly satisfiable).

Differences from the legacy: finite sets replaced by lists and extensional `Removes`;
`ne_remove` is stated over `Removes` for every `p` (the legacy removes by `Finset.erase`);
`Reach` has no step count; `Reach.legal` and `no_return_to_legal` are stated here as the
content of "only removal restores" for this system. The source's start-legal hypothesis is dropped from `identify_images_obstructed` and
`removal_answer_unreachable` (never read); `identify_images_obstructed` concludes an `Image`
loop on `t.Rel` instead of the source's not-legal identification. Not carried: `names_apart`,
`arb_persists`, `bra_persists`, `two_terms`, `Reach3.legal`/`wf`/`nonempty`, `Step3.toStep`.
OPEN: a split lower bound by clique size.
-/

namespace WitnessedDifference.CarryingMapObstruction

open WitnessedDifference.IdentificationObstruction

/-- A state: terms, assertions between terms (numbers), and two names. -/
structure St where
  T : List Nat
  A : List (Nat × Nat)
  a : Nat
  b : Nat

/-- `x r y` is asserted in `s`. -/
def St.Rel (s : St) : Nat → Nat → Prop := fun x y => (x, y) ∈ s.A

/-- No `x r x` is asserted in `s`. -/
def St.Legal (s : St) : Prop := WitnessedDifference.IdentificationObstruction.Legal s.Rel

/-- Identify `u` and `v`: `v` is replaced by `u` everywhere and the names follow. -/
def St.identify (s : St) (u v : Nat) : St :=
  ⟨s.T.filter (fun z => z != v), s.A.map (fun p => (merge u v p.1, merge u v p.2)),
    merge u v s.a, merge u v s.b⟩

/-- `t` is `s` with the assertion `p` taken away (by membership, order is irrelevant). -/
def Removes (s t : St) (p : Nat × Nat) : Prop :=
  (∀ z, z ∈ t.T ↔ z ∈ s.T) ∧ (∀ q, q ∈ t.A ↔ q ∈ s.A ∧ q ≠ p) ∧ t.a = s.a ∧ t.b = s.b

/-- The changes without removal. -/
inductive Step3 : St → St → Prop
  | addTerm (s : St) (x : Nat) (hx : x ∉ s.T) : Step3 s ⟨x :: s.T, s.A, s.a, s.b⟩
  | addAssertion (s : St) (x y : Nat) (hx : x ∈ s.T) (hy : y ∈ s.T) (hxy : x ≠ y)
      (hnew : (x, y) ∉ s.A) : Step3 s ⟨s.T, (x, y) :: s.A, s.a, s.b⟩
  | identify (s : St) (u v : Nat) (hu : u ∈ s.T) (hv : v ∈ s.T) (huv : u ≠ v)
      (h1 : (u, v) ∉ s.A) (h2 : (v, u) ∉ s.A) : Step3 s (s.identify u v)

/-- A finite sequence of changes without removal. -/
inductive Reach : St → St → Prop
  | refl (s : St) : Reach s s
  | step {s t u : St} : Reach s t → Step3 t u → Reach s u

/-- `q` carries `s` to `t`: terms to terms, assertions to assertions, names to names. -/
structure Carries (q : Nat → Nat) (s t : St) : Prop where
  terms : ∀ x, x ∈ s.T → q x ∈ t.T
  asserted : ∀ x y, (x, y) ∈ s.A → (q x, q y) ∈ t.A
  name_a : q s.a = t.a
  name_b : q s.b = t.b

theorem Carries.id (s : St) : Carries (fun x => x) s s :=
  ⟨fun _ h => h, fun _ _ h => h, rfl, rfl⟩

theorem Carries.comp {q q' : Nat → Nat} {s t u : St} (h : Carries q s t)
    (h' : Carries q' t u) : Carries (fun x => q' (q x)) s u :=
  ⟨fun x hx => h'.terms _ (h.terms x hx), fun x y hxy => h'.asserted _ _ (h.asserted x y hxy),
    by rw [h.name_a, h'.name_a], by rw [h.name_b, h'.name_b]⟩

/-- Membership in the assertions of an identification is the image relation. -/
theorem mem_identify_iff (s : St) (u v x' y' : Nat) :
    (x', y') ∈ (s.identify u v).A ↔ Image (merge u v) s.Rel x' y' := by
  constructor
  · intro h
    obtain ⟨⟨x, y⟩, hp, he⟩ := List.mem_map.1 h
    injection he with h1 h2
    exact ⟨x, y, h1, h2, hp⟩
  · intro ⟨x, y, hx, hy, hR⟩
    exact List.mem_map.2 ⟨(x, y), hR, by subst hx; subst hy; rfl⟩

/-- One change carries its state to its outcome. -/
theorem Step3.carries {s t : St} (h : Step3 s t) : ∃ q, Carries q s t := by
  cases h with
  | addTerm x hx =>
    exact ⟨fun z => z, fun _ hz => List.mem_cons_of_mem _ hz, fun _ _ hp => hp, rfl, rfl⟩
  | addAssertion x y hx hy hxy hnew =>
    exact ⟨fun z => z, fun _ hz => hz, fun _ _ hp => List.mem_cons_of_mem _ hp, rfl, rfl⟩
  | identify u v hu hv huv h1 h2 =>
    refine ⟨merge u v, ?_, ?_, rfl, rfl⟩
    · intro x hx
      apply List.mem_filter.2
      refine ⟨?_, ?_⟩
      · unfold merge
        by_cases hxv : x = v
        · rw [if_pos hxv]; exact hu
        · rw [if_neg hxv]; exact hx
      · unfold merge
        by_cases hxv : x = v
        · rw [if_pos hxv]; simp [huv]
        · rw [if_neg hxv]; simp [hxv]
    · intro x y hxy
      exact (mem_identify_iff s u v _ _).2 ⟨x, y, rfl, rfl, hxy⟩

/-- A sequence of changes carries its start to its end. -/
theorem Reach.carries {s t : St} (h : Reach s t) : ∃ q, Carries q s t := by
  induction h with
  | refl => exact ⟨fun x => x, Carries.id s⟩
  | step _ st ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨q', hq'⟩ := st.carries
    exact ⟨fun x => q' (q x), hq.comp hq'⟩

/-- A loop in the start is a loop in the end of any sequence: no return to a legal state. -/
theorem no_return_to_legal {s t : St} (h : Reach s t) (hl : ∃ x, (x, x) ∈ s.A) :
    ¬ t.Legal := by
  obtain ⟨q, hq⟩ := h.carries
  obtain ⟨x, hx⟩ := hl
  exact fun hlegal => hlegal (q x) (hq.asserted x x hx)

/-- A change keeps a legal state legal. -/
theorem Step3.legal {s t : St} (h : Step3 s t) (hs : s.Legal) : t.Legal := by
  cases h with
  | addTerm x hx => exact hs
  | addAssertion x y hx hy hxy hnew =>
    intro z hz
    cases List.mem_cons.1 hz with
    | inl e =>
      injection e with e1 e2
      exact hxy (e1.symm.trans e2)
    | inr e => exact hs z e
  | identify u v hu hv huv h1 h2 =>
    intro z hz
    have hl := (identification_legal_iff hs u v).2 ⟨h1, h2⟩
    exact hl z ((mem_identify_iff s u v z z).1 hz)

/-- Along a sequence of changes without removal, legality of the start and of the end are
equivalent: a loop is never cleared, and no change creates one. -/
theorem Reach.legal_iff {s t : St} (h : Reach s t) : s.Legal ↔ t.Legal := by
  constructor
  · intro hs
    induction h with
    | refl => exact hs
    | step _ st ih => exact st.legal ih
  · intro ht x hx
    exact no_return_to_legal h ⟨x, hx⟩ ht

/-- If `u r v` is asserted, after any sequence the images of `u` and `v` are related. -/
theorem obstruction_persists {s t : St} (h : Reach s t) {u v : Nat} (huv : (u, v) ∈ s.A) :
    ∃ q, Carries q s t ∧ (q u, q v) ∈ t.A := by
  obtain ⟨q, hq⟩ := h.carries
  exact ⟨q, hq, hq.asserted u v huv⟩

/-- So identifying the images of `u` and `v` is still obstructed: some `x r x` is asserted
after that identification. The source also assumes the start legal; the derivation never reads
it, so it is dropped here. -/
theorem identify_images_obstructed {s t : St} (h : Reach s t) {u v : Nat}
    (huv : (u, v) ∈ s.A) :
    ∃ q, Carries q s t ∧ ∃ w, Image (merge (q u) (q v)) t.Rel w w := by
  obtain ⟨q, hq, hm⟩ := obstruction_persists h huv
  refine ⟨q, hq, merge (q u) (q v) (q u), q u, q v, rfl, ?_, hm⟩
  exact (merge_self_right (q u) (q v)).trans (merge_self_left (q u) (q v)).symm

/-- No change without removal has the outcome of removing an assertion (any `p`). -/
theorem Step3.ne_remove {s t : St} (h : Step3 s t) (p : Nat × Nat) : ¬ Removes s t p := by
  intro ⟨hT, hA, _, _⟩
  cases h with
  | addTerm x hx => exact hx ((hT x).1 (List.mem_cons_self ..))
  | addAssertion x y hx hy hxy hnew =>
    exact hnew (((hA (x, y)).1 (List.mem_cons_self ..)).1)
  | identify u v hu hv huv h1 h2 =>
    have hvt := (hT v).2 hv
    have := (List.mem_filter.1 hvt).2
    simp at this

/-- Two distinct names with `a r b` asserted stay distinct along a sequence. -/
theorem names_stay_apart {s t : St} (h : Reach s t) (hne : s.a ≠ s.b)
    (hab : (s.a, s.b) ∈ s.A) : t.a ≠ t.b := by
  induction h with
  | refl => exact hne
  | step hr st ih =>
    obtain ⟨q, hq⟩ := hr.carries
    have hm := hq.asserted _ _ hab
    rw [hq.name_a, hq.name_b] at hm
    cases st with
    | addTerm x hx => exact ih
    | addAssertion x y hx hy hxy hnew => exact ih
    | identify u v hu hv huv h1 h2 =>
      intro he
      cases merge_eq_merge ih he with
      | inl e => rw [e.1, e.2] at hm; exact h1 hm
      | inr e => rw [e.1, e.2] at hm; exact h2 hm

/-- The outcome of removing `a r b` and then identifying `a` and `b` is reached by no
sequence of changes without removal from a state asserting `a r b`. The source assumes the
start legal; here legality is not assumed (the case `a = b` is excluded by the removal). -/
theorem removal_answer_unreachable {s t : St} (hab : (s.a, s.b) ∈ s.A)
    (h : Reach s t) : ¬ ∃ r, Removes s r (s.a, s.b) ∧ t = r.identify s.a s.b := by
  intro ⟨r, ⟨_, hA, hra, hrb⟩, ht⟩
  have ea : merge s.a s.b r.a = s.a := by rw [hra]; exact merge_self_left _ _
  have eb : merge s.a s.b r.b = s.a := by rw [hrb]; exact merge_self_right _ _
  have hn : t.a = t.b := by
    rw [ht]
    exact ea.trans eb.symm
  by_cases hs : s.a = s.b
  · obtain ⟨q, hq⟩ := h.carries
    have hmem := hq.asserted _ _ hab
    rw [hq.name_a, hq.name_b, ht] at hmem
    obtain ⟨⟨x, y⟩, hp, he⟩ := List.mem_map.1 (show (_, _) ∈ (r.identify s.a s.b).A from hmem)
    injection he with h1 h2
    have hx : merge s.a s.b x = x := by
      unfold merge; by_cases hx : x = s.b <;> simp [hx, hs]
    have hy : merge s.a s.b y = y := by
      unfold merge; by_cases hy : y = s.b <;> simp [hy, hs]
    have e1 : x = s.a := by rw [← hx]; exact h1.trans ea
    have e2 : y = s.b := by rw [← hy]; exact (h2.trans eb).trans hs
    exact ((hA (x, y)).1 hp).2 (by rw [e1, e2])
  · exact names_stay_apart h hs hab hn

/-- `s` splits into `k` classes, no asserted pair inside a class. The colouring is of all
of `Nat`; only the endpoints of asserted pairs are tested. -/
def Split (s : St) (k : Nat) : Prop := ∃ c : Nat → Fin k, ∀ p ∈ s.A, c p.1 ≠ c p.2

/-- `k` is a least split number of `s`. -/
def LeastSplit (s : St) (k : Nat) : Prop := Split s k ∧ ∀ j, Split s j → k ≤ j

/-- A split of the outcome pulls back along a carrying map. -/
theorem Carries.split {q : Nat → Nat} {s t : St} (hq : Carries q s t) {k : Nat}
    (h : Split t k) : Split s k := by
  obtain ⟨c, hc⟩ := h
  exact ⟨fun x => c (q x), fun p hp => hc _ (hq.asserted p.1 p.2 hp)⟩

/-- A `k`-split of the later state is a `k`-split of the earlier one. -/
theorem split_mono {s t : St} (h : Reach s t) {k : Nat} (ht : Split t k) : Split s k :=
  let ⟨_, hq⟩ := h.carries
  hq.split ht

/-- Least split numbers never decrease along a sequence. -/
theorem least_split_mono {s t : St} (h : Reach s t) {k k' : Nat} (hs : LeastSplit s k)
    (ht : LeastSplit t k') : k ≤ k' :=
  hs.2 k' (split_mono h ht.1)

/-- No colouring into zero classes exists, so every least split number is at least 1. -/
theorem split_zero_false (s : St) : ¬ Split s 0 :=
  fun ⟨c, _⟩ => (c 0).elim0

/-- A path on three terms. -/
def path : St := ⟨[0, 1, 2], [(0, 1), (1, 2)], 0, 1⟩

/-- The path with the closing pair added. -/
def tri : St := ⟨[0, 1, 2], [(0, 2), (0, 1), (1, 2)], 0, 1⟩

theorem step_path_tri : Step3 path tri :=
  Step3.addAssertion path 0 2 (by decide) (by decide) (by decide) (by decide)

/-- A path is 2-split, the closed triangle is not, and needs 3: the split number can rise. -/
theorem fixture_split_rises : Split path 2 ∧ ¬ Split tri 2 ∧ Split tri 3 := by
  refine ⟨⟨fun n => ⟨n % 2, Nat.mod_lt _ (by decide)⟩, ?_⟩, ?_, ⟨fun n => ⟨n % 3, Nat.mod_lt _ (by decide)⟩, ?_⟩⟩
  · intro p hp
    simp only [path, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> decide
  · intro ⟨c, hc⟩
    have h02 := hc (0, 2) (by decide)
    have h01 := hc (0, 1) (by decide)
    have h12 := hc (1, 2) (by decide)
    have key : ∀ a b d : Fin 2, a ≠ b → b ≠ d → a ≠ d → False := by decide
    exact key _ _ _ h01 h12 h02
  · intro p hp
    simp only [tri, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide

/-- Removing the closing pair lowers the split number: the claim of `split_mono` is false for a
system with removal. -/
theorem fixture_removal_lowers_split :
    Removes tri path (0, 2) ∧ Split path 2 ∧ ¬ Split tri 2 := by
  refine ⟨⟨fun z => Iff.rfl, ?_, rfl, rfl⟩, fixture_split_rises.1, fixture_split_rises.2.1⟩
  intro q
  simp only [path, tri, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h
    rcases h with rfl | rfl <;> simp
  · intro ⟨h, hne⟩
    rcases h with h | h | h
    · exact absurd h hne
    · exact Or.inl h
    · exact Or.inr h

/-- The path has least split number 2. -/
theorem least_split_path : LeastSplit path 2 := by
  refine ⟨fixture_split_rises.1, fun j ⟨c, hc⟩ => Nat.ge_of_not_lt fun hj => ?_⟩
  have h01 := hc (0, 1) (by decide)
  apply h01
  apply Fin.ext
  have e0 := (c 0).2
  have e1 := (c 1).2
  show (c 0).val = (c 1).val
  omega

/-- The triangle has least split number 3. -/
theorem least_split_tri : LeastSplit tri 3 := by
  refine ⟨fixture_split_rises.2.2, fun j ⟨c, hc⟩ => Nat.ge_of_not_lt fun hj => ?_⟩
  have h01 := hc (0, 1) (by decide)
  have h12 := hc (1, 2) (by decide)
  have h02 := hc (0, 2) (by decide)
  have e0 := (c 0).2
  have e1 := (c 1).2
  have e2 := (c 2).2
  have n01 : (c 0).val ≠ (c 1).val := fun e => h01 (Fin.ext e)
  have n12 : (c 1).val ≠ (c 2).val := fun e => h12 (Fin.ext e)
  have n02 : (c 0).val ≠ (c 2).val := fun e => h02 (Fin.ext e)
  omega

/-- The hypotheses of `least_split_mono` are met: path and triangle with their least numbers
2 and 3, and a sequence from one to the other. -/
theorem fixture_least_split : Reach path tri ∧ LeastSplit path 2 ∧ LeastSplit tri 3 :=
  ⟨Reach.step (Reach.refl _) step_path_tri, least_split_path, least_split_tri⟩

/-- A state with a pair `0 r 1` asserted. -/
def stateA : St := ⟨[0, 1, 2], [(0, 1)], 0, 1⟩

/-- The same terms with nothing asserted. -/
def stateN : St := ⟨[0, 1], [], 0, 1⟩

/-- The hypotheses of the persistence theorems are jointly satisfiable: `stateA` is legal,
asserts `a r b`, and is followed by a step to `stateA` identified at `0` and `2`. (The split
hypotheses are met by `least_split_path`, `least_split_tri`, `fixture_least_split`.) -/
theorem fixture_instance :
    stateA.Legal ∧ (stateA.a, stateA.b) ∈ stateA.A ∧ Step3 stateA (stateA.identify 0 2) ∧
      Reach stateA (stateA.identify 0 2) := by
  have st : Step3 stateA (stateA.identify 0 2) :=
    Step3.identify stateA 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨?_, by decide, st, Reach.step (Reach.refl _) st⟩
  intro x hx
  simp only [St.Rel, stateA, List.mem_cons, List.not_mem_nil, or_false] at hx
  injection hx with h1 h2
  exact absurd (h1.symm.trans h2) (by decide)

/-- Without `a r b` asserted the removal-answer outcome is reached. -/
theorem fixture_removal_reachable_without_pair :
    Removes stateN stateN (stateN.a, stateN.b) ∧
      Reach stateN (stateN.identify stateN.a stateN.b) := by
  refine ⟨⟨fun _ => Iff.rfl, ?_, rfl, rfl⟩, ?_⟩
  · intro q
    simp only [stateN, List.not_mem_nil, false_iff]
    exact fun h => h.1
  · exact Reach.step (Reach.refl _)
      (Step3.identify stateN 0 1 (by decide) (by decide) (by decide) (by decide) (by decide))

end WitnessedDifference.CarryingMapObstruction
