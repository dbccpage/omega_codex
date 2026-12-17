/-!
# ANA-666 differential audit, worker D (F + G)

AuthorityEffect: None. GenesisEffect: None. No push, no dormant minting.

Compact Init-level reconstruction of distinctions that the attachments state
but do not jointly prove in one standalone core module:

(F) AlephExternal seeds: unrestricted rewrite reachability (Seed 9 shape),
    loss of persistent obstructions once removal is admitted vs persistence
    under a refusal law (Seed 2 shape), colliding writing vs term
    identification (Seed 11 `determinesRel`), typed `LeftWriting` residuals
    after erasure (Seed 14), observational collision vs ontological
    identification.

(G) Repair / lift / refusal / exhaustion: carrier+demand preservation,
    repair-in-algebra vs extend-report vs extend-constructors, lawful
    lift+retraction, certified exhaustion vs budget exhaustion vs pending
    vs typed refusal, zero budget ≠ no repair, obstruction ≠ refutation of
    all refinements, retraction ≠ dynamics commutation, self-reported
    receipt ≠ authority, gate soundness lives in the soundness field
    (`futureGate`/`word_replay`/`no_false_acceptance` shape), kernel and
    refusal agreement as definitional agreement only, `repair_breaks_step`,
    `no_largest`, `no_natural_representative` shapes.

This is a reconstruction on a declared finite substrate, NOT the owners'
modules: no `FutureTable`, no 36-payload wire, no `DiffInterface.ThreePoint`,
no Mathlib `Finset`/`Equiv.Perm` seed substrate. Statements that transfer are
named in REPORT.md; axiom profiles of the owners do not transfer by analogy.

Lean 4.33.0 core only. No sorry / admit / new axioms / Mathlib / floats.
-/

set_option autoImplicit false

namespace WorkD

/-! ## F.1 Substrate: terms `0 .. n-1`, atoms over two relations -/

inductive Rel where
  | r
  | s
  deriving DecidableEq, Repr, BEq

structure Atom where
  rel : Rel
  x : Nat
  y : Nat
  deriving DecidableEq, Repr, BEq

structure St where
  n : Nat
  A : List Atom
  deriving DecidableEq, Repr

def St.WF (G : St) : Prop := ∀ a ∈ G.A, a.x < G.n ∧ a.y < G.n

/-- Irreflexive refusal law as a state predicate: no loop atom. -/
def St.Legal (G : St) : Prop := ∀ a ∈ G.A, a.x ≠ a.y

/-- Identification map (Seed 14 shape): `y` is written `x`, later terms shift. -/
def idMap (x y t : Nat) : Nat :=
  if t = y then x else if y < t then t - 1 else t

def mapAtom (q : Nat → Nat) (a : Atom) : Atom := ⟨a.rel, q a.x, q a.y⟩

def St.identify (G : St) (x y : Nat) : St :=
  ⟨G.n - 1, G.A.map (mapAtom (idMap x y))⟩

def del : Atom → List Atom → List Atom
  | _, [] => []
  | a, b :: bs => if a = b then bs else b :: del a bs

def St.remove (G : St) (a : Atom) : St := ⟨G.n, del a G.A⟩

/-- Unrestricted step (Seed 9 shape): add term, add atom, REMOVE atom,
    identify terms. No refusal law, no protected names. -/
inductive Step : St → St → Prop where
  | addTerm (G : St) : Step G ⟨G.n + 1, G.A⟩
  | add (G : St) (a : Atom) (hx : a.x < G.n) (hy : a.y < G.n) :
      Step G ⟨G.n, a :: G.A⟩
  | remove (G : St) (a : Atom) (h : a ∈ G.A) : Step G (G.remove a)
  | identify (G : St) (x y : Nat) (hx : x < G.n) (hy : y < G.n) (hxy : x < y) :
      Step G (G.identify x y)

inductive Reach : St → St → Prop where
  | refl (G : St) : Reach G G
  | step {G H K : St} : Reach G H → Step H K → Reach G K

theorem Reach.trans {G H K : St} (h₁ : Reach G H) (h₂ : Reach H K) : Reach G K := by
  induction h₂ with
  | refl => exact h₁
  | step _ st ih => exact Reach.step ih st

theorem Reach.cons {G H K : St} (st : Step G H) (h : Reach H K) : Reach G K :=
  (Reach.step (Reach.refl G) st).trans h

/-! ## F.2 Unrestricted reachability collapses (Seed 9 criterion) -/

theorem reach_remove_all (n : Nat) : ∀ A : List Atom, Reach ⟨n, A⟩ ⟨n, []⟩
  | [] => Reach.refl _
  | a :: l => by
      have st := Step.remove ⟨n, a :: l⟩ a (List.mem_cons_self)
      have he : (⟨n, a :: l⟩ : St).remove a = ⟨n, l⟩ := by simp [St.remove, del]
      rw [he] at st
      exact Reach.cons st (reach_remove_all n l)

theorem reach_add_atoms (n : Nat) :
    ∀ A : List Atom, (∀ a ∈ A, a.x < n ∧ a.y < n) → Reach ⟨n, []⟩ ⟨n, A⟩
  | [], _ => Reach.refl _
  | a :: l, hw =>
      (reach_add_atoms n l (fun b hb => hw b (List.mem_cons_of_mem a hb))).trans
        (Reach.step (Reach.refl _) (Step.add ⟨n, l⟩ a
          (hw a (List.mem_cons_self)).1 (hw a (List.mem_cons_self)).2))

theorem reach_add_terms (n : Nat) : ∀ k, Reach ⟨n, []⟩ ⟨n + k, []⟩
  | 0 => Reach.refl _
  | k + 1 =>
      (reach_add_terms n k).trans
        (Reach.step (Reach.refl _) (Step.addTerm ⟨n + k, []⟩))

/-- Identify down on the empty atom list: `m + d` terms to `m ≥ 1` terms. -/
theorem reach_down_terms (m : Nat) (hm : 1 ≤ m) :
    ∀ d, Reach ⟨m + d, []⟩ ⟨m, []⟩
  | 0 => Reach.refl _
  | d + 1 =>
      Reach.cons
        (Step.identify ⟨m + (d + 1), []⟩ 0 1 (by show (0:Nat) < m + (d + 1); omega) (by show (1:Nat) < m + (d + 1); omega) (by omega))
        (reach_down_terms m hm d)

theorem reach_adjust {s t : Nat} (_hs : 0 < s) (ht : 0 < t) :
    Reach ⟨s, []⟩ ⟨t, []⟩ := by
  rcases Nat.le_total s t with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact reach_add_terms s k
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    -- s = t + d
    rw [hd]
    exact reach_down_terms t ht d

/-- Seed 9 shape: any two well-formed nonempty states reach each other;
    the empty state reaches every well-formed state. -/
theorem unrestricted_reach {G H : St} (hG : G.WF) (hH : H.WF)
    (h : G.n = 0 ∨ 0 < H.n) : Reach G H := by
  obtain ⟨gn, gA⟩ := G
  obtain ⟨hn, hA⟩ := H
  rcases h with rfl | hpos
  · have hgA : gA = [] := by
      cases gA with
      | nil => rfl
      | cons a l => exact absurd (hG a (List.mem_cons_self)).1 (Nat.not_lt_zero _)
    subst hgA
    have h1 := reach_add_terms 0 hn
    simp only [Nat.zero_add] at h1
    exact h1.trans (reach_add_atoms hn hA hH)
  · by_cases hgn : gn = 0
    · subst hgn
      have hgA : gA = [] := by
        cases gA with
        | nil => rfl
        | cons a l => exact absurd (hG a (List.mem_cons_self)).1 (Nat.not_lt_zero _)
      subst hgA
      have h1 := reach_add_terms 0 hn
      simp only [Nat.zero_add] at h1
      exact h1.trans (reach_add_atoms hn hA hH)
    · exact ((reach_remove_all gn gA).trans
        (reach_adjust (Nat.pos_of_ne_zero hgn) hpos)).trans
        (reach_add_atoms hn hA hH)

theorem step_preserves_nonempty {G H : St} (h : Step G H) (hG : 0 < G.n) :
    0 < H.n := by
  cases h with
  | addTerm => show 0 < G.n + 1; omega
  | add => exact hG
  | remove => exact hG
  | identify x y hx hy hxy =>
      show 0 < G.n - 1
      exact Nat.sub_pos_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le x) hxy)) hy)

theorem nonempty_never_reaches_empty {G H : St} (h : Reach G H)
    (hG : 0 < G.n) : 0 < H.n := by
  induction h with
  | refl => exact hG
  | step _ st ih => exact step_preserves_nonempty st ih

/-- Exact criterion: reachability fails only nonempty → empty.
    In particular there is NO persistent obstruction among nonempty
    well-formed states once removal is admitted. -/
theorem unrestricted_reach_iff {G H : St} (hG : G.WF) (hH : H.WF) :
    Reach G H ↔ (0 < G.n → 0 < H.n) := by
  constructor
  · intro h hpos
    exact nonempty_never_reaches_empty h hpos
  · intro h
    by_cases hgn : G.n = 0
    · exact unrestricted_reach hG hH (Or.inl hgn)
    · exact unrestricted_reach hG hH
        (Or.inr (h (Nat.pos_of_ne_zero hgn)))

/-- 2-step cycle at every nonempty well-formed state (Seed 9 `cycle2_9`
    shape): add a fresh term, identify it back into term 0. WF atoms avoid
    the fresh index, so they are fixed. The empty state has no such cycle:
    it is the sole irreversibility. -/
theorem idMap_fresh {n t : Nat} (ht : t < n) : idMap 0 n t = t := by
  unfold idMap
  rw [if_neg (by omega), if_neg (by omega)]

theorem cycle2 {G : St} (hG : G.WF) (hpos : 0 < G.n) :
    ∃ H, Step G H ∧ Step H G := by
  obtain ⟨gn, gA⟩ := G
  refine ⟨⟨gn + 1, gA⟩, Step.addTerm _, ?_⟩
  have key : ∀ A : List Atom, (∀ a ∈ A, a.x < gn ∧ a.y < gn) →
      A.map (mapAtom (idMap 0 gn)) = A := by
    intro A
    induction A with
    | nil => intro _; rfl
    | cons a l ih =>
        intro hw
        have ha := hw a List.mem_cons_self
        have ih' := ih (fun b hb => hw b (List.mem_cons_of_mem a hb))
        simp only [List.map_cons, ih']
        obtain ⟨rel, x, y⟩ := a
        simp [mapAtom, idMap_fresh ha.1, idMap_fresh ha.2]
  have hmap : gA.map (mapAtom (idMap 0 gn)) = gA := key gA hG
  have st := Step.identify ⟨gn + 1, gA⟩ 0 gn (by show (0:Nat) < gn + 1; omega) (by show gn < gn + 1; omega) hpos
  have he : (⟨gn + 1, gA⟩ : St).identify 0 gn = ⟨gn, gA⟩ := by
    simp [St.identify, hmap]
  rw [he] at st
  exact st

/-! ## F.3 Refusal law restores persistence; removal destroys it -/

/-- Refused step (Seed 2 shape): no removal, no loop atom added, no
    identifying endpoints of an asserted atom (either direction). -/
inductive StepNR : St → St → Prop where
  | addTerm (G : St) : StepNR G ⟨G.n + 1, G.A⟩
  | add (G : St) (a : Atom) (hx : a.x < G.n) (hy : a.y < G.n) (hxy : a.x ≠ a.y) :
      StepNR G ⟨G.n, a :: G.A⟩
  | identify (G : St) (x y : Nat) (hx : x < G.n) (hy : y < G.n) (hxy : x < y)
      (h1 : ∀ a ∈ G.A, ¬ (a.x = x ∧ a.y = y))
      (h2 : ∀ a ∈ G.A, ¬ (a.x = y ∧ a.y = x)) :
      StepNR G (G.identify x y)

inductive ReachNR : St → St → Prop where
  | refl (G : St) : ReachNR G G
  | step {G H K : St} : ReachNR G H → StepNR H K → ReachNR G K

/-- Carrying map: every asserted atom survives, relabelled by `q`. -/
def Carries (q : Nat → Nat) (G H : St) : Prop :=
  ∀ a ∈ G.A, mapAtom q a ∈ H.A

theorem mapAtom_comp (q₂ q₁ : Nat → Nat) (a : Atom) :
    mapAtom (fun t => q₂ (q₁ t)) a = mapAtom q₂ (mapAtom q₁ a) := rfl

theorem stepNR_carries {G H : St} (h : StepNR G H) : ∃ q, Carries q G H := by
  cases h with
  | addTerm => exact ⟨id, fun a ha => ha⟩
  | add a hx hy hxy =>
      exact ⟨id, fun b hb => List.mem_cons_of_mem a hb⟩
  | identify x y hx hy hxy h1 h2 =>
      refine ⟨idMap x y, fun a ha => ?_⟩
      exact List.mem_map_of_mem ha

theorem reachNR_carries {G H : St} (h : ReachNR G H) : ∃ q, Carries q G H := by
  induction h with
  | refl => exact ⟨id, fun a ha => ha⟩
  | step _ st ih =>
      obtain ⟨q₁, hq₁⟩ := ih
      obtain ⟨q₂, hq₂⟩ := stepNR_carries st
      refine ⟨fun t => q₂ (q₁ t), fun a ha => ?_⟩
      rw [mapAtom_comp]
      exact hq₂ _ (hq₁ a ha)

/-- Persistent obstruction under refusal: an asserted atom's image is
    asserted at every refused-reachable state. -/
theorem obstruction_persists_NR {G H : St} (h : ReachNR G H)
    {a : Atom} (ha : a ∈ G.A) :
    ∃ q, mapAtom q a ∈ H.A := by
  obtain ⟨q, hq⟩ := reachNR_carries h
  exact ⟨q, hq a ha⟩

/-- If the end state is legal, the images of a legal atom's endpoints
    stay apart: the obstruction cannot be identified away. -/
theorem obstruction_images_apart_NR {G H : St} (h : ReachNR G H)
    (hH : H.Legal) {a : Atom} (ha : a ∈ G.A) :
    ∃ q, mapAtom q a ∈ H.A ∧ q a.x ≠ q a.y := by
  obtain ⟨q, hq⟩ := obstruction_persists_NR h ha
  exact ⟨q, hq, hH _ hq⟩

/-- The same obstruction is NOT persistent once removal is admitted:
    remove `r 0 1`, then identify 0 and 1, reaching a legal one-term
    state with no atoms. This is the exact price of dropping refusal. -/
def obstructed : St := ⟨2, [⟨Rel.r, 0, 1⟩]⟩

theorem obstruction_lost_with_removal :
    Reach obstructed ⟨1, []⟩ ∧ (⟨1, []⟩ : St).Legal ∧ obstructed.Legal := by
  refine ⟨?_, ?_, ?_⟩
  · have st1 := Step.remove obstructed ⟨Rel.r, 0, 1⟩ (by
      show (⟨Rel.r, 0, 1⟩ : Atom) ∈ [⟨Rel.r, 0, 1⟩]
      exact List.mem_cons_self)
    have he1 : obstructed.remove ⟨Rel.r, 0, 1⟩ = ⟨2, []⟩ := by
      simp [obstructed, St.remove, del]
    rw [he1] at st1
    have st2 := Step.identify ⟨2, []⟩ 0 1 (by decide) (by decide) (by decide)
    have he2 : (⟨2, []⟩ : St).identify 0 1 = ⟨1, []⟩ := by
      simp [St.identify]
    rw [he2] at st2
    exact (Reach.step (Reach.refl _) st1).trans (Reach.step (Reach.refl _) st2)
  · intro a ha; cases ha
  · intro a ha
    have : a = ⟨Rel.r, 0, 1⟩ := by
      simpa [obstructed] using ha
    rw [this]; decide

/-- No refused sequence performs that clearing: every refused-reachable
    state from `obstructed` still asserts an `r`-atom with apart endpoints
    if legal, in particular it is never `⟨1, []⟩` while legal... in fact
    never atom-free at all. -/
theorem obstruction_never_cleared_NR {H : St} (h : ReachNR obstructed H) :
    H.A ≠ [] := by
  obtain ⟨q, hq⟩ := obstruction_persists_NR h
    (a := ⟨Rel.r, 0, 1⟩) (by
      show (⟨Rel.r, 0, 1⟩ : Atom) ∈ [⟨Rel.r, 0, 1⟩]
      exact List.mem_cons_self)
  intro hempty
  rw [hempty] at hq
  cases hq

/-! ## F.4 Colliding writing vs term identification (Seed 11) -/

def count : List Atom → Rel → Nat → Nat → Nat
  | [], _, _, _ => 0
  | a :: l, q, x, y =>
      (if a.rel = q ∧ a.x = x ∧ a.y = y then 1 else 0) + count l q x y

def mult (G : St) (q : Rel) (x y : Nat) : Nat := count G.A q x y

/-- Seed 11 `determinesRel`: multiplicity depends only on the written
    letter pair. Failure is an observational obstruction. -/
def determinesRel (G : St) (w : Nat → Nat) (q : Rel) : Prop :=
  ∀ L K x y x' y',
    x < G.n → y < G.n → x' < G.n → y' < G.n →
    w x = L → w y = K → w x' = L → w y' = K →
    mult G q x y = mult G q x' y'

def determines (G : St) (w : Nat → Nat) : Prop := ∀ q, determinesRel G w q

def injOn (w : Nat → Nat) (n : Nat) : Prop :=
  ∀ x y, x < n → y < n → w x = w y → x = y

def collide : Nat → Nat := fun _ => 0

def twoBetween : St := ⟨2, [⟨Rel.r, 0, 1⟩]⟩
def twoBetweenS : St := ⟨2, [⟨Rel.s, 0, 1⟩]⟩

theorem inj_determines {G : St} {w : Nat → Nat} (h : injOn w G.n) :
    determines G w := by
  intro q L K x y x' y' hx hy hx' hy' hL hK hL' hK'
  have hxeq : x = x' := h x x' hx hx' (hL.trans hL'.symm)
  have hyeq : y = y' := h y y' hy hy' (hK.trans hK'.symm)
  subst hxeq; subst hyeq; rfl

theorem twoBetween_not_determines_r :
    ¬ determinesRel twoBetween collide Rel.r := by
  intro h
  have h01 := h 0 0 0 1 0 0 (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl
  -- mult r 0 1 = 1, mult r 0 0 = 0
  have e1 : mult twoBetween Rel.r 0 1 = 1 := by decide
  have e0 : mult twoBetween Rel.r 0 0 = 0 := by decide
  rw [e1, e0] at h01
  exact Nat.one_ne_zero h01

theorem twoBetween_determines_s :
    determinesRel twoBetween collide Rel.s := by
  intro L K x y x' y' _ _ _ _ _ _ _ _
  have e : ∀ u v, mult twoBetween Rel.s u v = 0 := by
    intro u v
    show count [⟨Rel.r, 0, 1⟩] Rel.s u v = 0
    simp [count]
  rw [e, e]

/-- Observational collision is not ontological identification: the writing
    collides, the terms stay two and distinct, no decoder for the demand
    `x ↦ mult r x 1` factors through the writing, yet the state is
    untouched. Identifying instead drops a term and creates a loop. -/
theorem writing_not_identify :
    twoBetween.n = 2 ∧ (0 : Nat) ≠ 1 ∧ collide 0 = collide 1 ∧
    ¬ determinesRel twoBetween collide Rel.r ∧
    (twoBetween.identify 0 1).n = 1 ∧
    ¬ (twoBetween.identify 0 1).Legal ∧
    ¬ ∃ d : Nat → Nat, ∀ x, mult twoBetween Rel.r x 1 = d (collide x) := by
  refine ⟨rfl, by decide, rfl, twoBetween_not_determines_r, rfl, ?_, ?_⟩
  · intro hlegal
    have hA : (twoBetween.identify 0 1).A = [⟨Rel.r, 0, 0⟩] := rfl
    have hmem : (⟨Rel.r, 0, 0⟩ : Atom) ∈ (twoBetween.identify 0 1).A := by
      rw [hA]; exact List.mem_cons_self
    exact hlegal _ hmem rfl
  · rintro ⟨d, hd⟩
    have h0 := hd 0
    have h1 := hd 1
    have e0 : mult twoBetween Rel.r 0 1 = 1 := by decide
    have e1 : mult twoBetween Rel.r 1 1 = 0 := by decide
    rw [e0] at h0
    rw [e1] at h1
    -- collide 0 = collide 1 = 0, so d 0 is both 1 and 0
    exact Nat.one_ne_zero (h0.trans h1.symm)

/-- The same colliding writing over the `s`-state DOES determine `r`:
    collision alone is not the obstruction; collision + demand is. -/
theorem collision_alone_not_obstruction :
    collide 0 = collide 1 ∧ determinesRel twoBetweenS collide Rel.r := by
  refine ⟨rfl, ?_⟩
  intro L K x y x' y' _ _ _ _ _ _ _ _
  have e : ∀ u v, mult twoBetweenS Rel.r u v = 0 := by
    intro u v
    show count [⟨Rel.s, 0, 1⟩] Rel.r u v = 0
    simp [count]
  rw [e, e]

/-! ## F.5 Typed residuals after erasure (Seed 14 `LeftWriting`) -/

/-- Seed 14 leftover: nothing, a relation-free pair, or a merge tag.
    Neither an `r`-assertion nor an `s`-assertion. -/
inductive LeftWriting where
  | nothing
  | pair (x y : Nat)
  | merge (u : Nat)
  deriving DecidableEq, Repr, BEq

inductive AssertionWord where
  | xry
  | xsy
  deriving DecidableEq, Repr

def asAssertion : LeftWriting → Option AssertionWord := fun _ => none

theorem leftover_not_assertion (L : LeftWriting) : asAssertion L = none := rfl

def leftoverOfRemove (_q : Rel) (x y : Nat) : LeftWriting := .pair x y
def leftoverOfIdentify (u : Nat) : LeftWriting := .merge u

/-- The residual is typed and distinct from nothing/merge, but LOSSY:
    it does not read the erased relation, so `r`- and `s`-erasures have
    identical tagged results and no decoder recovers the relation. -/
theorem leftover_typed_but_lossy :
    leftoverOfRemove Rel.r 0 1 = leftoverOfRemove Rel.s 0 1 ∧
    leftoverOfRemove Rel.r 0 1 ≠ LeftWriting.nothing ∧
    leftoverOfRemove Rel.r 0 1 ≠ leftoverOfIdentify 0 ∧
    ¬ ∃ d : LeftWriting → Rel,
        d (leftoverOfRemove Rel.r 0 1) = Rel.r ∧
        d (leftoverOfRemove Rel.s 0 1) = Rel.s := by
  refine ⟨rfl, by decide, by decide, ?_⟩
  rintro ⟨d, hr, hs⟩
  rw [show leftoverOfRemove Rel.r 0 1 = leftoverOfRemove Rel.s 0 1 from rfl] at hr
  rw [hr] at hs
  cases hs

/-- Erasure with residual, concretely: removing the loop atom from the
    `r`-state and from the `s`-state yields the same state and the same
    residual. The residual records THAT a pair was erased, not WHAT. -/
theorem erasure_residual_collision :
    (⟨1, [⟨Rel.r, 0, 0⟩]⟩ : St).remove ⟨Rel.r, 0, 0⟩ =
      (⟨1, [⟨Rel.s, 0, 0⟩]⟩ : St).remove ⟨Rel.s, 0, 0⟩ ∧
    leftoverOfRemove Rel.r 0 0 = leftoverOfRemove Rel.s 0 0 := by
  constructor
  · simp [St.remove, del]
  · rfl


/-! ## G.1 Carrier, demand, obstruction, repair axes -/

/-- Obstruction for a FIXED report: collision with unequal demand. -/
def Obstruction {C R Q : Type} (π : C → R) (ν : C → Q) (a b : C) : Prop :=
  π a = π b ∧ ν a ≠ ν b

theorem obstruction_blocks_same_report {C R Q : Type} {π : C → R} {ν : C → Q}
    {a b : C} (o : Obstruction π ν a b) :
    ¬ ∃ d : R → Q, ∀ x, ν x = d (π x) := by
  rintro ⟨d, hd⟩
  exact o.2 ((hd a).trans (by rw [o.1]; exact (hd b).symm))

/-- Admitted constructor algebra: decoder predicate + report continuation.
    Carrier `C` and demand `ν` are fixed by the types; a repair witness
    cannot silently change either. -/
structure AdmittedAlgebra (C R Q : Type) where
  D : (R → Q) → Prop
  continuation : (C → R) → Prop

structure RepairWitness {C R Q : Type} (A : AdmittedAlgebra C R Q)
    (ν : C → Q) where
  p : C → R
  d : R → Q
  pOK : A.continuation p
  dOK : A.D d
  factors : ∀ x, ν x = d (p x)

theorem repaired_separates {C R Q : Type} {A : AdmittedAlgebra C R Q}
    {π : C → R} {ν : C → Q} {a b : C}
    (w : RepairWitness A ν) (o : Obstruction π ν a b) : w.p a ≠ w.p b := by
  intro hp
  exact o.2 ((w.factors a).trans (by rw [hp]; exact (w.factors b).symm))

/-- Obstruction does NOT refute all refinements: pairing the report with
    the demand always repairs, if that continuation is admitted. Hence
    exhaustion is only ever relative to an admitted algebra. -/
theorem obstruction_not_refute_all_refinements {C R Q : Type}
    (π : C → R) (ν : C → Q) :
    ∃ p : C → R × Q, ∃ d : R × Q → Q, ∀ x, ν x = d (p x) :=
  ⟨fun x => (π x, ν x), Prod.snd, fun _ => rfl⟩

def FactorsIn {C R Q : Type} (D : (R → Q) → Prop) (π : C → R) (ν : C → Q) :
    Prop :=
  ∃ d, D d ∧ ∀ x, ν x = d (π x)

/-- Extend-constructors axis: report already adequate, total decoder
    exists, but no ADMITTED decoder; enlarging `D` repairs with carrier,
    demand and report all unchanged. -/
theorem extend_constructors_axis :
    (∃ d : Bool → Bool, ∀ x, x = d x) ∧
    ¬ FactorsIn (fun d => d = fun _ => false) (fun b : Bool => b)
        (fun b : Bool => b) ∧
    FactorsIn (fun _ => True) (fun b : Bool => b) (fun b : Bool => b) := by
  refine ⟨⟨id, fun _ => rfl⟩, ?_, ⟨id, trivial, fun _ => rfl⟩⟩
  rintro ⟨d, hd_eq, hd⟩
  have h := hd true
  rw [hd_eq] at h
  change (true : Bool) = false at h
  cases h

/-- Extend-report axis: constructors unrestricted, report obstructed;
    refining the report repairs with carrier and demand unchanged.
    The two axes are independent; neither substitutes for the other. -/
theorem extend_report_axis :
    ¬ FactorsIn (fun _ => True) (fun _ : Bool => false) (fun b : Bool => b) ∧
    FactorsIn (fun _ => True) (fun b : Bool => b) (fun b : Bool => b) ∧
    Obstruction (fun _ : Bool => false) (fun b : Bool => b) false true := by
  refine ⟨?_, ⟨id, trivial, fun _ => rfl⟩, rfl, by decide⟩
  rintro ⟨d, -, hd⟩
  have h0 := hd false
  have h1 := hd true
  change (false : Bool) = d false at h0
  change (true : Bool) = d false at h1
  rw [← h0] at h1
  cases h1

/-! ## G.2 Certified exhaustion vs budget vs pending vs typed refusal -/

/-- Certified exhaustion: a proof over ALL admitted reports/decoders.
    Relative to `A` by construction. -/
def RepairExhausted {C R Q : Type} (A : AdmittedAlgebra C R Q)
    (ν : C → Q) : Prop :=
  ∀ (p : C → R) (d : R → Q), A.continuation p → A.D d →
    ¬ ∀ x, ν x = d (p x)

theorem exhausted_no_repair {C R Q : Type} {A : AdmittedAlgebra C R Q}
    {ν : C → Q} (h : RepairExhausted A ν) : ¬ Nonempty (RepairWitness A ν) := by
  rintro ⟨w⟩
  exact h w.p w.d w.pOK w.dOK w.factors

theorem repair_not_exhausted {C R Q : Type} {A : AdmittedAlgebra C R Q}
    {ν : C → Q} (w : RepairWitness A ν) : ¬ RepairExhausted A ν :=
  fun h => exhausted_no_repair h ⟨w⟩

def fullBoolAlgebra : AdmittedAlgebra Bool Bool Bool :=
  { D := fun _ => True, continuation := fun _ => True }

def constOnlyAlgebra : AdmittedAlgebra Bool Bool Bool :=
  { D := fun _ => True, continuation := fun p => ∀ x y, p x = p y }

def fullBoolWitness : RepairWitness fullBoolAlgebra (fun b : Bool => b) :=
  ⟨id, id, trivial, trivial, fun _ => rfl⟩

theorem fullBool_repair :
    Nonempty (RepairWitness fullBoolAlgebra (fun b : Bool => b)) :=
  ⟨fullBoolWitness⟩

/-- Certified exhaustion is algebra-relative: constant-only continuations
    are exhausted for `id`, while the refinement `id` repairs outside the
    admitted continuation. Exhaustion ≠ absolute impossibility. -/
theorem exhaustion_algebra_relative :
    RepairExhausted constOnlyAlgebra (fun b : Bool => b) ∧
    Nonempty (RepairWitness fullBoolAlgebra (fun b : Bool => b)) := by
  refine ⟨?_, fullBool_repair⟩
  intro p d hp _ hd
  have h0 := hd false
  have h1 := hd true
  rw [hp false true] at h0
  change (false : Bool) = d (p true) at h0
  change (true : Bool) = d (p true) at h1
  rw [← h0] at h1
  cases h1

inductive SearchOutcome where
  | pending
  | found
  | noneInList
  deriving DecidableEq, Repr, BEq

/-- Budgeted search over a candidate list. Zero budget is `pending`,
    whatever the list contains. -/
def search (fuel : Nat) (cands : List Bool) : SearchOutcome :=
  match fuel with
  | 0 => .pending
  | _ + 1 => if cands.contains true then .found else .noneInList

/-- Zero budget ≠ no repair, and list-exhaustion ≠ algebra exhaustion:
    a candidate outside the searched list may still repair. -/
theorem budget_and_list_not_exhaustion :
    search 0 [true] = .pending ∧
    search 1 [false] = .noneInList ∧
    ¬ RepairExhausted fullBoolAlgebra (fun b : Bool => b) ∧
    SearchOutcome.pending ≠ .noneInList := by
  refine ⟨rfl, rfl, ?_, by decide⟩
  exact repair_not_exhausted fullBoolWitness

inductive AuthorityEffect where
  | none
  deriving DecidableEq, Repr, BEq

/-- Typed refusal: carries the original obstruction, a token, and
    `AuthorityEffect.none`. It certifies the CURRENT report's obstruction,
    not exhaustion of repairs. -/
structure TypedRefusal {C R Q : Type} (π : C → R) (ν : C → Q) (a b : C) where
  witness : Obstruction π ν a b
  token : Nat
  effect : AuthorityEffect

theorem refusal_not_exhaustion :
    Nonempty (TypedRefusal (fun _ : Bool => false) (fun b : Bool => b)
      false true) ∧
    ¬ RepairExhausted fullBoolAlgebra (fun b : Bool => b) :=
  ⟨⟨⟨⟨rfl, by decide⟩, 0, .none⟩⟩,
   repair_not_exhausted fullBoolWitness⟩

/-- Absence of a supplied witness in a cell is not exhaustion either:
    `grow` falls through to refusal, while a repair exists in the algebra.
    No dormant minting: the refusal branch creates no carrier/demand. -/
structure Cell {C R Q : Type} (A : AdmittedAlgebra C R Q) (ν : C → Q) where
  repair? : Option (RepairWitness A ν)
  token : Nat

def grow {C R Q : Type} {A : AdmittedAlgebra C R Q} {π : C → R}
    {ν : C → Q} {a b : C} (cell : Cell A ν)
    (o : Obstruction π ν a b) :
    RepairWitness A ν ⊕ TypedRefusal π ν a b :=
  match cell.repair? with
  | some w => Sum.inl w
  | none => Sum.inr ⟨o, cell.token, .none⟩

theorem obstructionBool :
    Obstruction (fun _ : Bool => false) (fun b : Bool => b) false true :=
  ⟨rfl, by decide⟩

theorem grow_none_is_refusal_not_exhaustion :
    ∃ r : TypedRefusal (fun _ : Bool => false) (fun b : Bool => b) false true,
      grow (⟨none, 7⟩ : Cell fullBoolAlgebra (fun b : Bool => b))
          obstructionBool = Sum.inr r ∧
      r.effect = AuthorityEffect.none ∧
      ¬ RepairExhausted fullBoolAlgebra (fun b : Bool => b) :=
  ⟨⟨obstructionBool, 7, .none⟩, rfl, rfl,
   repair_not_exhausted fullBoolWitness⟩

/-- Uniform constructive repair oracle would decide every proposition
    (Aleph.md §5): a repair predicate on `Unit` encodes any `P`. -/
theorem repair_oracle_decides_all
    (oracle : (Unit → Prop) → Bool)
    (spec : ∀ P : Unit → Prop, oracle P = true ↔ P ()) :
    ∀ P : Prop, P ∨ ¬ P := by
  intro P
  cases h : oracle (fun _ => P) with
  | true => exact Or.inl ((spec _).mp h)
  | false =>
      refine Or.inr (fun hp => ?_)
      have : oracle (fun _ => P) = true := (spec _).mpr hp
      rw [h] at this
      cases this

/-! ## G.3 Lawful lift + retraction; retraction ≠ commutation -/

structure ContextExtension (C C₂ : Type) where
  u : C → C₂
  r : C₂ → C
  retract : ∀ x, r (u x) = x
  added : List String
  minimal : added.length = 1

structure LiftWitness (C R Q C₂ R₂ : Type) (A : AdmittedAlgebra C R Q)
    (ν : C → Q) where
  ext : ContextExtension C C₂
  p₂ : C₂ → R₂
  ν₂ : C₂ → Q
  D₂ : (R₂ → Q) → Prop
  d₂ : R₂ → Q
  d₂OK : D₂ d₂
  factors₂ : ∀ x, ν₂ x = d₂ (p₂ x)
  need_roundtrip : ∀ x, ν₂ (ext.u x) = ν x
  exhaustion : RepairExhausted A ν

/-- A lawful lift still needs its exhaustion term: a lift witness over an
    algebra with a repair is impossible, however good the retraction. -/
theorem lift_requires_exhaustion {C R Q C₂ R₂ : Type}
    {A : AdmittedAlgebra C R Q} {ν : C → Q}
    (w : LiftWitness C R Q C₂ R₂ A ν) (rep : RepairWitness A ν) : False :=
  repair_not_exhausted rep w.exhaustion

def boolExt : ContextExtension Bool (Bool × Bool) where
  u := fun b => (b, false)
  r := Prod.fst
  retract := fun _ => rfl
  added := ["context"]
  minimal := rfl

/-- Retraction ≠ dynamics commutation, and ≠ surjectivity: the round trip
    is exact on the image, while both dynamics squares fail and the
    off-image point `(false, true)` is never reached. -/
theorem retraction_not_commutation :
    (∀ b, boolExt.r (boolExt.u b) = b) ∧
    (∃ b, boolExt.r ((fun _ : Bool × Bool => (false, false)) (boolExt.u b))
        ≠ (fun b : Bool => !b) b) ∧
    (∃ b, boolExt.u ((fun b : Bool => !b) b)
        ≠ (fun _ : Bool × Bool => (false, false)) (boolExt.u b)) ∧
    (∀ b, boolExt.u b ≠ (false, true)) := by
  refine ⟨boolExt.retract, ⟨false, by decide⟩, ⟨false, by decide⟩, ?_⟩
  intro b h
  have := congrArg Prod.snd h
  cases this

/-- Off-image demand is free under round-trip alone: two extensions agree
    on the image, differ off it. A lift must price `ν₂` off-image
    separately; retraction does not. -/
theorem lift_off_image_free :
    (∀ b, (fun p : Bool × Bool => p.1) (boolExt.u b) = b) ∧
    (∀ b, (fun p : Bool × Bool => if p.2 then !p.1 else p.1)
        (boolExt.u b) = b) ∧
    (fun p : Bool × Bool => p.1) (false, true) ≠
      (fun p : Bool × Bool => if p.2 then !p.1 else p.1) (false, true) :=
  ⟨fun _ => rfl, fun _ => rfl, by decide⟩

/-! ## G.4 Gate, receipt, agreement: where soundness actually lives -/

/-- `HostReplay.Pipeline` shape: decode, check, and a SOUNDNESS FIELD.
    `no_false_acceptance` is exactly that field; nothing else. -/
structure Gate (Req Word Wire : Type) (claim : Req → Word → Prop) where
  decode : Wire → Option Word
  check : Req → Word → Bool
  sound : ∀ p w, check p w = true → claim p w

theorem gate_no_false_acceptance {Req Word Wire : Type}
    {claim : Req → Word → Prop} (g : Gate Req Word Wire claim)
    (p : Req) (w : Word) (h : g.check p w = true) : claim p w :=
  g.sound p w h

/-- Malformed wire never reaches the checker: decode `none` cannot accept. -/
theorem gate_malformed_no_accept {Req Word Wire : Type}
    {claim : Req → Word → Prop} (g : Gate Req Word Wire claim)
    (p : Req) (s : Wire) (h : g.decode s = none) :
    (g.decode s).map (g.check p) ≠ some true := by
  rw [h]
  intro hh
  cases hh

/-- Word replay shape: if the wire round-trips, checking the wire is
    checking the word. This is a statement about the supplied codec,
    not about table/pair/evidence/permission, which the word does not
    encode. -/
theorem gate_word_replay {Req Word Wire : Type}
    {claim : Req → Word → Prop} (g : Gate Req Word Wire claim)
    (encode : Word → Wire) (hrt : ∀ w, g.decode (encode w) = some w)
    (p : Req) (w : Word) :
    (g.decode (encode w)).map (g.check p) = some true ↔
      g.check p w = true := by
  rw [hrt]
  simp

/-- Without the soundness field, acceptance proves nothing: an always-true
    checker accepts a false claim. A self-reported receipt is the same
    shape: `claimed = true` with `AuthorityEffect.none` is not a proof. -/
structure RawGate (Req Word : Type) where
  check : Req → Word → Bool

structure SelfReceipt where
  claimed : Bool
  effect : AuthorityEffect
  deriving DecidableEq, Repr

theorem receipt_never_authority :
    (∃ g : RawGate Unit Unit, g.check () () = true ∧ ¬ False) ∧
    (∃ r : SelfReceipt, r.claimed = true ∧ r.effect = .none ∧ ¬ False) ∧
    ¬ ∀ r : SelfReceipt, r.claimed = true → False := by
  refine ⟨⟨⟨fun _ _ => true⟩, rfl, fun h => h⟩,
    ⟨⟨true, .none⟩, rfl, rfl, fun h => h⟩, ?_⟩
  intro h
  exact h ⟨true, .none⟩ rfl

/-- Kernel agreement is definitional agreement at common types
    (`Replay.kernel_agreement` shape): the three predicates are the same
    predicate. It transfers nothing about labels, costs or refusal. -/
def Retains {X R Q : Type} (p : X → R) (q : X → Q) : Prop :=
  ∀ x y, p x = p y → q x = q y

def Refines {X R Q : Type} (p : X → R) (q : X → Q) : Prop :=
  ∀ x y, p x = p y → q x = q y

def FiberConstant {X R Q : Type} (p : X → R) (q : X → Q) : Prop :=
  ∀ x y, p x = p y → q x = q y

theorem kernel_agreement {X R Q : Type} (p : X → R) (q : X → Q) :
    (Retains p q ↔ Refines p q) ∧ (Retains p q ↔ FiberConstant p q) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- Same kernel, different label and different refusal behaviour:
    agreement of kernels does not identify the tables. -/
theorem kernel_agreement_loses_label_and_refusal :
    Retains (fun _ : Bool => (0 : Nat)) (fun _ : Bool => (0 : Nat)) ∧
    (fun _ : Bool => (0 : Nat)) false ≠ (fun _ : Bool => (1 : Nat)) false ∧
    (fun _ : Bool => (none : Option Bool)) false ≠
      (fun b : Bool => some b) false := by
  refine ⟨fun _ _ _ => rfl, by decide, by decide⟩

/-- Refusal agreement shape: two presentations of the same partial-step
    equivalence agree definitionally; costs/labels are extra data. -/
def FutureEq {X A O : Type} (s : X → A → Option X) (q : X → O)
    (x y : Option X) : Prop :=
  ∀ w : List A, (w.foldl (fun st a => st.bind (fun z => s z a)) x).map q =
    (w.foldl (fun st a => st.bind (fun z => s z a)) y).map q

theorem refusal_agreement {X A O : Type} (s : X → A → Option X)
    (q : X → O) (x y : Option X) :
    FutureEq s q x y ↔ FutureEq s q x y := Iff.rfl

/-! ## G.5 Repair can break the step; no largest; no natural representative -/

/-- Three-point swap dynamics (analogue of `Replay.repair_breaks_step` /
    `DiffInterface.ThreePoint`, not the owner): constant view is stable,
    the refining view `(0,0,1)` kills the active collision but breaks
    step-stability, because 0 and 1 now have differently-viewed successors. -/
def swap12 : Nat → Nat
  | 0 => 0
  | 1 => 2
  | _ => 1

def viewOld : Nat → Nat := fun _ => 0
def viewNew : Nat → Nat := fun n => if n = 2 then 1 else 0

def StableView (g view : Nat → Nat) : Prop :=
  ∀ x y, view x = view y → view (g x) = view (g y)

theorem repair_breaks_step :
    StableView swap12 viewOld ∧ ¬ StableView swap12 viewNew ∧
    viewNew 0 = viewNew 1 ∧ viewNew (swap12 0) ≠ viewNew (swap12 1) := by
  refine ⟨fun _ _ _ => rfl, ?_, rfl, by decide⟩
  intro h
  exact absurd (h 0 1 rfl) (by decide)

/-- No greatest safe quotient for a bare prohibition (shape of
    `Replay.no_largest`): any transitive relation containing both
    one-mediator identifications identifies the forbidden pair. -/
theorem no_largest (R : Fin 3 → Fin 3 → Prop)
    (tr : ∀ {i j k}, R i j → R j k → R i k)
    (left : ∀ i j, (i = 0 ↔ j = 0) → R i j)
    (right : ∀ i j, (i = 1 ↔ j = 1) → R i j) : R 0 1 :=
  tr (right 0 2 (by decide)) (left 2 1 (by decide))

/-- No swap-equivariant representative of the single Boolean class
    (shape of `Replay.no_natural_representative`). -/
theorem no_natural_representative (r : Bool → Bool)
    (same : ∀ a b, r a = r b) (symm : ∀ a, r (!a) = !(r a)) : False := by
  have e := (same false (!false)).trans (symm false)
  cases h : r false <;> simp [h] at e


/-! ## Executable negative controls -/

-- Writing collides, terms do not merge; identification drops a term.
#guard collide 0 == collide 1
#guard twoBetween.n == 2
#guard (twoBetween.identify 0 1).n == 1
#guard mult twoBetween Rel.r 0 1 == 1
#guard mult twoBetween Rel.r 0 0 == 0
#guard mult twoBetween Rel.s 0 1 == 0
#guard mult twoBetweenS Rel.r 0 1 == 0
-- Residual: typed, distinct, relation-blind.
#guard leftoverOfRemove Rel.r 0 1 == leftoverOfRemove Rel.s 0 1
#guard !(leftoverOfRemove Rel.r 0 1 == LeftWriting.nothing)
#guard !(leftoverOfRemove Rel.r 0 1 == leftoverOfIdentify 0)
#guard asAssertion (leftoverOfRemove Rel.r 0 1) == none
-- Erasure collision.
#guard (⟨1, [⟨Rel.r, 0, 0⟩]⟩ : St).remove ⟨Rel.r, 0, 0⟩ ==
  (⟨1, [⟨Rel.s, 0, 0⟩]⟩ : St).remove ⟨Rel.s, 0, 0⟩
-- Budget / pending / list-exhaustion are distinct outcomes.
#guard search 0 [true] == SearchOutcome.pending
#guard search 1 [true] == SearchOutcome.found
#guard search 1 [false] == SearchOutcome.noneInList
#guard !(search 0 [true] == SearchOutcome.noneInList)
-- Retraction exact on image, dynamics squares fail.
#guard boolExt.r (boolExt.u true) == true
#guard !(boolExt.r (false, false) == !false)
#guard !(boolExt.u (!false) == (false, false))
-- Repair breaks step, concretely.
#guard viewNew 0 == viewNew 1
#guard !(viewNew (swap12 0) == viewNew (swap12 1))
#guard viewOld (swap12 0) == viewOld (swap12 1)
-- Receipt shape carries no authority.
#guard (⟨true, AuthorityEffect.none⟩ : SelfReceipt).effect ==
  AuthorityEffect.none

/-! ## Axiom audit -/

#print axioms unrestricted_reach_iff
#print axioms cycle2
#print axioms obstruction_persists_NR
#print axioms obstruction_images_apart_NR
#print axioms obstruction_lost_with_removal
#print axioms obstruction_never_cleared_NR
#print axioms inj_determines
#print axioms twoBetween_not_determines_r
#print axioms twoBetween_determines_s
#print axioms writing_not_identify
#print axioms collision_alone_not_obstruction
#print axioms leftover_not_assertion
#print axioms leftover_typed_but_lossy
#print axioms erasure_residual_collision
#print axioms obstruction_blocks_same_report
#print axioms repaired_separates
#print axioms obstruction_not_refute_all_refinements
#print axioms extend_constructors_axis
#print axioms extend_report_axis
#print axioms exhausted_no_repair
#print axioms exhaustion_algebra_relative
#print axioms budget_and_list_not_exhaustion
#print axioms refusal_not_exhaustion
#print axioms grow_none_is_refusal_not_exhaustion
#print axioms repair_oracle_decides_all
#print axioms lift_requires_exhaustion
#print axioms retraction_not_commutation
#print axioms lift_off_image_free
#print axioms gate_no_false_acceptance
#print axioms gate_malformed_no_accept
#print axioms gate_word_replay
#print axioms receipt_never_authority
#print axioms kernel_agreement
#print axioms kernel_agreement_loses_label_and_refusal
#print axioms refusal_agreement
#print axioms repair_breaks_step
#print axioms no_largest
#print axioms no_natural_representative


end WorkD
