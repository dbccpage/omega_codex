import One.«1.0.Core»
import One.«1.1.Aleph»

/-!
# ANA-666 differential audit, Slice B completion: repair boundaries

AuthorityEffect: None. GenesisEffect: None. No push, no dormant minting.

Drop-in completion of the PR #1509 staged `RepairBoundaries.lean`
(`lean4/One/DifferentialAudit/RepairBoundaries.lean`). Parallel owners in
the staged module are eliminated in favour of the existing owners, or
kept only under a substrate-specific name with a transport theorem and a
documented distinction:

* Reachability closure: owner `Aleph.Chains.Path` (generic reflexive-
  transitive closure). `RewriteReach`/`RefusedReach` are abbrevs of it.
  `Aleph.Models.WordModel.Reach` is NOT generic: its carrier is fixed to
  `WordModel.Stage = List Glyph`, so it cannot own reachability on `St`;
  that is a distinction, not a duplicate. The fm/lean owner
  `WitnessedDifference.CarryingMapObstruction.Reach`/`Step3`/`Carries`
  (fm/lean/Aleph/1.1.0.0.5.CarryingMapObstruction.lean, fetched
  2026-12-17) is the no-removal system on named states `(T, A, a, b)`;
  it lives in a different Lake project and is not importable here, so
  `RefusedStep` below is the two-relation, unnamed, term-count substrate
  analogue and the transport is statement-level (see REPORT.md).
* Step: `RewriteStep`/`RefusedStep` are substrate-specific.
  `Aleph.Erasure.Search.Step` is a machine step (goal/move/retention
  fields) and `Aleph.Capacity.EvolutionStep` is a stage-lift step;
  neither is a rewrite step on atom states. Renamed so no parallel
  `Step` owner remains. Existing-One restriction check: `One.Fence.Refused`
  is an enumeration of refused primitives (container, name, identity, …)
  with `exposed`/`minExposure` accounting; it is not a step restriction
  and does not own `RefusedStep`, which is a restriction of this
  substrate's `RewriteStep` only (`fence_refused_not_step_restriction`).
* Lift/Forget: owners `One.Dual.Words` (word algebra, `Term`, `unary`,
  `noPair`, `sound`) and `Aleph.Capacity.LawfulLift` (embed/retract/
  forget with `retract_iff`, `forget_rep`). The staged
  `ContextExtension` is deleted; `LiftWitness` is rebuilt over
  `LawfulLift`. fm `Aleph.LiftSchedules`/`ReportedLifts` are the
  schedule/certificate owners in fm/lean; distinction in REPORT.md.
* Obstruction/kernel: owner `One.Kernel.O`, `One.Kernel.Factors`,
  `One.Kernel.FiberConstant` (= `Retains` = `Refines` by abbrev in the
  owner). The staged parallel `Obstruction`/`Retains`/`Refines`/
  `FiberConstant` definitions are deleted.
* Authority: owner `One.AuthorityEffect`; the staged one-constructor
  parallel inductive is deleted, so `effect = .none` is now a statement
  about the owner's type, which also has a `.claimed` constructor that
  no theorem here mints.
* Distinction: owner `One.Kernel.Witnessed`/`Irrefl` (fm analogue
  `Aleph.Relation.Witnessed`, fetched; same fields).
* Genesis: owner `Aleph.Models.Genesis` (`ReachableStray`,
  `antiSaturation_not_unbounded`); `no_universal_genesis` below is the
  substrate statement and is conjoined with the owner's.

Content: (F) unrestricted reachability collapse with exact hypotheses
(`unrestricted_reach_iff_target_wf`: target WF is necessary, source WF
is not; each of the four rewrite constructors is necessary for some
reachability pair, §F.7b), WF and legal-state preservation,
identification correctness, distinction persistence under refusal,
carrying-map composition, distinct endpoints, removal destruction, the
weakest (maximal) restriction restoring persistence, atom survival vs
witnessed irreflexive difference vs protected atoms (§F.9b), no
universal Genesis; (G) repair/lift/refusal/exhaustion boundaries as
staged, re-owned, with failure-to-find separated from certified
exhaustion and the owner's `EvolutionStep.stuck` identified as the
certified form.

What the collapse does and does not establish about One: it is a theorem
about this substrate — two relations, unnamed terms `0..n-1`, no
report/demand, no protected names, removal and identification admitted
without refusal. It establishes that obstruction persistence is not a
consequence of rewriting alone; persistence is bought by the refusal
restriction. It does NOT refute `One.Kernel.O` persistence under
postprocessing, does not produce a decoder, and mints no authority
(`collapse_not_one_refutation`).

Lean 4.33.0, core only (`One.Core`/`One.Aleph` import `Init` +
`Std.Data.HashMap` from the toolchain). No sorry/admit/new axioms/
Mathlib/floats. Exact Nat only in this module.
-/

set_option autoImplicit false

namespace One.DifferentialAudit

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
inductive RewriteStep : St → St → Prop where
  | addTerm (G : St) : RewriteStep G ⟨G.n + 1, G.A⟩
  | add (G : St) (a : Atom) (hx : a.x < G.n) (hy : a.y < G.n) :
      RewriteStep G ⟨G.n, a :: G.A⟩
  | remove (G : St) (a : Atom) (h : a ∈ G.A) : RewriteStep G (G.remove a)
  | identify (G : St) (x y : Nat) (hx : x < G.n) (hy : y < G.n) (hxy : x < y) :
      RewriteStep G (G.identify x y)

/-- Reachability is the owner's generic closure `Aleph.Chains.Path`,
not a parallel inductive. Constructor order matches the staged module:
`Path.step : Path e x y → e y z → Path e x z`. -/
abbrev RewriteReach : St → St → Prop := Aleph.Chains.Path RewriteStep

theorem RewriteReach.refl (G : St) : RewriteReach G G :=
  Aleph.Chains.Path.stay G

theorem RewriteReach.step {G H K : St} (h : RewriteReach G H)
    (st : RewriteStep H K) : RewriteReach G K :=
  Aleph.Chains.Path.step h st

theorem RewriteReach.trans {G H K : St} (h₁ : RewriteReach G H)
    (h₂ : RewriteReach H K) : RewriteReach G K :=
  Aleph.Chains.trans h₁ h₂

theorem RewriteReach.cons {G H K : St} (st : RewriteStep G H)
    (h : RewriteReach H K) : RewriteReach G K :=
  (RewriteReach.step (RewriteReach.refl G) st).trans h

/-- Transport: `RewriteReach` is the least reflexive-transitive
relation containing `RewriteStep` (owner `Aleph.Chains.least`). -/
theorem rewriteReach_least (s : St → St → Prop) (ref : ∀ G, s G G)
    (tr : ∀ G H K, s G H → s H K → s G K)
    (sub : ∀ G H, RewriteStep G H → s G H) {G H : St}
    (h : RewriteReach G H) : s G H :=
  Aleph.Chains.least RewriteStep s ref tr sub h

/-! ## F.2 Unrestricted reachability collapses (Seed 9 criterion) -/

theorem reach_remove_all (n : Nat) : ∀ A : List Atom, RewriteReach ⟨n, A⟩ ⟨n, []⟩
  | [] => RewriteReach.refl _
  | a :: l => by
      have st := RewriteStep.remove ⟨n, a :: l⟩ a (List.mem_cons_self)
      have he : (⟨n, a :: l⟩ : St).remove a = ⟨n, l⟩ := by simp [St.remove, del]
      rw [he] at st
      exact RewriteReach.cons st (reach_remove_all n l)

theorem reach_add_atoms (n : Nat) :
    ∀ A : List Atom, (∀ a ∈ A, a.x < n ∧ a.y < n) → RewriteReach ⟨n, []⟩ ⟨n, A⟩
  | [], _ => RewriteReach.refl _
  | a :: l, hw =>
      (reach_add_atoms n l (fun b hb => hw b (List.mem_cons_of_mem a hb))).trans
        (RewriteReach.step (RewriteReach.refl _) (RewriteStep.add ⟨n, l⟩ a
          (hw a (List.mem_cons_self)).1 (hw a (List.mem_cons_self)).2))

theorem reach_add_terms (n : Nat) : ∀ k, RewriteReach ⟨n, []⟩ ⟨n + k, []⟩
  | 0 => RewriteReach.refl _
  | k + 1 =>
      (reach_add_terms n k).trans
        (RewriteReach.step (RewriteReach.refl _) (RewriteStep.addTerm ⟨n + k, []⟩))

/-- Identify down on the empty atom list: `m + d` terms to `m ≥ 1` terms. -/
theorem reach_down_terms (m : Nat) (hm : 1 ≤ m) :
    ∀ d, RewriteReach ⟨m + d, []⟩ ⟨m, []⟩
  | 0 => RewriteReach.refl _
  | d + 1 =>
      RewriteReach.cons
        (RewriteStep.identify ⟨m + (d + 1), []⟩ 0 1 (by show (0:Nat) < m + (d + 1); omega) (by show (1:Nat) < m + (d + 1); omega) (by omega))
        (reach_down_terms m hm d)

theorem reach_adjust {s t : Nat} (_hs : 0 < s) (ht : 0 < t) :
    RewriteReach ⟨s, []⟩ ⟨t, []⟩ := by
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
    (h : G.n = 0 ∨ 0 < H.n) : RewriteReach G H := by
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

theorem step_preserves_nonempty {G H : St} (h : RewriteStep G H) (hG : 0 < G.n) :
    0 < H.n := by
  cases h with
  | addTerm => show 0 < G.n + 1; omega
  | add => exact hG
  | remove => exact hG
  | identify x y hx hy hxy =>
      show 0 < G.n - 1
      exact Nat.sub_pos_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le x) hxy)) hy)

theorem nonempty_never_reaches_empty {G H : St} (h : RewriteReach G H)
    (hG : 0 < G.n) : 0 < H.n := by
  induction h with
  | stay => exact hG
  | step _ st ih => exact step_preserves_nonempty st ih

/-- Exact criterion: reachability fails only nonempty → empty.
    In particular there is NO persistent obstruction among nonempty
    well-formed states once removal is admitted. -/
theorem unrestricted_reach_iff {G H : St} (hG : G.WF) (hH : H.WF) :
    RewriteReach G H ↔ (0 < G.n → 0 < H.n) := by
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
    ∃ H, RewriteStep G H ∧ RewriteStep H G := by
  obtain ⟨gn, gA⟩ := G
  refine ⟨⟨gn + 1, gA⟩, RewriteStep.addTerm _, ?_⟩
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
  have st := RewriteStep.identify ⟨gn + 1, gA⟩ 0 gn (by show (0:Nat) < gn + 1; omega) (by show gn < gn + 1; omega) hpos
  have he : (⟨gn + 1, gA⟩ : St).identify 0 gn = ⟨gn, gA⟩ := by
    simp [St.identify, hmap]
  rw [he] at st
  exact st

/-! ## F.3 Refusal law restores persistence; removal destroys it -/

/-- Refused step (Seed 2 shape): no removal, no loop atom added, no
    identifying endpoints of an asserted atom (either direction). -/
inductive RefusedStep : St → St → Prop where
  | addTerm (G : St) : RefusedStep G ⟨G.n + 1, G.A⟩
  | add (G : St) (a : Atom) (hx : a.x < G.n) (hy : a.y < G.n) (hxy : a.x ≠ a.y) :
      RefusedStep G ⟨G.n, a :: G.A⟩
  | identify (G : St) (x y : Nat) (hx : x < G.n) (hy : y < G.n) (hxy : x < y)
      (h1 : ∀ a ∈ G.A, ¬ (a.x = x ∧ a.y = y))
      (h2 : ∀ a ∈ G.A, ¬ (a.x = y ∧ a.y = x)) :
      RefusedStep G (G.identify x y)

abbrev RefusedReach : St → St → Prop := Aleph.Chains.Path RefusedStep

theorem RefusedReach.refl (G : St) : RefusedReach G G :=
  Aleph.Chains.Path.stay G

theorem RefusedReach.step {G H K : St} (h : RefusedReach G H)
    (st : RefusedStep H K) : RefusedReach G K :=
  Aleph.Chains.Path.step h st

theorem RefusedReach.trans {G H K : St} (h₁ : RefusedReach G H)
    (h₂ : RefusedReach H K) : RefusedReach G K :=
  Aleph.Chains.trans h₁ h₂

/-- Refusal is a restriction of the unrestricted system: every refused
step is a rewrite step, hence refused reachability implies
reachability. The converse fails (`obstruction_lost_with_removal`). -/
theorem refusedStep_rewriteStep {G H : St} (h : RefusedStep G H) :
    RewriteStep G H := by
  cases h with
  | addTerm => exact RewriteStep.addTerm G
  | add a hx hy _ => exact RewriteStep.add G a hx hy
  | identify x y hx hy hxy _ _ => exact RewriteStep.identify G x y hx hy hxy

theorem refusedReach_rewriteReach {G H : St} (h : RefusedReach G H) :
    RewriteReach G H :=
  Aleph.Chains.least RefusedStep (fun G H => RewriteReach G H)
    RewriteReach.refl (fun _ _ _ h₁ h₂ => h₁.trans h₂)
    (fun _ _ st => RewriteReach.step (RewriteReach.refl _)
      (refusedStep_rewriteStep st)) h

/-- Carrying map: every asserted atom survives, relabelled by `q`. -/
def Carries (q : Nat → Nat) (G H : St) : Prop :=
  ∀ a ∈ G.A, mapAtom q a ∈ H.A

theorem mapAtom_comp (q₂ q₁ : Nat → Nat) (a : Atom) :
    mapAtom (fun t => q₂ (q₁ t)) a = mapAtom q₂ (mapAtom q₁ a) := rfl

theorem refusedStep_carries {G H : St} (h : RefusedStep G H) : ∃ q, Carries q G H := by
  cases h with
  | addTerm => exact ⟨id, fun a ha => ha⟩
  | add a hx hy hxy =>
      exact ⟨id, fun b hb => List.mem_cons_of_mem a hb⟩
  | identify x y hx hy hxy h1 h2 =>
      refine ⟨idMap x y, fun a ha => ?_⟩
      exact List.mem_map_of_mem ha

theorem refusedReach_carries {G H : St} (h : RefusedReach G H) : ∃ q, Carries q G H := by
  induction h with
  | stay => exact ⟨id, fun a ha => ha⟩
  | step _ st ih =>
      obtain ⟨q₁, hq₁⟩ := ih
      obtain ⟨q₂, hq₂⟩ := refusedStep_carries st
      refine ⟨fun t => q₂ (q₁ t), fun a ha => ?_⟩
      rw [mapAtom_comp]
      exact hq₂ _ (hq₁ a ha)

/-- Persistent obstruction under refusal: an asserted atom's image is
    asserted at every refused-reachable state. -/
theorem obstruction_persists_refused {G H : St} (h : RefusedReach G H)
    {a : Atom} (ha : a ∈ G.A) :
    ∃ q, mapAtom q a ∈ H.A := by
  obtain ⟨q, hq⟩ := refusedReach_carries h
  exact ⟨q, hq a ha⟩

/-- If the end state is legal, the images of a legal atom's endpoints
    stay apart: the obstruction cannot be identified away. -/
theorem obstruction_images_apart_refused {G H : St} (h : RefusedReach G H)
    (hH : H.Legal) {a : Atom} (ha : a ∈ G.A) :
    ∃ q, mapAtom q a ∈ H.A ∧ q a.x ≠ q a.y := by
  obtain ⟨q, hq⟩ := obstruction_persists_refused h ha
  exact ⟨q, hq, hH _ hq⟩

/-- The same obstruction is NOT persistent once removal is admitted:
    remove `r 0 1`, then identify 0 and 1, reaching a legal one-term
    state with no atoms. This is the exact price of dropping refusal. -/
def obstructed : St := ⟨2, [⟨Rel.r, 0, 1⟩]⟩

theorem obstruction_lost_with_removal :
    RewriteReach obstructed ⟨1, []⟩ ∧ (⟨1, []⟩ : St).Legal ∧ obstructed.Legal := by
  refine ⟨?_, ?_, ?_⟩
  · have st1 := RewriteStep.remove obstructed ⟨Rel.r, 0, 1⟩ (by
      show (⟨Rel.r, 0, 1⟩ : Atom) ∈ [⟨Rel.r, 0, 1⟩]
      exact List.mem_cons_self)
    have he1 : obstructed.remove ⟨Rel.r, 0, 1⟩ = ⟨2, []⟩ := by
      simp [obstructed, St.remove, del]
    rw [he1] at st1
    have st2 := RewriteStep.identify ⟨2, []⟩ 0 1 (by decide) (by decide) (by decide)
    have he2 : (⟨2, []⟩ : St).identify 0 1 = ⟨1, []⟩ := by
      simp [St.identify]
    rw [he2] at st2
    exact (RewriteReach.step (RewriteReach.refl _) st1).trans (RewriteReach.step (RewriteReach.refl _) st2)
  · intro a ha; cases ha
  · intro a ha
    have : a = ⟨Rel.r, 0, 1⟩ := by
      simpa [obstructed] using ha
    rw [this]; decide

/-- No refused sequence performs that clearing: every refused-reachable
    state from `obstructed` still asserts an `r`-atom with apart endpoints
    if legal, in particular it is never `⟨1, []⟩` while legal... in fact
    never atom-free at all. -/
theorem obstruction_never_cleared_refused {H : St} (h : RefusedReach obstructed H) :
    H.A ≠ [] := by
  obtain ⟨q, hq⟩ := obstruction_persists_refused h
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


/-! ## F.6 Well-formedness, legal states, identification correctness -/

theorem idMap_y (x y : Nat) : idMap x y y = x := by
  unfold idMap; rw [if_pos rfl]

theorem idMap_of_lt {x y t : Nat} (h : t < y) : idMap x y t = t := by
  unfold idMap; rw [if_neg (by omega), if_neg (by omega)]

theorem idMap_of_gt {x y t : Nat} (h : y < t) : idMap x y t = t - 1 := by
  unfold idMap; rw [if_neg (by omega), if_pos h]

/-- Identification lands in the smaller term set: the correctness
statement that makes `identify` a map `Fin n → Fin (n-1)` on terms. -/
theorem idMap_lt {x y t n : Nat} (hxy : x < y) (hy : y < n) (ht : t < n) :
    idMap x y t < n - 1 := by
  unfold idMap
  by_cases h1 : t = y
  · rw [if_pos h1]; omega
  · rw [if_neg h1]
    by_cases h2 : y < t
    · rw [if_pos h2]; omega
    · rw [if_neg h2]; omega

/-- `idMap x y` identifies exactly the pair `{x, y}` and nothing else:
it is injective except for the one declared identification. This is
the forgetfulness of identification, priced exactly. -/
theorem idMap_eq_iff {x y u v : Nat} (hxy : x < y) :
    idMap x y u = idMap x y v ↔
      u = v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  unfold idMap
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem idMap_not_injective : idMap 0 1 0 = idMap 0 1 1 ∧ (0 : Nat) ≠ 1 :=
  ⟨rfl, by decide⟩

/-- No section recovers the identified term: forgetfulness is loss,
not a renaming. (Owner shape: `One.Dual.Words.loss`.) -/
theorem idMap_no_section :
    ¬ ∃ s : Nat → Nat, ∀ t, t < 2 → s (idMap 0 1 t) = t := by
  rintro ⟨s, hs⟩
  have h0 := hs 0 (by decide)
  have h1 := hs 1 (by decide)
  rw [show idMap 0 1 0 = idMap 0 1 1 from rfl] at h0
  exact Nat.zero_ne_one (h0.symm.trans h1)

theorem identify_wf {G : St} {x y : Nat} (hG : G.WF) (_hx : x < G.n)
    (hy : y < G.n) (hxy : x < y) : (G.identify x y).WF := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  have haw := hG a ha
  exact ⟨idMap_lt hxy hy haw.1, idMap_lt hxy hy haw.2⟩

theorem mem_del_mem {a b : Atom} {l : List Atom} (h : b ∈ del a l) :
    b ∈ l := by
  induction l with
  | nil => cases h
  | cons c l ih =>
      by_cases e : a = c
      · subst e
        simp only [del, if_true] at h
        exact List.mem_cons_of_mem _ h
      · simp only [del, if_neg e] at h
        cases List.mem_cons.mp h with
        | inl e' => subst e'; exact List.mem_cons_self
        | inr h' => exact List.mem_cons_of_mem c (ih h')

/-- Every rewrite step preserves well-formedness. The collapse
criterion `unrestricted_reach_iff` is therefore a statement inside the
well-formed states, not an artefact of leaving them. -/
theorem step_wf {G H : St} (hG : G.WF) (h : RewriteStep G H) : H.WF := by
  cases h with
  | addTerm =>
      intro a ha
      have hw := hG a ha
      exact ⟨Nat.lt_succ_of_lt hw.1, Nat.lt_succ_of_lt hw.2⟩
  | add a hx hy =>
      intro b hb
      cases List.mem_cons.mp hb with
      | inl e => subst e; exact ⟨hx, hy⟩
      | inr hb => exact hG b hb
  | remove a _ =>
      intro b hb
      exact hG b (mem_del_mem hb)
  | identify x y hx hy hxy => exact identify_wf hG hx hy hxy

theorem reach_wf {G H : St} (hG : G.WF) (h : RewriteReach G H) : H.WF := by
  induction h with
  | stay => exact hG
  | step _ st ih => exact step_wf ih st

theorem refusedReach_wf {G H : St} (hG : G.WF) (h : RefusedReach G H) :
    H.WF :=
  reach_wf hG (refusedReach_rewriteReach h)

/-- Membership after identification is exactly the image of membership
(fm owner shape: `CarryingMapObstruction.mem_identify_iff`, there for
one relation and named states; here two relations, term-count states). -/
theorem mem_identify_iff (G : St) (x y : Nat) (b : Atom) :
    b ∈ (G.identify x y).A ↔
      ∃ a ∈ G.A, b = mapAtom (idMap x y) a := by
  constructor
  · intro hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact List.mem_map_of_mem ha

/-- Identification correctness for legality: identifying `x < y`
preserves legality iff the state was legal and no atom, in either
relation, has endpoints `{x, y}` in either direction. The refusal
side conditions of `RefusedStep.identify` are exactly this. -/
theorem identify_legal_iff {G : St} {x y : Nat} (hxy : x < y) :
    (G.identify x y).Legal ↔
      G.Legal ∧ ∀ a ∈ G.A, ¬ (a.x = x ∧ a.y = y) ∧ ¬ (a.x = y ∧ a.y = x) := by
  constructor
  · intro hL
    constructor
    · intro a ha hloop
      have hb : mapAtom (idMap x y) a ∈ (G.identify x y).A :=
        List.mem_map_of_mem ha
      exact hL _ hb (by simp [mapAtom, hloop])
    · intro a ha
      constructor
      · rintro ⟨hx, hy⟩
        have hb : mapAtom (idMap x y) a ∈ (G.identify x y).A :=
          List.mem_map_of_mem ha
        apply hL _ hb
        show idMap x y a.x = idMap x y a.y
        rw [hx, hy, idMap_of_lt hxy, idMap_y]
      · rintro ⟨hx, hy⟩
        have hb : mapAtom (idMap x y) a ∈ (G.identify x y).A :=
          List.mem_map_of_mem ha
        apply hL _ hb
        show idMap x y a.x = idMap x y a.y
        rw [hx, hy, idMap_y, idMap_of_lt hxy]
  · rintro ⟨hG, hno⟩ b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    intro hloop
    have hq : idMap x y a.x = idMap x y a.y := hloop
    rcases (idMap_eq_iff hxy).mp hq with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hG a ha h
    · exact (hno a ha).1 ⟨h1, h2⟩
    · exact (hno a ha).2 ⟨h1, h2⟩

/-- Full identification specification, bundled. -/
theorem identify_spec {G : St} {x y : Nat} (hG : G.WF) (hx : x < G.n)
    (hy : y < G.n) (hxy : x < y) :
    (G.identify x y).n = G.n - 1 ∧ (G.identify x y).WF ∧
    (∀ b, b ∈ (G.identify x y).A ↔ ∃ a ∈ G.A, b = mapAtom (idMap x y) a) ∧
    ((G.identify x y).Legal ↔
      G.Legal ∧ ∀ a ∈ G.A, ¬ (a.x = x ∧ a.y = y) ∧ ¬ (a.x = y ∧ a.y = x)) :=
  ⟨rfl, identify_wf hG hx hy hxy, fun b => mem_identify_iff G x y b,
   identify_legal_iff hxy⟩

/-- Refused steps preserve legality; unrestricted steps need not. -/
theorem refusedStep_legal {G H : St} (h : RefusedStep G H)
    (hG : G.Legal) : H.Legal := by
  cases h with
  | addTerm => exact hG
  | add a _ _ hxy =>
      intro b hb
      cases List.mem_cons.mp hb with
      | inl e => subst e; exact hxy
      | inr hb => exact hG b hb
  | identify x y _ _ hxy h1 h2 =>
      exact (identify_legal_iff hxy).mpr
        ⟨hG, fun a ha => ⟨h1 a ha, h2 a ha⟩⟩

theorem refusedReach_legal {G H : St} (h : RefusedReach G H)
    (hG : G.Legal) : H.Legal := by
  induction h with
  | stay => exact hG
  | step _ st ih => exact refusedStep_legal st ih

/-- Along refused reachability legality is an invariant in both
directions: a loop is never created and never cleared
(fm owner: `CarryingMapObstruction.Reach.legal_iff`). -/
theorem refusedReach_legal_iff {G H : St} (h : RefusedReach G H) :
    G.Legal ↔ H.Legal := by
  constructor
  · exact refusedReach_legal h
  · intro hH a ha hloop
    obtain ⟨q, hq⟩ := obstruction_persists_refused h ha
    exact hH _ hq (by simp [mapAtom, hloop])

/-- The unrestricted system destroys legality in one step, two ways:
adding a loop atom, and identifying the endpoints of an asserted
atom. Removal and term-addition preserve it. -/
theorem step_add_loop_destroys_legal :
    RewriteStep ⟨1, []⟩ ⟨1, [⟨Rel.r, 0, 0⟩]⟩ ∧
    (⟨1, []⟩ : St).Legal ∧ ¬ (⟨1, [⟨Rel.r, 0, 0⟩]⟩ : St).Legal := by
  refine ⟨RewriteStep.add _ _ (by decide) (by decide), fun a ha => (List.not_mem_nil ha).elim, ?_⟩
  intro hL
  exact hL _ List.mem_cons_self rfl

theorem step_identify_atom_destroys_legal :
    RewriteStep twoBetween (twoBetween.identify 0 1) ∧
    twoBetween.Legal ∧ ¬ (twoBetween.identify 0 1).Legal :=
  ⟨RewriteStep.identify _ 0 1 (by decide) (by decide) (by decide),
   fun a ha => by
     have : a = ⟨Rel.r, 0, 1⟩ := by simpa [twoBetween] using ha
     rw [this]; decide,
   fun hL => ((identify_legal_iff (by decide : (0:Nat) < 1)).mp hL).2
     ⟨Rel.r, 0, 1⟩ List.mem_cons_self |>.1 ⟨rfl, rfl⟩⟩

theorem step_remove_preserves_legal {G : St} {a : Atom} (hG : G.Legal) :
    (G.remove a).Legal :=
  fun b hb => hG b (mem_del_mem hb)

/-! ## F.7 Carrying composition, distinct endpoints, removal -/

theorem Carries.id (G : St) : Carries id G G := fun _a ha => ha

/-- Carrying maps compose (fm owner: `CarryingMapObstruction.Carries.comp`,
there with term/name clauses; here the asserted-atom clause, which is
the clause persistence reads). -/
theorem Carries.comp {q₁ q₂ : Nat → Nat} {G H K : St}
    (h₁ : Carries q₁ G H) (h₂ : Carries q₂ H K) :
    Carries (fun t => q₂ (q₁ t)) G K := by
  intro a ha
  rw [mapAtom_comp]
  exact h₂ _ (h₁ a ha)

/-- A refused step carries with distinct endpoints preserved for every
asserted apart atom, not only when the end state is assumed legal:
the identification side conditions do the work. -/
theorem refusedStep_carries_apart {G H : St} (h : RefusedStep G H) :
    ∃ q, Carries q G H ∧ ∀ a ∈ G.A, a.x ≠ a.y → q a.x ≠ q a.y := by
  cases h with
  | addTerm => exact ⟨id, fun a ha => ha, fun _ _ hne => hne⟩
  | add a _ _ _ =>
      exact ⟨id, fun b hb => List.mem_cons_of_mem a hb, fun _ _ hne => hne⟩
  | identify x y _ _ hxy h1 h2 =>
      refine ⟨idMap x y, fun a ha => List.mem_map_of_mem ha, ?_⟩
      intro a ha hne hq
      rcases (idMap_eq_iff hxy).mp hq with h | ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact hne h
      · exact h1 a ha ⟨e1, e2⟩
      · exact h2 a ha ⟨e1, e2⟩

/-- Distinct-endpoint persistence along refused reachability, by
composition of the step carrying maps. -/
theorem refusedReach_carries_apart {G H : St} (h : RefusedReach G H) :
    ∃ q, Carries q G H ∧ ∀ a ∈ G.A, a.x ≠ a.y → q a.x ≠ q a.y := by
  induction h with
  | stay => exact ⟨id, Carries.id _, fun _ _ hne => hne⟩
  | step _ st ih =>
      obtain ⟨q₁, hq₁, hap₁⟩ := ih
      obtain ⟨q₂, hq₂, hap₂⟩ := refusedStep_carries_apart st
      refine ⟨fun t => q₂ (q₁ t), hq₁.comp hq₂, ?_⟩
      intro a ha hne
      exact hap₂ _ (hq₁ a ha) (hap₁ a ha hne)

/-- The carrying map is existential, not canonical data: on the
atom-free state every map carries. Persistence theorems therefore
state `∃ q`, and no theorem here reads a chosen `q` as identity of
terms across a step. -/
theorem carries_not_unique :
    Carries id ⟨2, []⟩ ⟨2, []⟩ ∧ Carries (fun _ => 0) ⟨2, []⟩ ⟨2, []⟩ ∧
    (fun t : Nat => t) ≠ (fun _ => 0) :=
  ⟨fun a ha => (List.not_mem_nil ha).elim, fun a ha => (List.not_mem_nil ha).elim, by
   intro h
   have h1 := congrFun h 1
   simp at h1⟩

theorem del_length {a : Atom} {l : List Atom} (h : a ∈ l) :
    (del a l).length + 1 = l.length := by
  induction l with
  | nil => cases h
  | cons b l ih =>
      by_cases e : a = b
      · subst e; simp only [del, if_true, List.length_cons]
      · have h' : a ∈ l := by
          cases List.mem_cons.mp h with
          | inl e' => exact absurd e' e
          | inr h' => exact h'
        simp only [del, if_neg e, List.length_cons]
        have := ih h'
        omega

theorem remove_length {G : St} {a : Atom} (h : a ∈ G.A) :
    (G.remove a).A.length + 1 = G.A.length :=
  del_length h

theorem refusedStep_count_le {G H : St} (h : RefusedStep G H) :
    G.A.length ≤ H.A.length := by
  cases h with
  | addTerm => exact Nat.le_refl _
  | add a _ _ _ => simp
  | identify x y _ _ _ _ _ => simp [St.identify]

theorem refusedReach_count_le {G H : St} (h : RefusedReach G H) :
    G.A.length ≤ H.A.length := by
  induction h with
  | stay => exact Nat.le_refl _
  | step _ st ih => exact Nat.le_trans ih (refusedStep_count_le st)

/-- Removal destroys the removed atom when its occurrence is unique,
and the identity map then does not carry: removal is exactly the
step with no carrying map for the removed assertion. -/
theorem remove_destroys_atom {G : St} {a : Atom} (h : a ∈ G.A)
    (hu : a ∉ del a G.A) :
    a ∉ (G.remove a).A ∧ ¬ Carries id G (G.remove a) := by
  refine ⟨hu, fun hc => hu (hc a h)⟩

/-- Every asserted atom is removable in one unrestricted step, and
removal followed by identification clears the obstruction to a legal
atom-free state (`obstruction_lost_with_removal` is the instance).
Atom survival is therefore false in the unrestricted system for
every atom, not only the fixture. -/
theorem any_atom_removable {G : St} {a : Atom} (h : a ∈ G.A) :
    RewriteStep G (G.remove a) ∧ (G.remove a).A.length < G.A.length := by
  refine ⟨RewriteStep.remove G a h, ?_⟩
  have := remove_length h
  omega


/-! ## F.7b Exact hypotheses of the collapse

The criterion `unrestricted_reach_iff` assumes both states well-formed.
Exactly one of those hypotheses is load-bearing: the target's. The
source's atoms are removed first, well-formed or not. And each of the
four rewrite constructors is necessary: deleting any one of them (as a
step shape) makes some pair that the full system reaches unreachable,
by a monotone invariant proved through the owner's `Aleph.Chains.least`.
The shapes below are predicates on steps, not parallel step inductives:
a restriction of `RewriteStep` avoiding one constructor is contained in
the corresponding shape. -/

/-- Exact criterion: target well-formedness alone suffices; source
well-formedness is not assumed and not needed. -/
theorem unrestricted_reach_iff_target_wf {G H : St} (hH : H.WF) :
    RewriteReach G H ↔ (0 < G.n → 0 < H.n) := by
  constructor
  · intro h hpos
    exact nonempty_never_reaches_empty h hpos
  · intro h
    obtain ⟨gn, gA⟩ := G
    obtain ⟨hn, hA⟩ := H
    refine ((reach_remove_all gn gA).trans ?_).trans
      (reach_add_atoms hn hA hH)
    by_cases hgn : gn = 0
    · subst hgn
      have h1 := reach_add_terms 0 hn
      simp only [Nat.zero_add] at h1
      exact h1
    · exact reach_adjust (Nat.pos_of_ne_zero hgn)
        (h (Nat.pos_of_ne_zero hgn))

/-- Target well-formedness is necessary: from a well-formed source every
reached state is well-formed (`reach_wf`), so the non-well-formed
nonempty target `⟨1, [r 0 5]⟩` is unreachable although the numerical
criterion `(0 < 1 → 0 < 1)` holds. Without `hH` the iff is false. -/
theorem target_wf_necessary :
    ¬ (⟨1, [⟨Rel.r, 0, 5⟩]⟩ : St).WF ∧
    (0 < (⟨1, []⟩ : St).n → 0 < (⟨1, [⟨Rel.r, 0, 5⟩]⟩ : St).n) ∧
    ¬ RewriteReach ⟨1, []⟩ ⟨1, [⟨Rel.r, 0, 5⟩]⟩ := by
  refine ⟨?_, fun h => h, fun hreach => ?_⟩
  · intro hWF
    have hlt := (hWF ⟨Rel.r, 0, 5⟩ List.mem_cons_self).2
    exact absurd hlt (by decide)
  · have hWF := reach_wf (G := (⟨1, []⟩ : St))
      (fun a ha => (List.not_mem_nil ha).elim) hreach
    have hlt := (hWF ⟨Rel.r, 0, 5⟩ List.mem_cons_self).2
    exact absurd hlt (by decide)

/-- Step shapes with one constructor deleted. -/
def NoRemoveStep (G H : St) : Prop :=
  H = ⟨G.n + 1, G.A⟩ ∨
  (∃ a, a.x < G.n ∧ a.y < G.n ∧ H = ⟨G.n, a :: G.A⟩) ∨
  (∃ x y, x < G.n ∧ y < G.n ∧ x < y ∧ H = G.identify x y)

def NoIdentifyStep (G H : St) : Prop :=
  H = ⟨G.n + 1, G.A⟩ ∨
  (∃ a, a.x < G.n ∧ a.y < G.n ∧ H = ⟨G.n, a :: G.A⟩) ∨
  (∃ a, a ∈ G.A ∧ H = G.remove a)

def NoAddTermStep (G H : St) : Prop :=
  (∃ a, a.x < G.n ∧ a.y < G.n ∧ H = ⟨G.n, a :: G.A⟩) ∨
  (∃ a, a ∈ G.A ∧ H = G.remove a) ∨
  (∃ x y, x < G.n ∧ y < G.n ∧ x < y ∧ H = G.identify x y)

def NoAddAtomStep (G H : St) : Prop :=
  H = ⟨G.n + 1, G.A⟩ ∨
  (∃ a, a ∈ G.A ∧ H = G.remove a) ∨
  (∃ x y, x < G.n ∧ y < G.n ∧ x < y ∧ H = G.identify x y)

/-- Refusal is contained in the no-removal shape: the refusal
restriction deletes removal (and more: loop-adding and
endpoint-identification, §F.8). -/
theorem refusedStep_noRemove {G H : St} (h : RefusedStep G H) :
    NoRemoveStep G H := by
  cases h with
  | addTerm => exact Or.inl rfl
  | add a hx hy _ => exact Or.inr (Or.inl ⟨a, hx, hy, rfl⟩)
  | identify x y hx hy hxy _ _ =>
      exact Or.inr (Or.inr ⟨x, y, hx, hy, hxy, rfl⟩)

/-- Without removal, atom count never decreases. -/
theorem noRemove_count_mono {G H : St}
    (h : Aleph.Chains.Path NoRemoveStep G H) :
    G.A.length ≤ H.A.length :=
  Aleph.Chains.least NoRemoveStep (fun G H => G.A.length ≤ H.A.length)
    (fun _ => Nat.le_refl _) (fun _ _ _ => Nat.le_trans)
    (by
      intro G H hstep
      rcases hstep with rfl | ⟨a, -, -, rfl⟩ | ⟨x, y, -, -, -, rfl⟩
      · exact Nat.le_refl _
      · simp
      · simp [St.identify]) h

/-- Without identification, term count never decreases. -/
theorem noIdentify_n_mono {G H : St}
    (h : Aleph.Chains.Path NoIdentifyStep G H) : G.n ≤ H.n :=
  Aleph.Chains.least NoIdentifyStep (fun G H => G.n ≤ H.n)
    (fun _ => Nat.le_refl _) (fun _ _ _ => Nat.le_trans)
    (by
      intro G H hstep
      rcases hstep with rfl | ⟨a, -, -, rfl⟩ | ⟨a, -, rfl⟩
      · show G.n ≤ G.n + 1; omega
      · exact Nat.le_refl _
      · exact Nat.le_refl _) h

/-- Without add-term, term count never increases. -/
theorem noAddTerm_n_antitone {G H : St}
    (h : Aleph.Chains.Path NoAddTermStep G H) : H.n ≤ G.n :=
  Aleph.Chains.least NoAddTermStep (fun G H => H.n ≤ G.n)
    (fun _ => Nat.le_refl _) (fun _ _ _ h₁ h₂ => Nat.le_trans h₂ h₁)
    (by
      intro G H hstep
      rcases hstep with ⟨a, -, -, rfl⟩ | ⟨a, -, rfl⟩ |
        ⟨x, y, -, -, -, rfl⟩
      · exact Nat.le_refl _
      · exact Nat.le_refl _
      · show G.n - 1 ≤ G.n; omega) h

/-- Without add-atom, atom count never increases. -/
theorem noAddAtom_count_antitone {G H : St}
    (h : Aleph.Chains.Path NoAddAtomStep G H) :
    H.A.length ≤ G.A.length :=
  Aleph.Chains.least NoAddAtomStep
    (fun G H => H.A.length ≤ G.A.length)
    (fun _ => Nat.le_refl _) (fun _ _ _ h₁ h₂ => Nat.le_trans h₂ h₁)
    (by
      intro G H hstep
      rcases hstep with rfl | ⟨a, ha, rfl⟩ | ⟨x, y, -, -, -, rfl⟩
      · exact Nat.le_refl _
      · have := remove_length ha; omega
      · simp [St.identify]) h

/-- Each constructor is necessary for the collapse: for each deleted
constructor there is a pair reached by the full system (by the exact
criterion) and unreachable without it (by the invariant). Removal:
`obstructed → ⟨1, []⟩`. Identification: `⟨2, []⟩ → ⟨1, []⟩`.
Add-term: `⟨1, []⟩ → ⟨2, []⟩`. Add-atom: `⟨1, []⟩ → ⟨1, [r 0 0]⟩`.
No constructor is redundant, and the collapse is not a theorem about
any proper sub-system obtained by deleting one. -/
theorem rewrite_constructors_each_necessary :
    (RewriteReach obstructed ⟨1, []⟩ ∧
      ¬ Aleph.Chains.Path NoRemoveStep obstructed ⟨1, []⟩) ∧
    (RewriteReach ⟨2, []⟩ ⟨1, []⟩ ∧
      ¬ Aleph.Chains.Path NoIdentifyStep ⟨2, []⟩ ⟨1, []⟩) ∧
    (RewriteReach ⟨1, []⟩ ⟨2, []⟩ ∧
      ¬ Aleph.Chains.Path NoAddTermStep ⟨1, []⟩ ⟨2, []⟩) ∧
    (RewriteReach ⟨1, []⟩ ⟨1, [⟨Rel.r, 0, 0⟩]⟩ ∧
      ¬ Aleph.Chains.Path NoAddAtomStep ⟨1, []⟩ ⟨1, [⟨Rel.r, 0, 0⟩]⟩) := by
  have wf_empty : ∀ n, (⟨n, []⟩ : St).WF :=
    fun _ a ha => (List.not_mem_nil ha).elim
  refine ⟨⟨obstruction_lost_with_removal.1, fun h => ?_⟩,
    ⟨(unrestricted_reach_iff_target_wf (wf_empty 1)).mpr (fun _ => by decide),
      fun h => absurd (noIdentify_n_mono h) (by decide)⟩,
    ⟨(unrestricted_reach_iff_target_wf (wf_empty 2)).mpr (fun _ => by decide),
      fun h => absurd (noAddTerm_n_antitone h) (by decide)⟩,
    ⟨(unrestricted_reach_iff_target_wf ?_).mpr (fun _ => by decide),
      fun h => by have := noAddAtom_count_antitone h; simp at this⟩⟩
  · have := noRemove_count_mono h
    simp [obstructed] at this
  · intro a ha
    have : a = ⟨Rel.r, 0, 0⟩ := by simpa using ha
    subst this
    decide

/-- What the collapse does not establish about One. The substrate atom
is removable and the obstruction state reaches an atom-free legal
state; simultaneously, at the owner, a `One.Kernel.O` obstruction
persists under every postprocessing of the report
(`One.Kernel.postprocess_preserves_O`) and blocks every decoder
(`One.Kernel.O_blocks_factors`). Rewriting collapse and kernel
persistence are compatible because they are about different terms:
admitted removal/identification of asserted atoms vs a fixed
report/demand pair. Neither substitutes for the other, and no
authority is minted. -/
theorem collapse_not_one_refutation :
    RewriteReach obstructed ⟨1, []⟩ ∧
    (∀ {X R Q T : Type} {π : X → R} {ν : X → Q} {a b : X},
      One.Kernel.O π ν a b → ∀ g : R → T,
        One.Kernel.O (fun x => g (π x)) ν a b ∧
        ¬ One.Kernel.Factors π ν) ∧
    One.AuthorityEffect.none ≠ One.AuthorityEffect.claimed :=
  ⟨obstruction_lost_with_removal.1,
   fun o g => ⟨One.Kernel.postprocess_preserves_O o g,
     One.Kernel.O_blocks_factors o⟩,
   by decide⟩

/-- Existing-One restriction check, formal side: `One.Fence.Refused`
enumerates refused primitives with exposure accounting
(`exposed .numeralOne = [.number, .name]`, `minExposure ≤ …`); it
imposes no restriction on `RewriteStep`. The step restriction that
restores persistence here is `RefusedStep`, a substrate restriction,
and it excludes removal of the obstructed atom. -/
theorem fence_refused_not_step_restriction :
    One.Fence.exposed One.Fence.Encoding.numeralOne =
      [One.Fence.Refused.number, One.Fence.Refused.name] ∧
    One.Fence.minExposure ≤
      (One.Fence.exposed One.Fence.Encoding.numeralOne).length ∧
    ¬ RefusedStep obstructed (obstructed.remove ⟨Rel.r, 0, 1⟩) := by
  refine ⟨rfl, One.Fence.exposure_at_least _, fun h => ?_⟩
  have hlen := refusedStep_count_le h
  simp [obstructed, St.remove, del] at hlen

/-! ## F.8 The weakest restriction restoring persistence

A restriction is a subrelation of `RewriteStep`. The two persistence
clauses are atom-count non-decrease and legal-state preservation.
`RefusedStep` satisfies both; and on legal well-formed states it is
the greatest restriction satisfying both: any rewrite step satisfying
both is already a refused step. That is the weakest restriction
restoring persistence, in the precise sense of maximality among
restrictions. Each clause is necessary (fixtures below). -/

def PersistenceClauses (G H : St) : Prop :=
  G.A.length ≤ H.A.length ∧ (G.Legal → H.Legal)

theorem refusedStep_clauses {G H : St} (h : RefusedStep G H) :
    RewriteStep G H ∧ PersistenceClauses G H :=
  ⟨refusedStep_rewriteStep h, refusedStep_count_le h,
   refusedStep_legal h⟩

theorem persistenceStep_maximal {G H : St} (_hG : G.WF) (hL : G.Legal)
    (h : RewriteStep G H) (hc : PersistenceClauses G H) :
    RefusedStep G H := by
  cases h with
  | addTerm => exact RefusedStep.addTerm G
  | add a hx hy =>
      have hH := hc.2 hL
      have hxy : a.x ≠ a.y := hH a List.mem_cons_self
      exact RefusedStep.add G a hx hy hxy
  | remove a ha =>
      have hlen := remove_length ha
      have hc1 := hc.1
      omega
  | identify x y hx hy hxy =>
      have hH : (G.identify x y).Legal := hc.2 hL
      have hno := ((identify_legal_iff hxy).mp hH).2
      exact RefusedStep.identify G x y hx hy hxy
        (fun a ha => (hno a ha).1) (fun a ha => (hno a ha).2)

/-- Weakest-restriction theorem, bundled: `RefusedStep` is a
persistence restriction, and every persistence restriction agrees
with it from above on legal well-formed states (it is contained in
`RefusedStep` there). Persistence itself is
`refusedReach_carries_apart` + `refusedReach_legal_iff` +
`refusedReach_count_le`. -/
theorem weakest_restriction :
    (∀ G H, RefusedStep G H → RewriteStep G H ∧ PersistenceClauses G H) ∧
    (∀ (R : St → St → Prop),
      (∀ G H, R G H → RewriteStep G H ∧ PersistenceClauses G H) →
      ∀ G H, G.WF → G.Legal → R G H → RefusedStep G H) :=
  ⟨fun _ _ h => refusedStep_clauses h,
   fun R hR G H hG hL h => by
     obtain ⟨hstep, hc⟩ := hR G H h
     exact persistenceStep_maximal hG hL hstep hc⟩

/-- The count clause is necessary: this removal preserves legality
and even carries (the removed atom's image is another asserted atom),
but decreases the count, is not refused, and the removed atom itself
does not survive. Without the count clause the maximality statement
is false. -/
def countFixture : St := ⟨4, [⟨Rel.r, 0, 1⟩, ⟨Rel.r, 2, 3⟩, ⟨Rel.r, 2, 3⟩]⟩

theorem count_clause_necessary :
    RewriteStep countFixture (countFixture.remove ⟨Rel.r, 0, 1⟩) ∧
    (countFixture.Legal → (countFixture.remove ⟨Rel.r, 0, 1⟩).Legal) ∧
    ¬ PersistenceClauses countFixture
      (countFixture.remove ⟨Rel.r, 0, 1⟩) ∧
    ⟨Rel.r, 0, 1⟩ ∉ (countFixture.remove ⟨Rel.r, 0, 1⟩).A := by
  refine ⟨RewriteStep.remove _ _ List.mem_cons_self,
    fun hL => step_remove_preserves_legal hL, ?_, by
      simp [countFixture, St.remove, del]⟩
  intro hc
  have hlen := hc.1
  simp [countFixture, St.remove, del] at hlen

/-- The legal clause is necessary: adding a loop atom satisfies the
count clause and is a rewrite step, but is not refused and destroys
legality. Without the legal clause maximality is false. -/
theorem legal_clause_necessary :
    RewriteStep ⟨1, []⟩ ⟨1, [⟨Rel.r, 0, 0⟩]⟩ ∧
    (⟨1, []⟩ : St).A.length ≤ (⟨1, [⟨Rel.r, 0, 0⟩]⟩ : St).A.length ∧
    ¬ RefusedStep ⟨1, []⟩ ⟨1, [⟨Rel.r, 0, 0⟩]⟩ := by
  refine ⟨RewriteStep.add _ _ (by decide) (by decide), by decide, ?_⟩
  intro h
  have hL : (⟨1, [⟨Rel.r, 0, 0⟩]⟩ : St).Legal :=
    refusedStep_legal h (fun a ha => (List.not_mem_nil ha).elim)
  exact hL _ List.mem_cons_self rfl

/-! ## F.9 Atom survival vs witnessed difference; Genesis; lift/forget -/

/-- The asserted apartness relation of a state. -/
def assertedApart (G : St) (u v : Nat) : Prop :=
  (∃ rel, (⟨rel, u, v⟩ : Atom) ∈ G.A) ∧ u ≠ v

theorem assertedApart_irrefl (G : St) :
    One.Kernel.Irrefl (assertedApart G) :=
  fun _ h => h.2 rfl

/-- A surviving apart atom is a witnessed irreflexive difference in
the owner's sense (`One.Kernel.Witnessed`; fm analogue
`Aleph.Relation.Witnessed`, same fields). -/
theorem atom_gives_witnessed {G : St} {a : Atom} (ha : a ∈ G.A)
    (hne : a.x ≠ a.y) : Nonempty (One.Kernel.Witnessed Nat) :=
  ⟨⟨assertedApart G, assertedApart_irrefl G, a.x, a.y,
    ⟨⟨a.rel, ha⟩, hne⟩⟩⟩

theorem legal_atom_gives_witnessed {G : St} {a : Atom} (hG : G.Legal)
    (ha : a ∈ G.A) : Nonempty (One.Kernel.Witnessed Nat) :=
  atom_gives_witnessed ha (hG a ha)

/-- The converse fails: a witnessed irreflexive difference need not
be an asserted atom, and removing the atom does not remove the
difference. Atom survival (persistence above) and witnessed
difference are different statements; neither is a substitute for the
other. -/
theorem witnessed_not_atom_survival :
    Nonempty (One.Kernel.Witnessed Nat) ∧
    (⟨1, []⟩ : St).A = [] ∧
    ⟨Rel.r, 0, 1⟩ ∉ (obstructed.remove ⟨Rel.r, 0, 1⟩).A ∧
    (0 : Nat) ≠ 1 := by
  refine ⟨⟨⟨fun u v => u ≠ v, fun _ h => h rfl, 0, 1, by decide⟩⟩,
    rfl, by simp [obstructed, St.remove, del], by decide⟩

/-- No universal Genesis state: no well-formed state both reaches
every well-formed state and is reached from every nonempty
well-formed state. The empty state is a one-way origin
(`unrestricted_reach_iff`); every nonempty state fails to reach it.
Genesis is not a state with both directions. -/
theorem no_universal_genesis :
    ¬ ∃ G : St, G.WF ∧ (∀ H, H.WF → RewriteReach G H) ∧
      (∀ H, H.WF → 0 < H.n → RewriteReach H G) := by
  rintro ⟨G, hG, hfrom, hto⟩
  by_cases hn : G.n = 0
  · have h := hto ⟨1, []⟩ (fun a ha => (List.not_mem_nil ha).elim) (by decide)
    have hpos := nonempty_never_reaches_empty h (by decide)
    omega
  · have h := hfrom ⟨0, []⟩ (fun a ha => (List.not_mem_nil ha).elim)
    have hpos := nonempty_never_reaches_empty h (Nat.pos_of_ne_zero hn)
    simp at hpos

/-- Owner agreement: the substrate Genesis boundary conjoined with
`Aleph.Models.Genesis` (stray carrier unreachable; anti-saturation is
not unboundedness) and the capacity owner's empty-expression lift
refusal. Three owners, three statements, no identification. -/
theorem genesis_owner_agreement :
    (¬ ∃ G : St, G.WF ∧ (∀ H, H.WF → RewriteReach G H) ∧
      (∀ H, H.WF → 0 < H.n → RewriteReach H G)) ∧
    ¬ Aleph.Models.Genesis.ReachableStray
      Aleph.Models.Genesis.StrayCarrier.stray ∧
    (Aleph.Models.Genesis.AntiSaturated
      Aleph.Models.Genesis.emptyGrowth ∧
     ¬ Aleph.Models.Genesis.Unbounded
      Aleph.Models.Genesis.emptyGrowth) :=
  ⟨no_universal_genesis, Aleph.Models.Genesis.stray_not_reachable,
   Aleph.Models.Genesis.antiSaturation_not_unbounded⟩

/-- Lift then forget is identity on the nose for a fresh term:
adding a term (lift) and identifying it back into term 0 (forget)
returns the state, atoms included. This is the substrate instance of
the owner word law `F (L x) = x` (`One.Dual.Words.sound`). -/
theorem lift_forget_roundtrip {G : St} (hG : G.WF) (hpos : 0 < G.n) :
    (⟨G.n + 1, G.A⟩ : St).identify 0 G.n = G := by
  obtain ⟨gn, gA⟩ := G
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
  simp [St.identify, key gA hG]

/-- Forget then lift is not identity: identifying the endpoints of
the asserted atom and adding a term back gives a loop atom, a
different and illegal state. The round trip is one-way, exactly the
owner's `loss` phenomenon. -/
theorem forget_lift_not_identity :
    (⟨(twoBetween.identify 0 1).n + 1, (twoBetween.identify 0 1).A⟩ : St) ≠
      twoBetween ∧
    ¬ (⟨(twoBetween.identify 0 1).n + 1,
        (twoBetween.identify 0 1).A⟩ : St).Legal := by
  constructor
  · intro h
    have hA := congrArg St.A h
    simp [twoBetween, St.identify, mapAtom, idMap] at hA
  · intro hL
    exact hL ⟨Rel.r, 0, 0⟩ List.mem_cons_self rfl

/-- Owner word-algebra transport: lift/forget words over `Nat`
(`L = succ`, `F = pred`) satisfy the owner's normal-form soundness,
and the owner's `loss` gives the off-image collision. No parallel
word algebra is defined here. -/
theorem liftForget_word_sound (w : List One.Dual.Words.Op) (x : Nat) :
    One.Dual.Words.eval Nat.succ Nat.pred w x =
      One.Dual.Words.read Nat.succ Nat.pred x (One.Dual.Words.norm w) :=
  One.Dual.Words.sound Nat.succ Nat.pred (fun _ => rfl) w x

theorem liftForget_loss :
    ∃ b, b ≠ 0 ∧ Nat.pred b = Nat.pred 0 :=
  One.Dual.Words.loss Nat.succ Nat.pred (fun _ => rfl) 0
    (fun x h => Nat.succ_ne_zero x h)


/-! ## F.9b Atom vs witnessed vs protected; identification/removal/refusal

Four notions that the collapse and persistence theorems keep apart:

* an *asserted atom* `a ∈ G.A` — substrate data, removable;
* a *witnessed difference* `One.Kernel.Witnessed` — an irreflexive
  relation holding of two points; survives removal of any atom;
* a *protected atom* — an asserted apart atom under a restriction that
  carries it with distinct endpoints (`Protects` below); protection is
  a property of the restriction, not of the atom alone;
* the three operations on atoms: *identification* (merges endpoints,
  creates a loop from an apart atom), *removal* (deletes the atom,
  preserves legality), *refusal* (the restriction excluding both for
  asserted apart atoms, and excluding loop-adding). -/

/-- A restriction `R` protects the atoms in `P` if every asserted apart
atom in `P` is carried, with distinct endpoints, along every `R`-path.
Protection is relative to `R`: the same atom is protected under refusal
and unprotected unrestricted (next theorems). -/
def Protects (R : St → St → Prop) (P : List Atom) : Prop :=
  ∀ G H, R G H → ∀ a ∈ P, a ∈ G.A → a.x ≠ a.y →
    ∃ q, mapAtom q a ∈ H.A ∧ q a.x ≠ q a.y

/-- Refusal protects every atom list: protection under `RefusedReach`
needs no per-atom declaration, because the side conditions already
exclude removal and endpoint-identification for all asserted atoms. -/
theorem refusedReach_protects (P : List Atom) :
    Protects RefusedReach P := by
  intro G H h a _ ha hne
  obtain ⟨q, hq, hap⟩ := refusedReach_carries_apart h
  exact ⟨q, hq a ha, hap a ha hne⟩

/-- The unrestricted system protects no asserted apart atom: from any
well-formed nonempty state asserting one, the atom-free legal state
`⟨1, []⟩` is reached, where no image of the atom is asserted. -/
theorem rewriteReach_protects_no_atom {G : St} {a : Atom}
    (_hG : G.WF) (_hpos : 0 < G.n) (ha : a ∈ G.A) (hne : a.x ≠ a.y) :
    ¬ Protects RewriteReach [a] := by
  intro hprot
  have hreach : RewriteReach G ⟨1, []⟩ :=
    (unrestricted_reach_iff_target_wf
      (fun b hb => (List.not_mem_nil hb).elim)).mpr (fun _ => by decide)
  obtain ⟨q, hq, -⟩ := hprot G ⟨1, []⟩ hreach a List.mem_cons_self ha hne
  cases hq

/-- Refusal blocks each destructive operation on the obstructed atom
separately: removal (count would decrease) and identification of its
endpoints (legality would be destroyed). Unrestricted, both steps
exist. Identification and removal are different destructions:
identification keeps an atom, as a loop; removal keeps legality and
deletes the atom. -/
theorem refusal_blocks_removal_and_identification :
    RewriteStep obstructed (obstructed.remove ⟨Rel.r, 0, 1⟩) ∧
    RewriteStep obstructed (obstructed.identify 0 1) ∧
    ¬ RefusedStep obstructed (obstructed.remove ⟨Rel.r, 0, 1⟩) ∧
    ¬ RefusedStep obstructed (obstructed.identify 0 1) ∧
    (obstructed.identify 0 1).A = [⟨Rel.r, 0, 0⟩] ∧
    ¬ (obstructed.identify 0 1).Legal ∧
    (obstructed.remove ⟨Rel.r, 0, 1⟩).Legal ∧
    ⟨Rel.r, 0, 1⟩ ∉ (obstructed.remove ⟨Rel.r, 0, 1⟩).A := by
  refine ⟨RewriteStep.remove _ _ List.mem_cons_self,
    RewriteStep.identify _ 0 1 (by decide) (by decide) (by decide),
    fence_refused_not_step_restriction.2.2, fun h => ?_, rfl, ?_,
    step_remove_preserves_legal obstruction_lost_with_removal.2.2,
    by simp [obstructed, St.remove, del]⟩
  · have hL := refusedStep_legal h obstruction_lost_with_removal.2.2
    exact hL ⟨Rel.r, 0, 0⟩ List.mem_cons_self rfl
  · intro hL
    exact hL ⟨Rel.r, 0, 0⟩ List.mem_cons_self rfl

/-- The four notions, separated in one bundle. (1) Asserted apart atom
gives a witnessed difference and is protected under refusal.
(2) Witnessed difference with no atom at all, and removal of the atom
does not remove the difference. (3) Asserted loop atom: an atom, but
no apartness and no witnessed difference from it, and adding it is
refused — asserted does not imply witnessed or protected.
(4) The same apart atom is unprotected unrestricted. -/
theorem atom_witnessed_protected_separations :
    (⟨Rel.r, 0, 1⟩ ∈ obstructed.A ∧
      Nonempty (One.Kernel.Witnessed Nat) ∧
      Protects RefusedReach [⟨Rel.r, 0, 1⟩]) ∧
    (Nonempty (One.Kernel.Witnessed Nat) ∧
      (⟨1, []⟩ : St).A = [] ∧ (0 : Nat) ≠ 1) ∧
    (⟨Rel.r, 0, 0⟩ ∈ (⟨1, [⟨Rel.r, 0, 0⟩]⟩ : St).A ∧
      ¬ assertedApart ⟨1, [⟨Rel.r, 0, 0⟩]⟩ 0 0 ∧
      ¬ RefusedStep ⟨1, []⟩ ⟨1, [⟨Rel.r, 0, 0⟩]⟩) ∧
    ¬ Protects RewriteReach [⟨Rel.r, 0, 1⟩] := by
  refine ⟨⟨List.mem_cons_self,
      legal_atom_gives_witnessed obstruction_lost_with_removal.2.2
        List.mem_cons_self,
      refusedReach_protects _⟩,
    ⟨witnessed_not_atom_survival.1, rfl, by decide⟩,
    ⟨List.mem_cons_self, fun h => h.2 rfl,
      legal_clause_necessary.2.2⟩,
    rewriteReach_protects_no_atom (G := obstructed) (a := ⟨Rel.r, 0, 1⟩)
      (by intro b hb
          have : b = ⟨Rel.r, 0, 1⟩ := by simpa [obstructed] using hb
          subst this; decide)
      (by decide) List.mem_cons_self (by decide)⟩

/-! ## G.1 Carrier, demand, obstruction, repair axes -/

/-- Obstruction for a FIXED report is the owner's `One.Kernel.O`
(collision with unequal demand); no parallel definition. -/
abbrev Obstruction {C R Q : Type} (π : C → R) (ν : C → Q) (a b : C) : Prop :=
  One.Kernel.O π ν a b

theorem obstruction_blocks_same_report {C R Q : Type} {π : C → R} {ν : C → Q}
    {a b : C} (o : Obstruction π ν a b) :
    ¬ ∃ d : R → Q, ∀ x, ν x = d (π x) :=
  fun ⟨d, hd⟩ => One.Kernel.O_blocks_factors o
    ⟨d, fun x => (hd x).symm⟩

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

/-- Typed refusal: carries the original obstruction, a token, and
    `One.AuthorityEffect.none`. It certifies the CURRENT report's obstruction,
    not exhaustion of repairs. -/
structure TypedRefusal {C R Q : Type} (π : C → R) (ν : C → Q) (a b : C) where
  witness : Obstruction π ν a b
  token : Nat
  effect : One.AuthorityEffect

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
      r.effect = One.AuthorityEffect.none ∧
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


/-! ## G.2b Failure-to-find vs certified exhaustion, at the owners

Failure-to-find comes in four shapes above — zero budget (`pending`),
list exhaustion (`noneInList`), typed refusal, absent supplied witness
(`grow` falling through) — and none of them is certified exhaustion.
Certified exhaustion is a proof over all admitted candidates:
`RepairExhausted` here, and at the capacity owner the `stuck`
constructor of `Aleph.Capacity.EvolutionStep`, whose field is exactly
such a universal proof over admissible lifts. A single resolving
admissible lift refutes the stuck form, just as a single repair witness
refutes `RepairExhausted`. -/

/-- All four failure-to-find shapes coexist with an existing repair;
none implies certified exhaustion. -/
theorem failure_to_find_not_exhaustion :
    search 0 [true] = .pending ∧
    search 1 [false] = .noneInList ∧
    Nonempty (TypedRefusal (fun _ : Bool => false) (fun b : Bool => b)
      false true) ∧
    (∃ r : TypedRefusal (fun _ : Bool => false) (fun b : Bool => b)
        false true,
      grow (⟨none, 7⟩ : Cell fullBoolAlgebra (fun b : Bool => b))
          obstructionBool = Sum.inr r) ∧
    Nonempty (RepairWitness fullBoolAlgebra (fun b : Bool => b)) ∧
    ¬ RepairExhausted fullBoolAlgebra (fun b : Bool => b) :=
  ⟨rfl, rfl, refusal_not_exhaustion.1,
   ⟨⟨obstructionBool, 7, .none⟩, rfl⟩,
   fullBool_repair, repair_not_exhausted fullBoolWitness⟩

/-- The owner's certified-exhaustion form: `EvolutionStep.stuck` is
constructible exactly from a proof over all admissible lifts that none
resolves the need (`Aleph.Capacity.Resolves` is the owner's
`One.Kernel.FiberConstant` of the stage representation). No search
outcome, budget state or refusal constructs it. -/
theorem stuck_is_certified_exhaustion {X Y : Type}
    {S : Aleph.Capacity.Stage.{0, 0} X} {need : X → Y}
    {C : Aleph.Capacity.ExtensionClass X Y S need}
    (h : ∀ (S' : Aleph.Capacity.Stage.{0, 0} X)
      (lift : Aleph.Capacity.LawfulLift S S'),
      C.Admissible S' lift → ¬ Aleph.Capacity.Resolves need S') :
    Nonempty (Aleph.Capacity.EvolutionStep S need C) :=
  ⟨Aleph.Capacity.EvolutionStep.stuck h⟩

/-- And it is refuted by one resolving admissible lift, as
`RepairExhausted` is refuted by one repair witness: certified
exhaustion is a universal claim with existential refutation, in both
owners. -/
theorem resolving_lift_refutes_stuck {X Y : Type}
    {S : Aleph.Capacity.Stage.{0, 0} X} {need : X → Y}
    {C : Aleph.Capacity.ExtensionClass X Y S need}
    {S' : Aleph.Capacity.Stage.{0, 0} X}
    {lift : Aleph.Capacity.LawfulLift S S'}
    (hadm : C.Admissible S' lift)
    (hres : Aleph.Capacity.Resolves need S') :
    ¬ ∀ (S'' : Aleph.Capacity.Stage.{0, 0} X)
      (lift' : Aleph.Capacity.LawfulLift S S''),
      C.Admissible S'' lift' → ¬ Aleph.Capacity.Resolves need S'' :=
  fun h => h S' lift hadm hres

/-- A resolving stage has no kernel obstruction for its representation
against the need, by the owner's `no_O_iff_fiberConstant` through
`Resolves`: resolution is retention, not merely a successful search. -/
theorem resolves_no_obstruction {X Y : Type} {need : X → Y}
    {S' : Aleph.Capacity.Stage.{0, 0} X}
    (hres : Aleph.Capacity.Resolves need S') :
    ∀ a b, ¬ One.Kernel.O S'.rep need a b :=
  (One.Kernel.no_O_iff_fiberConstant S'.rep need).mpr hres

/-! ## G.3 Lawful lift + retraction; retraction ≠ commutation

The lift owner is `Aleph.Capacity.LawfulLift` (embed/retract/forget,
`retract_iff`, `forget_rep`, glyph count law). The staged parallel
`ContextExtension` (bare `u`/`r`/`retract` plus an unpriced
`added : List String`) is deleted: a context extension that is not a
`LawfulLift` has no glyph accounting, no `retract_iff` (retraction
exactly on the image), and no `forget_rep` tying forget to the stage
reports. fm/lean `Aleph.LiftSchedules.lawfulLift_sectionLaw` etc. are
the schedule-level consequences in that project; here the owner
structure itself is used. -/

/-- A repair lift: an owner `LawfulLift` of stages, a factored demand
on the lifted stage, round-trip of the original demand on embedded
reports, and certified exhaustion in the original algebra. The
exhaustion field is what makes this a lift rather than a repair. -/
structure LiftWitness {C R Q : Type} (R₂ : Type) (A : AdmittedAlgebra C R Q)
    (ν : C → Q) (S S' : Aleph.Capacity.Stage.{0, 0} C) where
  lift : Aleph.Capacity.LawfulLift S S'
  p₂ : S'.Expr → R₂
  ν₂ : S'.Expr → Q
  D₂ : (R₂ → Q) → Prop
  d₂ : R₂ → Q
  d₂OK : D₂ d₂
  factors₂ : ∀ e, ν₂ e = d₂ (p₂ e)
  need_roundtrip : ∀ x, ν₂ (lift.embed (S.rep x)) = ν x
  exhaustion : RepairExhausted A ν

/-- A lawful lift still needs its exhaustion term: a lift witness over
an algebra with a repair is impossible, however good the retraction. -/
theorem lift_requires_exhaustion {C R Q R₂ : Type}
    {A : AdmittedAlgebra C R Q} {ν : C → Q}
    {S S' : Aleph.Capacity.Stage.{0, 0} C}
    (w : LiftWitness R₂ A ν S S') (rep : RepairWitness A ν) : False :=
  repair_not_exhausted rep w.exhaustion

/-- The Bool context extension as an owner `LawfulLift`: one added
glyph, embed `b ↦ (b, false)`, retract exactly on the image,
forget = first projection. -/
def boolStage : Aleph.Capacity.Stage.{0, 0} Bool :=
  ⟨1, Bool, id⟩

def boolStage' : Aleph.Capacity.Stage.{0, 0} Bool :=
  ⟨2, Bool × Bool, fun b => (b, false)⟩

def boolLift : Aleph.Capacity.LawfulLift boolStage boolStage' where
  addedGlyphs := 1
  countLaw := rfl
  glyphEmbed := Fin.castSucc
  glyphEmbed_inj := fun a b _ => Fin.ext (by have ha : a.val < 1 := a.isLt; have hb : b.val < 1 := b.isLt; omega)
  embed := fun b => (b, false)
  retract := fun p => if p.2 = false then some p.1 else none
  retract_iff := by
    intro e' e
    obtain ⟨u, v⟩ := e'
    cases v with
    | false =>
        constructor
        · intro h
          injection h with h1
          exact Prod.ext h1.symm rfl
        · intro h
          have h1 : e = u := congrArg Prod.fst h
          simp [h1]
    | true =>
        constructor
        · intro h
          simp at h
        · intro h
          have h2 : (false : Bool) = true := congrArg Prod.snd h
          cases h2
  zeroCost_surj := fun h => absurd h (by decide)
  forget := Prod.fst
  forget_rep := fun _ => rfl

/-- Owner consequences, restated at the example: forget after embed is
identity on reports (`forget_rep` + rep), retract is `some` exactly on
the image (`retract_iff`), off-image retracts to `none`. -/
theorem boolLift_forget_embed (b : Bool) :
    boolLift.forget (boolLift.embed b) = b := rfl

theorem boolLift_retract_off_image :
    boolLift.retract (false, true) = none ∧
    boolLift.retract (true, false) = some true := ⟨rfl, rfl⟩

/-- Retraction ≠ dynamics commutation, and ≠ surjectivity: the round
trip is exact on the image, while both dynamics squares fail and the
off-image point `(false, true)` is never reached. Stated with the
owner's `embed`/`forget`, not a parallel `u`/`r`. -/
theorem retraction_not_commutation :
    (∀ b, boolLift.forget (boolLift.embed b) = b) ∧
    (∃ b, boolLift.forget ((fun _ : Bool × Bool => (false, false))
        (boolLift.embed b)) ≠ (fun b : Bool => !b) b) ∧
    (∃ b, boolLift.embed ((fun b : Bool => !b) b)
        ≠ (fun _ : Bool × Bool => (false, false)) (boolLift.embed b)) ∧
    (∀ b, boolLift.embed b ≠ (false, true)) := by
  refine ⟨fun _ => rfl, ⟨false, fun h => Bool.noConfusion h⟩,
    ⟨false, fun h => Bool.noConfusion (congrArg Prod.fst h)⟩, ?_⟩
  intro b h
  have := congrArg Prod.snd h
  cases this

/-- Off-image demand is free under round-trip alone: two demands agree
on the image, differ off it. A lift must price `ν₂` off-image
separately; retraction does not. -/
theorem lift_off_image_free :
    (∀ b, (fun p : Bool × Bool => p.1) (boolLift.embed b) = b) ∧
    (∀ b, (fun p : Bool × Bool => if p.2 then !p.1 else p.1)
        (boolLift.embed b) = b) ∧
    (fun p : Bool × Bool => p.1) (false, true) ≠
      (fun p : Bool × Bool => if p.2 then !p.1 else p.1) (false, true) :=
  ⟨fun _ => rfl, fun _ => rfl, by decide⟩

/-- The Bool lift at the owner, with its priced terms read off the
`LawfulLift` fields: one added glyph by `countLaw`, glyph embedding
injective, retraction exact on the image by `retract_iff`, forget
round-trips representations by `forget_rep`. The added glyph is why
`zeroCost_surj` does not apply and the embed is not surjective. -/
theorem boolLift_owner_terms :
    boolStage'.glyphCount = boolStage.glyphCount + boolLift.addedGlyphs ∧
    boolLift.addedGlyphs = 1 ∧
    Function.Injective boolLift.glyphEmbed ∧
    (∀ e' e, boolLift.retract e' = some e ↔ boolLift.embed e = e') ∧
    (∀ b, boolLift.forget (boolStage'.rep b) = boolStage.rep b) ∧
    ¬ Function.Surjective boolLift.embed :=
  ⟨boolLift.countLaw, rfl, boolLift.glyphEmbed_inj, boolLift.retract_iff,
   boolLift.forget_rep,
   fun hsurj => by
     obtain ⟨b, hb⟩ := hsurj (false, true)
     have := congrArg Prod.snd hb
     cases this⟩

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
    shape: `claimed = true` with `One.AuthorityEffect.none` is not a proof. -/
structure RawGate (Req Word : Type) where
  check : Req → Word → Bool

structure SelfReceipt where
  claimed : Bool
  effect : One.AuthorityEffect
  deriving DecidableEq, Repr

theorem receipt_never_authority :
    (∃ g : RawGate Unit Unit, g.check () () = true ∧ ¬ False) ∧
    (∃ r : SelfReceipt, r.claimed = true ∧ r.effect = .none ∧ ¬ False) ∧
    ¬ ∀ r : SelfReceipt, r.claimed = true → False := by
  refine ⟨⟨⟨fun _ _ => true⟩, rfl, fun h => h⟩,
    ⟨⟨true, .none⟩, rfl, rfl, fun h => h⟩, ?_⟩
  intro h
  exact h ⟨true, .none⟩ rfl

/-- Kernel retention, used at the owner rather than restated:
`One.Kernel.Retains`/`Refines` are abbrevs of `One.Kernel.FiberConstant`
in `One.Core` (agreement there is definitional and is not reproved
here as a wrapper). The content used is the owner's
`no_O_iff_fiberConstant`: a retaining report has no obstruction pair,
and conversely. This transfers nothing about labels, costs or refusal
(next theorem). -/
theorem kernel_retains_no_obstruction {X R Q : Type} (p : X → R)
    (q : X → Q) :
    One.Kernel.Retains p q ↔ ∀ a b, ¬ One.Kernel.O p q a b :=
  (One.Kernel.no_O_iff_fiberConstant p q).symm

/-- Same kernel, different label and different refusal behaviour:
    agreement of kernels does not identify the tables. -/
theorem kernel_agreement_loses_label_and_refusal :
    One.Kernel.Retains (fun _ : Bool => (0 : Nat)) (fun _ : Bool => (0 : Nat)) ∧
    (fun _ : Bool => (0 : Nat)) false ≠ (fun _ : Bool => (1 : Nat)) false ∧
    (fun _ : Bool => (none : Option Bool)) false ≠
      (fun b : Bool => some b) false := by
  refine ⟨fun _ _ _ => rfl, by decide, by decide⟩

/-- Partial-step future equivalence. Distinction from the owner
`Aleph.Dynamics.Future`: that is total-step (`X → A → X`) with no
refusal; this is partial-step (`X → A → Option X`), where refusal is
`none` and stays refused. Transport below: on total steps embedded as
`some ∘ step`, the two agree. -/
def PartialFuture {X A O : Type} (s : X → A → Option X) (q : X → O)
    (x y : Option X) : Prop :=
  ∀ w : List A, (w.foldl (fun st a => st.bind (fun z => s z a)) x).map q =
    (w.foldl (fun st a => st.bind (fun z => s z a)) y).map q

theorem partialFuture_run_some {X A O : Type} (step : X → A → X)
    (q : X → O) (x : X) (w : List A) :
    (w.foldl (fun st a => st.bind (fun z => some (step z a))) (some x)).map q =
      some (q (Aleph.Dynamics.run step x w)) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact ih (x := step x a)

theorem partialFuture_total_iff {X A O : Type} (step : X → A → X)
    (q : X → O) (x y : X) :
    PartialFuture (fun z a => some (step z a)) q (some x) (some y) ↔
      Aleph.Dynamics.Future step q x y := by
  constructor
  · intro h w
    have hw := h w
    rw [partialFuture_run_some, partialFuture_run_some] at hw
    exact Option.some.inj hw
  · intro h w
    rw [partialFuture_run_some, partialFuture_run_some, h w]

/-- Refusal is absorbing and observable: a refused start never agrees
with a live start whose report is present, at the empty word already. -/
theorem partialFuture_none_ne_some {X A O : Type} (s : X → A → Option X)
    (q : X → O) (x : X) : ¬ PartialFuture s q none (some x) := by
  intro h
  have h0 := h []
  simp at h0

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
#guard (boolLift.embed true).2 == false
#guard !(Prod.fst (false, false) == !false)
#guard !((boolLift.embed (!false)).1 == false)
-- Repair breaks step, concretely.
#guard viewNew 0 == viewNew 1
#guard !(viewNew (swap12 0) == viewNew (swap12 1))
#guard viewOld (swap12 0) == viewOld (swap12 1)
-- Receipt shape carries no authority.
#guard (⟨true, One.AuthorityEffect.none⟩ : SelfReceipt).effect ==
  One.AuthorityEffect.none

/-! ## Axiom audit -/

#print axioms step_wf
#print axioms reach_wf
#print axioms identify_spec
#print axioms identify_legal_iff
#print axioms refusedReach_legal_iff
#print axioms Carries.comp
#print axioms refusedReach_carries_apart
#print axioms carries_not_unique
#print axioms remove_destroys_atom
#print axioms weakest_restriction
#print axioms count_clause_necessary
#print axioms legal_clause_necessary
#print axioms atom_gives_witnessed
#print axioms witnessed_not_atom_survival
#print axioms no_universal_genesis
#print axioms genesis_owner_agreement
#print axioms lift_forget_roundtrip
#print axioms forget_lift_not_identity
#print axioms liftForget_word_sound
#print axioms refusedReach_rewriteReach
#print axioms rewriteReach_least
#print axioms unrestricted_reach_iff
#print axioms cycle2
#print axioms obstruction_persists_refused
#print axioms obstruction_images_apart_refused
#print axioms obstruction_lost_with_removal
#print axioms obstruction_never_cleared_refused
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
#print axioms kernel_retains_no_obstruction
#print axioms kernel_agreement_loses_label_and_refusal
#print axioms partialFuture_total_iff
#print axioms partialFuture_none_ne_some
#print axioms repair_breaks_step
#print axioms no_largest
#print axioms no_natural_representative
#print axioms unrestricted_reach_iff_target_wf
#print axioms target_wf_necessary
#print axioms rewrite_constructors_each_necessary
#print axioms collapse_not_one_refutation
#print axioms fence_refused_not_step_restriction
#print axioms refusedReach_protects
#print axioms rewriteReach_protects_no_atom
#print axioms refusal_blocks_removal_and_identification
#print axioms atom_witnessed_protected_separations
#print axioms failure_to_find_not_exhaustion
#print axioms stuck_is_certified_exhaustion
#print axioms resolving_lift_refutes_stuck
#print axioms resolves_no_obstruction
#print axioms boolLift_owner_terms


end One.DifferentialAudit
