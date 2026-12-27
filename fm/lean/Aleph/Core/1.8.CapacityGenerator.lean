import Init
import Aleph.Core.«1.0.Core»
import Aleph.Core.«1.1.Aleph»

set_option autoImplicit false

/-!
# Aleph.Capacity.Generator — Unified Certified Lift, Re-Lift Driver & `G(n)` / `S(n)` Accounting

Single-owner consolidation of `SnKernel` (§3–§7), `SnRenewal` (re-lift bridge),
and `SnArithmetic.SnTowerData` (additive tally & scoped subset schedule) directly
over `AlephCore.Kernel.O` and `Aleph.Capacity.{Stage, LawfulLift, Resolves, EvolutionStep}`.
-/

namespace Aleph.Capacity

open AlephCore.Kernel

/-! ## 1. Layer 1 — Certified Single-Step Transition over `LawfulLift` -/

/-- Any `LawfulLift` automatically preserves all prior report distinctions
    via `forget_rep` (eliminates `SnKernel.Preserves` as a separate obligation). -/
theorem lawfulLift_preserves {X : Type} {S S' : Stage.{0, 0} X}
    (l : LawfulLift S S') {a b : X} (h : S'.rep a = S'.rep b) :
    S.rep a = S.rep b := by
  rw [← l.forget_rep a, ← l.forget_rep b, h]

/-- Admissibility and Rule-I internal-resource policy on lifts out of `S`.
    Strictly refines `ExtensionClass` by separating already-admitted internal
    repairs from zero-fresh-glyph new operations (`same_repair_different_rule`). -/
structure Policy {X : Type} (S : Stage.{0, 0} X) : Type 1 where
  admissible          : (S' : Stage.{0, 0} X) → LawfulLift S S' → Prop
  internal            : (S' : Stage.{0, 0} X) → LawfulLift S S' → Prop
  internal_zero_fresh : ∀ (S' : Stage.{0, 0} X) (l : LawfulLift S S'),
    internal S' l → l.addedGlyphs = 0

/-- Forgetful projection into `Aleph.Capacity.ExtensionClass`. -/
def Policy.toExtensionClass {X Y : Type} {S : Stage.{0, 0} X}
    (need : X → Y) (Pol : Policy S) : ExtensionClass X Y S need where
  Admissible := Pol.admissible

/-- A `LawfulLift` is feasible when admissible under `Pol` and resolving `need`.
    Prior-distinction preservation is already guaranteed by `l.forget_rep`. -/
def Feasible {X Y : Type} {S : Stage.{0, 0} X}
    (need : X → Y) (Pol : Policy S)
    (S' : Stage.{0, 0} X) (l : LawfulLift S S') : Prop :=
  Pol.admissible S' l ∧ Resolves need S'

/-- Certified minimal-cost continuation step over `AlephCore.Kernel.O` and `LawfulLift`,
    enforcing Rule I before Rule II via `priority`. -/
structure CertifiedStep {X Y : Type} (S : Stage.{0, 0} X)
    (need : X → Y) (Pol : Policy S) : Type 1 where
  a           : X
  b           : X
  obstruction : AlephCore.Kernel.O S.rep need a b
  target      : Stage.{0, 0} X
  lift        : LawfulLift S target
  sufficient  : Feasible need Pol target lift
  necessary   : ∀ (S₀ : Stage.{0, 0} X) (l₀ : LawfulLift S S₀),
    Feasible need Pol S₀ l₀ → lift.addedGlyphs ≤ l₀.addedGlyphs
  priority    :
    (∃ (S₀ : Stage.{0, 0} X) (l₀ : LawfulLift S S₀),
      Feasible need Pol S₀ l₀ ∧ Pol.internal S₀ l₀) →
    Pol.internal target lift

namespace CertifiedStep

theorem preserves {X Y : Type} {S : Stage.{0, 0} X}
    {need : X → Y} {Pol : Policy S} (s : CertifiedStep S need Pol)
    {x y : X} (h : s.target.rep x = s.target.rep y) :
    S.rep x = S.rep y :=
  lawfulLift_preserves s.lift h

theorem no_merge {X Y : Type} {S : Stage.{0, 0} X}
    {need : X → Y} {Pol : Policy S} (s : CertifiedStep S need Pol)
    {x y : X} (hne : S.rep x ≠ S.rep y) :
    s.target.rep x ≠ s.target.rep y :=
  fun h => hne (s.preserves h)

theorem splits_witness {X Y : Type} {S : Stage.{0, 0} X}
    {need : X → Y} {Pol : Policy S} (s : CertifiedStep S need Pol) :
    s.target.rep s.a ≠ s.target.rep s.b :=
  fun h => s.obstruction.2 (s.sufficient.2 s.a s.b h)

theorem rule_one_zero_fresh {X Y : Type} {S : Stage.{0, 0} X}
    {need : X → Y} {Pol : Policy S} (s : CertifiedStep S need Pol)
    (hInt : ∃ (S₀ : Stage.{0, 0} X) (l₀ : LawfulLift S S₀),
      Feasible need Pol S₀ l₀ ∧ Pol.internal S₀ l₀) :
    s.lift.addedGlyphs = 0 :=
  Pol.internal_zero_fresh s.target s.lift (s.priority hInt)

theorem cost_unique {X Y : Type} {S : Stage.{0, 0} X}
    {need : X → Y} {Pol : Policy S}
    (s₁ s₂ : CertifiedStep S need Pol) :
    s₁.lift.addedGlyphs = s₂.lift.addedGlyphs :=
  Nat.le_antisymm
    (s₁.necessary s₂.target s₂.lift s₂.sufficient)
    (s₂.necessary s₁.target s₁.lift s₁.sufficient)

theorem rules_out_zero_cost {X Y : Type} {S : Stage.{0, 0} X}
    {need : X → Y} {Pol : Policy S} (s : CertifiedStep S need Pol)
    (hPos : 0 < s.lift.addedGlyphs)
    (S₀ : Stage.{0, 0} X) (l₀ : LawfulLift S S₀)
    (hFeas : Feasible need Pol S₀ l₀) :
    l₀.addedGlyphs ≠ 0 := by
  intro hZero
  have hLe : s.lift.addedGlyphs ≤ l₀.addedGlyphs := s.necessary S₀ l₀ hFeas
  rw [hZero] at hLe
  exact absurd (Nat.lt_of_lt_of_le hPos hLe) (Nat.lt_irrefl 0)

/-- Bridge into `Aleph.Capacity.EvolutionStep` (forgets `Policy.internal`,
    collapsing internal repairs and zero-cost new operations into `.eliminate`). -/
def toEvolutionStep {X Y : Type} {S : Stage.{0, 0} X}
    {need : X → Y} {Pol : Policy S} (s : CertifiedStep S need Pol) :
    EvolutionStep S need (Pol.toExtensionClass need) :=
  match hk : s.lift.addedGlyphs with
  | 0 =>
      EvolutionStep.eliminate s.target s.lift hk s.sufficient.1 s.sufficient.2
  | k + 1 =>
      EvolutionStep.minimalLift (k + 1) (Nat.zero_lt_succ k) s.target s.lift hk
        s.sufficient.1 s.sufficient.2
        (fun S₀ l₀ hAdm hRes => by
          have h := s.necessary S₀ l₀ ⟨hAdm, hRes⟩
          rw [hk] at h
          exact h)

end CertifiedStep

/-! ## 2. Layer 2 — Certified Generator History (`G(n)` Monotonic Stock) -/

/-- Finite witnessed history of certified lifts from a starting stage satisfying `First`. -/
inductive CertifiedHistory (First : Prop) {X : Type} : Stage.{0, 0} X → Type 1 where
  | start (S : Stage.{0, 0} X) (hFirst : First) :
      CertifiedHistory First S
  | advance {S : Stage.{0, 0} X} (h : CertifiedHistory First S)
      {Y : Type} (need : X → Y) (Pol : Policy S) (s : CertifiedStep S need Pol) :
      CertifiedHistory First s.target

namespace CertifiedHistory

/-- Cumulative glyph stock `G(n)` at the end of a retention-only history. -/
def glyphStock {First : Prop} {X : Type}
    {S : Stage.{0, 0} X} (_ : CertifiedHistory First S) : Nat :=
  S.glyphCount

def initialGlyphs {First : Prop} {X : Type} :
    {S : Stage.{0, 0} X} → CertifiedHistory First S → Nat
  | S, .start _ _ => S.glyphCount
  | _, .advance h _ _ _ => h.initialGlyphs

def sumAdded {First : Prop} {X : Type} :
    {S : Stage.{0, 0} X} → CertifiedHistory First S → Nat
  | _, .start _ _ => 0
  | _, .advance h _ _ s => h.sumAdded + s.lift.addedGlyphs

/-- Count of certified advances (zero-fresh structural steps count). -/
def advances {First : Prop} {X : Type} :
    {S : Stage.{0, 0} X} → CertifiedHistory First S → Nat
  | _, .start _ _ => 0
  | _, .advance h _ _ _ => h.advances + 1

/-- Additive law for `G(n)` across a single certified step. -/
theorem G_additive {First : Prop} {X : Type}
    {S : Stage.{0, 0} X} (h : CertifiedHistory First S)
    {Y : Type} (need : X → Y) (Pol : Policy S) (s : CertifiedStep S need Pol) :
    (CertifiedHistory.advance h need Pol s).glyphStock =
      h.glyphStock + s.lift.addedGlyphs :=
  s.lift.countLaw

/-- Exact cumulative tally: `G(n) = G(0) + ∑ addedGlyphs`. -/
theorem glyphStock_eq_init_plus_sum {First : Prop} {X : Type} :
    ∀ {S : Stage.{0, 0} X} (h : CertifiedHistory First S),
      h.glyphStock = h.initialGlyphs + h.sumAdded
  | _, .start _ _ => rfl
  | _, .advance h _ _ s => by
      have ih := h.glyphStock_eq_init_plus_sum
      unfold glyphStock at ih
      show s.target.glyphCount = h.initialGlyphs + (h.sumAdded + s.lift.addedGlyphs)
      rw [s.lift.countLaw, ih, Nat.add_assoc]

/-- `reps` is pairwise separated by the starting report of `h`.
    Reuses `SnKernel`'s `history_advances_le_image_gap` / `image_full_blocks_advance`
    unchanged by substituting `s.preserves` and `s.splits_witness`. -/
def initialSeparated {First : Prop} {X : Type} :
    {S : Stage.{0, 0} X} → CertifiedHistory First S → List X → Prop
  | S, .start _ _, reps => List.Pairwise (fun a b => S.rep a ≠ S.rep b) reps
  | _, .advance h _ _ _, reps => h.initialSeparated reps

/-- Scoped subset-naming schedule predicate (`S(n)+1 ≤ S(n+1) ≤ 2^S(n)`).
    Attached strictly as an external policy predicate, never a law of `CertifiedHistory`. -/
def SatisfiesSubsetCap {First : Prop} {X : Type} :
    {S : Stage.{0, 0} X} → CertifiedHistory First S → Prop
  | S, .start _ _ => S.glyphCount = 0
  | _, .advance h _ _ s =>
      h.SatisfiesSubsetCap ∧
      1 ≤ s.lift.addedGlyphs ∧
      s.target.glyphCount ≤ 2 ^ h.glyphStock

/-! ### 2.1 Halting Bounds (Ported from `SnKernel` §5 over `CertifiedStep`/`CertifiedHistory`) -/

private theorem preserves_separated
    {X : Type} {S S' : Stage.{0, 0} X} (l : LawfulLift S S') {xs : List X}
    (h : List.Pairwise (fun a b => S.rep a ≠ S.rep b) xs) :
    List.Pairwise (fun a b => S'.rep a ≠ S'.rep b) xs := by
  induction h with
  | nil => exact List.Pairwise.nil
  | cons hnot _ ih =>
    exact List.Pairwise.cons (fun y hy heq => hnot y hy (lawfulLift_preserves l heq)) ih

private theorem reportSeparated_nodup
    {X R : Type} {report : X → R} {xs : List X}
    (h : List.Pairwise (fun a b => report a ≠ report b) xs) : List.Nodup xs := by
  induction h with
  | nil => exact List.Pairwise.nil
  | cons hnot _ ih =>
    exact List.Pairwise.cons (fun y hy heq => hnot y hy (congrArg report heq)) ih

private theorem separated_unique
    {X R : Type} {report : X → R} {xs : List X}
    (h : List.Pairwise (fun a b => report a ≠ report b) xs)
    {y z : X} (hy : y ∈ xs) (hz : z ∈ xs) (heq : report y = report z) : y = z := by
  induction xs generalizing y z with
  | nil => cases hy
  | cons _ _ ih =>
    rw [List.pairwise_cons] at h
    cases hy with
    | head =>
      cases hz with
      | head => rfl
      | tail _ hz => exact absurd heq (h.1 z hz)
    | tail _ hy =>
      cases hz with
      | head => exact absurd heq.symm (h.1 y hy)
      | tail _ hz => exact ih h.2 hy hz heq

private def firstSame {X R : Type} [DecidableEq R] (report : X → R) (a : X) :
    List X → Option X
  | [] => none
  | y :: ys => if report y = report a then some y else firstSame report a ys

private theorem firstSame_none
    {X R : Type} [DecidableEq R] (report : X → R) (a : X) :
    ∀ {ys : List X}, firstSame report a ys = none → ∀ y ∈ ys, report y ≠ report a
  | [], _, _, hy => nomatch hy
  | z :: ys, h, y, hy => by
    unfold firstSame at h
    cases hz : decide (report z = report a) with
    | true =>
      rw [decide_eq_true_eq] at hz
      simp [hz] at h
    | false =>
      rw [decide_eq_false_iff_not] at hz
      simp [hz] at h
      cases List.mem_cons.mp hy with
      | inl hy =>
        subst hy
        exact hz
      | inr hy =>
        exact firstSame_none report a h y hy

private theorem firstSame_some
    {X R : Type} [DecidableEq R] (report : X → R) (a : X) :
    ∀ {ys : List X} {y : X}, firstSame report a ys = some y → y ∈ ys ∧ report y = report a
  | [], _, h => nomatch h
  | z :: ys, y, h => by
    unfold firstSame at h
    cases hz : decide (report z = report a) with
    | true =>
      rw [decide_eq_true_eq] at hz
      simp [hz] at h
      cases h
      exact ⟨List.Mem.head _, hz⟩
    | false =>
      rw [decide_eq_false_iff_not] at hz
      simp [hz] at h
      have ⟨hm, hr⟩ := firstSame_some report a h
      exact ⟨List.Mem.tail _ hm, hr⟩

/-- One certified step strictly lengthens any old-report-separated list.
Report equality is searched, so both report carriers need `DecidableEq`. -/
theorem step_extends_separated
    {X Y : Type} {S : Stage.{0, 0} X} {need : X → Y} {Pol : Policy S}
    (s : CertifiedStep S need Pol) [DecidableEq S.Expr] [DecidableEq s.target.Expr]
    (reps : List X)
    (hsep : List.Pairwise (fun a b => S.rep a ≠ S.rep b) reps) :
    ∃ x : X, x ∉ reps ∧
      List.Pairwise (fun a b => s.target.rep a ≠ s.target.rep b) (x :: reps) := by
  have hSplit := s.splits_witness
  have hSame := s.obstruction.1
  have hOld : List.Pairwise (fun a b => s.target.rep a ≠ s.target.rep b) reps :=
    preserves_separated s.lift hsep
  cases hfind : firstSame S.rep s.a reps with
  | none =>
    refine ⟨s.a, ?_, List.Pairwise.cons ?_ hOld⟩
    · intro ha
      exact firstSame_none S.rep s.a hfind s.a ha rfl
    · intro y hy heq
      exact firstSame_none S.rep s.a hfind y hy (s.preserves heq).symm
  | some y =>
    have ⟨hy, hry⟩ := firstSame_some S.rep s.a hfind
    cases decEq (s.target.rep y) (s.target.rep s.a) with
    | isTrue hya =>
      refine ⟨s.b, ?_, List.Pairwise.cons ?_ hOld⟩
      · intro hb
        have hby : s.b = y :=
          separated_unique hsep hb hy (hSame.symm.trans hry.symm)
        exact hSplit (hya.symm.trans (congrArg s.target.rep hby.symm))
      · intro z hz heq
        have hrz : S.rep s.b = S.rep z := s.preserves heq
        have hzy : z = y :=
          separated_unique hsep hz hy ((hrz.symm.trans hSame.symm).trans hry.symm)
        exact hSplit (hya.symm.trans (hzy ▸ heq).symm)
    | isFalse hya =>
      refine ⟨s.a, ?_, List.Pairwise.cons ?_ hOld⟩
      · intro ha
        have hay : s.a = y := separated_unique hsep ha hy hry.symm
        exact hya (congrArg s.target.rep hay.symm)
      · intro z hz heq
        have hrz : S.rep s.a = S.rep z := s.preserves heq
        have hzy : z = y :=
          separated_unique hsep hz hy (hrz.symm.trans hry.symm)
        exact hya (hzy ▸ heq).symm

private theorem nodup_getElem_inj {α : Type} :
    ∀ {xs : List α}, List.Nodup xs →
      ∀ {i j : Nat} (hi : i < xs.length) (hj : j < xs.length),
        xs[i]'hi = xs[j]'hj → i = j
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | _ :: xs, .cons hnot _, 0, j + 1, _, hj, heq =>
    absurd heq (hnot (xs[j]'(Nat.lt_of_succ_lt_succ hj)) (List.getElem_mem (Nat.lt_of_succ_lt_succ hj)))
  | _ :: xs, .cons hnot _, i + 1, 0, hi, _, heq =>
    absurd heq.symm (hnot (xs[i]'(Nat.lt_of_succ_lt_succ hi)) (List.getElem_mem (Nat.lt_of_succ_lt_succ hi)))
  | _ :: _, .cons _ htail, _ + 1, _ + 1, hi, hj, heq =>
    congrArg Nat.succ (nodup_getElem_inj htail
      (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

/-- A duplicate-free list of `Fin n` has length at most `n` (via `Aleph.Capacity.fin_pigeonhole`). -/
theorem nodup_fin_length_le {n : Nat} (xs : List (Fin n)) (h : List.Nodup xs) :
    xs.length ≤ n := by
  apply Nat.not_lt.mp
  intro hlt
  have hsucc : n + 1 ≤ xs.length := Nat.succ_le_of_lt hlt
  let f : Fin (n + 1) → Fin n := fun i => xs[i.val]'(Nat.lt_of_lt_of_le i.isLt hsucc)
  obtain ⟨a, b, hne, heq⟩ := Aleph.Capacity.fin_pigeonhole f
  have hi : a.val < xs.length := Nat.lt_of_lt_of_le a.isLt hsucc
  have hj : b.val < xs.length := Nat.lt_of_lt_of_le b.isLt hsucc
  exact hne (Fin.ext (nodup_getElem_inj h hi hj heq))

/-- Decidable equality for each report carrier along a `CertifiedHistory`. -/
inductive ReportDec {First : Prop} {X : Type} :
    {S : Stage.{0, 0} X} → CertifiedHistory First S → Type 1 where
  | start {S : Stage.{0, 0} X} {hFirst : First} (_ : DecidableEq S.Expr) :
      ReportDec (CertifiedHistory.start S hFirst)
  | advance {S : Stage.{0, 0} X} {h : CertifiedHistory First S}
      {Y : Type} {need : X → Y} {Pol : Policy S} {s : CertifiedStep S need Pol}
      (prev : ReportDec h) (_ : DecidableEq S.Expr) (_ : DecidableEq s.target.Expr) :
      ReportDec (CertifiedHistory.advance h need Pol s)

/-- Each advance adds one case to a list separated by the starting report. -/
theorem history_separated_growth
    {First : Prop} {X : Type} {S : Stage.{0, 0} X} {h : CertifiedHistory First S}
    (dec : ReportDec h) :
    ∀ reps : List X, h.initialSeparated reps →
      ∃ ext : List X,
        List.Pairwise (fun a b => S.rep a ≠ S.rep b) ext ∧
        ext.length = reps.length + h.advances := by
  induction dec with
  | start _ =>
    intro reps hsep
    exact ⟨reps, hsep, by simp [advances]⟩
  | @advance S hPrev _ _ _ s _ dOld dNew ih =>
    intro reps hsep
    obtain ⟨ext, hext, hlen⟩ := ih reps hsep
    have hgrow := @step_extends_separated X _ S _ _ s dOld dNew ext hext
    obtain ⟨x, _, hx⟩ := hgrow
    refine ⟨x :: ext, hx, ?_⟩
    show ext.length + 1 = reps.length + (hPrev.advances + 1)
    rw [hlen]
    exact Nat.add_assoc reps.length hPrev.advances 1

/-- `h.advances + reps.length ≤ card` when `reps` is separated by the starting report
and every duplicate-free list of cases has length at most `card`. -/
theorem history_advances_le_image_gap
    {First : Prop} {X : Type} {S : Stage.{0, 0} X} {h : CertifiedHistory First S}
    (dec : ReportDec h)
    (reps : List X) (hsep : h.initialSeparated reps) (card : Nat)
    (hcard : ∀ xs : List X, List.Nodup xs → xs.length ≤ card) :
    h.advances + reps.length ≤ card := by
  obtain ⟨ext, hext, hlen⟩ := history_separated_growth dec reps hsep
  have hle : ext.length ≤ card := hcard ext (reportSeparated_nodup hext)
  have : reps.length + h.advances ≤ card := by
    rw [← hlen]
    exact hle
  simpa [Nat.add_comm] using this

/-- A starting separated list as long as every duplicate-free case list blocks every advance. -/
theorem image_full_blocks_advance
    {First : Prop} {X : Type} {S : Stage.{0, 0} X} {h : CertifiedHistory First S}
    (dec : ReportDec h)
    (reps : List X) (hsep : h.initialSeparated reps)
    (hcard : ∀ xs : List X, List.Nodup xs → xs.length ≤ reps.length) :
    h.advances = 0 := by
  have hle := history_advances_le_image_gap dec reps hsep reps.length hcard
  have : h.advances + reps.length ≤ 0 + reps.length := by
    simpa using hle
  exact Nat.le_zero.mp ((Nat.add_le_add_iff_right).mp this)

/-- One step is impossible once a separated list is already as long as every duplicate-free list. -/
theorem no_step_of_full_separation
    {X Y : Type} {S : Stage.{0, 0} X} {need : X → Y} {Pol : Policy S}
    (s : CertifiedStep S need Pol) [DecidableEq S.Expr] [DecidableEq s.target.Expr]
    (reps : List X)
    (hsep : List.Pairwise (fun a b => S.rep a ≠ S.rep b) reps)
    (hcard : ∀ xs : List X, List.Nodup xs → xs.length ≤ reps.length) :
    False := by
  obtain ⟨x, _, hx⟩ := step_extends_separated s reps hsep
  have hle := hcard (x :: reps) (reportSeparated_nodup hx)
  have : reps.length + 1 ≤ reps.length := by
    simpa [List.length_cons] using hle
  exact Nat.not_succ_le_self _ this

/-- Boundary witness against unrestricted self-counting growth: `{0, 1, 3}` already contains its length `3`. -/
theorem self_containing_repertoire_halts :
    ([0, 1, 3] : List Nat).length ∈ ([0, 1, 3] : List Nat) :=
  List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))

end CertifiedHistory

/-! ## 3. Layer 3 — Re-Lift Driver (`Renewal`) & `S(n)` vs. `G(n)` Erasure Split -/

namespace Renewal

structure EndogenousRegime where
  R       : Type
  M       : Type
  val     : R → M
  summary : List R → M

def NovelSummary (E : EndogenousRegime) (L : List E.R) : Prop :=
  ∀ r ∈ L, E.val r ≠ E.summary L

def RenewAt (E : EndogenousRegime) (L : List E.R) : Prop :=
  ∃ r_new : E.R, E.val r_new = E.summary L

inductive Tower (E : EndogenousRegime) : List E.R → Prop where
  | nil : Tower E []
  | snoc {L : List E.R} {r : E.R} :
      Tower E L → E.val r = E.summary L → Tower E (L ++ [r])

def LengthSeparating (E : EndogenousRegime) : Prop :=
  ∀ L₁ L₂ : List E.R, E.summary L₁ = E.summary L₂ → L₁.length = L₂.length

def TowerExpressible (E : EndogenousRegime) : Prop :=
  ∀ L : List E.R, Tower E L → RenewAt E L

/-- Re-lift bridge: any report collision between a retained entry `r ∈ L`
    and a renewing report `r_new` yields a `AlephCore.Kernel.O` witness ready to
    populate `CertifiedStep.obstruction`. -/
theorem renewal_collision_gives_kernelO
    (E : EndogenousRegime) (S : Stage.{0, 0} E.R) (L : List E.R)
    (hNov : NovelSummary E L)
    (r_new : E.R) (hVal : E.val r_new = E.summary L)
    (r : E.R) (hr : r ∈ L) (hCol : S.rep r = S.rep r_new) :
    AlephCore.Kernel.O S.rep E.val r r_new :=
  ⟨hCol, fun hEq => hNov r hr (hEq.trans hVal)⟩

/-! ### 3.1 Pre-Grammar First Admission (Ported from `Anomalon.ANA001.FirstReports`) -/

/-- Pre-grammar transition record before `Tally := empty | extend` is accepted. -/
structure FirstAdmissionSystem where
  R        : Type
  M        : Type
  cZero    : M
  cOne     : M
  lblNe    : cZero ≠ cOne
  val0     : R → M
  val1     : R → M
  count    : List R → M
  countNil : count [] = cZero
  initRep  : Option R
  rep1     : List R

/-- Term 1 (`T_report`): the initial empty-repertoire demand emits a report `r0` denoting `cZero`. -/
def T_report (S : FirstAdmissionSystem) : Prop :=
  ∃ r0 : S.R, S.initRep = some r0 ∧ S.val0 r0 = S.cZero

/-- Term 2 (`T_retain`): the emitted absence-report `r0` is retained inside the counted repertoire `rep1`. -/
def T_retain (S : FirstAdmissionSystem) : Prop :=
  ∀ r0 : S.R, S.initRep = some r0 → r0 ∈ S.rep1

/-- Term 3 (`T_distinct`): retaining `r0` inside `rep1` preserves `r0`'s prior meaning (`val1 r0 = val0 r0`)
and yields a repertoire whose count is `cOne` (distinct from `cZero`). -/
def T_distinct (S : FirstAdmissionSystem) : Prop :=
  (∀ r0 : S.R, S.initRep = some r0 → S.val1 r0 = S.val0 r0) ∧
  (∀ r0 : S.R, r0 ∈ S.rep1 → S.count S.rep1 = S.cOne)

/-- Term 4 (`T_renew`): the counting demand is renewed on `rep1` (there exists a report `r1` denoting `count rep1`). -/
def T_renew (S : FirstAdmissionSystem) : Prop :=
  ∃ r1 : S.R, S.val1 r1 = S.count S.rep1

/-- Main First-Admission Theorem (pre-grammar, zero `Tally`, zero `Nat`):
under all four declared terms `T_report ∧ T_retain ∧ T_distinct ∧ T_renew`,
the supplied report carrier must contain at least two distinct reports (`r1 ≠ r0`),
with `val1 r0 = cZero` and `val1 r1 = cOne`. -/
theorem first_four_terms_force_second_distinct_report (S : FirstAdmissionSystem)
    (hRep : T_report S) (hRet : T_retain S) (hDist : T_distinct S) (hRen : T_renew S) :
    ∃ r0 r1 : S.R, r1 ≠ r0 ∧ S.val1 r0 = S.cZero ∧ S.val1 r1 = S.cOne := by
  rcases hRep with ⟨r0, hInit, hVal0⟩
  have hr0Mem : r0 ∈ S.rep1 := hRet r0 hInit
  have hVal1_r0 : S.val1 r0 = S.cZero := (hDist.1 r0 hInit).trans hVal0
  have hCnt1 : S.count S.rep1 = S.cOne := hDist.2 r0 hr0Mem
  rcases hRen with ⟨r1, hVal1_r1⟩
  rw [hCnt1] at hVal1_r1
  have hNe : r1 ≠ r0 := by
    intro hEq
    subst hEq
    exact S.lblNe (hVal1_r0.symm.trans hVal1_r1)
  exact ⟨r0, r1, hNe, hVal1_r0, hVal1_r1⟩

/-- Helper predicate: growth halts at ≤ 1 distinct report (`R` is a subsingleton). -/
def HaltsAtMostOne (R : Type) : Prop := ∀ x y : R, x = y

/-- Empty-carrier boundary: both `T_report` and `T_renew` fail.
This is not a single-term independence witness. -/
def cmDropReportEmpty : FirstAdmissionSystem where
  R        := Empty
  M        := Bool
  cZero    := false
  cOne     := true
  lblNe    := Bool.noConfusion
  val0     := Empty.elim
  val1     := Empty.elim
  count    := fun _ => false
  countNil := rfl
  initRep  := none
  rep1     := []

theorem cm_fa_drop_report_empty :
    ¬ T_report cmDropReportEmpty ∧
    T_retain cmDropReportEmpty ∧
    T_distinct cmDropReportEmpty ∧
    ¬ T_renew cmDropReportEmpty ∧
    HaltsAtMostOne cmDropReportEmpty.R := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨r0, _⟩; exact nomatch r0
  · intro r0; exact nomatch r0
  · intro r0; exact nomatch r0
  · intro r0; exact nomatch r0
  · rintro ⟨r1, _⟩; exact nomatch r1
  · intro x; exact nomatch x

/-- Countermodel FA-2 (drop `T_retain`). -/
def cmDropRetainExternal : FirstAdmissionSystem where
  R        := Unit
  M        := Bool
  cZero    := false
  cOne     := true
  lblNe    := Bool.noConfusion
  val0     := fun _ => false
  val1     := fun _ => false
  count    := fun xs => match xs with | [] => false | _ :: _ => true
  countNil := rfl
  initRep  := some ()
  rep1     := []

theorem cm_fa_drop_retain_external :
    T_report cmDropRetainExternal ∧
    ¬ T_retain cmDropRetainExternal ∧
    T_distinct cmDropRetainExternal ∧
    T_renew cmDropRetainExternal ∧
    HaltsAtMostOne cmDropRetainExternal.R := by
  refine ⟨⟨(), rfl, rfl⟩, ?_, ⟨fun _ _ => rfl, ?_⟩, ⟨(), rfl⟩, fun () () => rfl⟩
  · intro hRet
    exact nomatch (hRet () rfl)
  · intro _ hMem
    exact nomatch hMem

/-- Countermodel FA-3 (drop `T_distinct`). -/
def cmDropDistinctRebind : FirstAdmissionSystem where
  R        := Unit
  M        := Bool
  cZero    := false
  cOne     := true
  lblNe    := Bool.noConfusion
  val0     := fun _ => false
  val1     := fun _ => true
  count    := fun xs => match xs with | [] => false | _ :: _ => true
  countNil := rfl
  initRep  := some ()
  rep1     := [()]

theorem cm_fa_drop_distinct_rebind :
    T_report cmDropDistinctRebind ∧
    T_retain cmDropDistinctRebind ∧
    ¬ T_distinct cmDropDistinctRebind ∧
    T_renew cmDropDistinctRebind ∧
    HaltsAtMostOne cmDropDistinctRebind.R := by
  refine ⟨⟨(), rfl, rfl⟩, fun () _ => List.Mem.head _, ?_, ⟨(), rfl⟩, fun () () => rfl⟩
  intro ⟨hPres, _⟩
  exact Bool.noConfusion (hPres () rfl)

/-- Countermodel FA-4 (drop `T_renew`). -/
def cmDropRenewOneShot : FirstAdmissionSystem where
  R        := Unit
  M        := Bool
  cZero    := false
  cOne     := true
  lblNe    := Bool.noConfusion
  val0     := fun _ => false
  val1     := fun _ => false
  count    := fun xs => match xs with | [] => false | _ :: _ => true
  countNil := rfl
  initRep  := some ()
  rep1     := [()]

theorem cm_fa_drop_renew_one_shot :
    T_report cmDropRenewOneShot ∧
    T_retain cmDropRenewOneShot ∧
    T_distinct cmDropRenewOneShot ∧
    ¬ T_renew cmDropRenewOneShot ∧
    HaltsAtMostOne cmDropRenewOneShot.R := by
  refine ⟨⟨(), rfl, rfl⟩, fun () _ => List.Mem.head _, ⟨fun _ _ => rfl, ?_⟩, ?_, fun () () => rfl⟩
  · intro _ hMem
    cases hMem with
    | head => rfl
    | tail _ h => exact nomatch h
  · rintro ⟨_, hEq⟩
    exact Bool.noConfusion hEq

/-- One-term independence repair: only the initial successful-report term fails. -/
def cmDropReportOnlySingleton : FirstAdmissionSystem where
  R        := Unit
  M        := Bool
  cZero    := false
  cOne     := true
  lblNe    := Bool.noConfusion
  val0     := fun _ => false
  val1     := fun _ => false
  count    := fun _ => false
  countNil := rfl
  initRep  := none
  rep1     := []

theorem cm_fa_drop_report_only_singleton :
    ¬ T_report cmDropReportOnlySingleton ∧
    T_retain cmDropReportOnlySingleton ∧
    T_distinct cmDropReportOnlySingleton ∧
    T_renew cmDropReportOnlySingleton ∧
    HaltsAtMostOne cmDropReportOnlySingleton.R := by
  refine ⟨?_, ?_, ⟨fun _ _ => rfl, ?_⟩, ⟨(), rfl⟩, fun () () => rfl⟩
  · rintro ⟨r0, hInit, _⟩
    cases hInit
  · intro r0 hInit
    cases hInit
  · intro r0 hMem
    exact nomatch hMem

/-! ### 3.2 `SnKernel` §6 Endogenous Renewal Bridges -/

/-- Any `FirstAdmissionSystem` satisfying all four first-admission terms exhibits a concrete
`AlephCore.Kernel.O` witness against any 1-slot constant report, blocking a 1-slot decoder. -/
theorem first_admission_forces_kernelO_on_constant_report
    (F : FirstAdmissionSystem)
    (hRep : T_report F) (hRet : T_retain F) (hDist : T_distinct F) (hRen : T_renew F) :
    ∃ r0 r1 : F.R, r1 ≠ r0 ∧
      AlephCore.Kernel.O (fun _ : F.R => ()) F.val1 r0 r1 ∧
      ¬ AlephCore.Kernel.Factors (fun _ : F.R => ()) F.val1 := by
  rcases first_four_terms_force_second_distinct_report F hRep hRet hDist hRen with
    ⟨r0, r1, hNe, hVal0, hVal1⟩
  have hDiffVal : F.val1 r0 ≠ F.val1 r1 := by
    rw [hVal0, hVal1]
    exact F.lblNe
  have hObs : AlephCore.Kernel.O (fun _ : F.R => ()) F.val1 r0 r1 := ⟨rfl, hDiffVal⟩
  exact ⟨r0, r1, hNe, hObs, AlephCore.Kernel.O_blocks_factors hObs⟩

/-- Under `NovelSummary E L` and `RenewAt E L`, the renewing report `r_new` cannot belong to `L`. -/
theorem minimal_renewal_forces_fresh_report
    (E : EndogenousRegime) (L : List E.R)
    (hNov : NovelSummary E L) (hRen : RenewAt E L) :
    ∃ r_new : E.R, r_new ∉ L ∧ E.val r_new = E.summary L := by
  rcases hRen with ⟨r_new, hVal⟩
  exact ⟨r_new, fun hMem => hNov r_new hMem hVal, hVal⟩

/-- Countermodel dropping `NovelSummary`: `[0, 1, 3]` satisfies `RenewAt` with `3 ∈ [0, 1, 3]`. -/
abbrev selfContainingRegime : EndogenousRegime where
  R       := Nat
  M       := Nat
  val     := id
  summary := List.length

theorem cm_drop_novel_summary_self_containing :
    ¬ NovelSummary selfContainingRegime [0, 1, 3] ∧
      RenewAt selfContainingRegime [0, 1, 3] ∧
      (3 : Nat) ∈ ([0, 1, 3] : List Nat) ∧
      selfContainingRegime.val 3 = selfContainingRegime.summary [0, 1, 3] := by
  refine ⟨?_, ⟨3, rfl⟩, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), rfl⟩
  intro hNov
  exact hNov 3 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) rfl

/-- Bundle of the four single-term omission countermodels for `FirstAdmissionSystem`. -/
theorem first_admission_four_term_independence_bundle :
    ¬ T_report cmDropReportOnlySingleton ∧
    ¬ T_retain cmDropRetainExternal ∧
    ¬ T_distinct cmDropDistinctRebind ∧
    ¬ T_renew cmDropRenewOneShot :=
  ⟨cm_fa_drop_report_only_singleton.1,
   cm_fa_drop_retain_external.2.1,
   cm_fa_drop_distinct_rebind.2.2.1,
   cm_fa_drop_renew_one_shot.2.2.2.1⟩

/-! ### 3.3 `SnRenewal` — Three-Term Renewal Package & Countermodels (`Q-08`) -/

/-- Pairwise distinct list built by appending elements not already present. -/
inductive FreshChain {α : Type} : List α → Prop where
  | nil : FreshChain []
  | snoc {L : List α} {a : α} : FreshChain L → a ∉ L → FreshChain (L ++ [a])

/-- Every member of a tower denotes the summary of a strictly shorter prefix. -/
theorem tower_mem_prefix {E : EndogenousRegime} {L : List E.R} (hT : Tower E L) :
    ∀ r ∈ L, ∃ L' : List E.R, L'.length < L.length ∧ E.val r = E.summary L' := by
  induction hT with
  | nil => intro _ hr; exact nomatch hr
  | @snoc L r0 _ hv ih =>
    intro r hr
    rcases List.mem_append.mp hr with hL | hR
    · obtain ⟨L', hlt, hval⟩ := ih r hL
      refine ⟨L', ?_, hval⟩
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · have hr0 : r = r0 := List.mem_singleton.mp hR
      subst hr0
      refine ⟨L, ?_, hv⟩
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

/-- Terms 1 and 2 force `NovelSummary`. -/
theorem tower_novel {E : EndogenousRegime} {L : List E.R}
    (hsep : LengthSeparating E) (hT : Tower E L) : NovelSummary E L := by
  intro r hr heq
  obtain ⟨L', hlt, hval⟩ := tower_mem_prefix hT r hr
  have hlen := hsep L' L (hval.symm.trans heq)
  omega

/-- Terms 1 and 2 make every tower pairwise distinct. -/
theorem tower_fresh {E : EndogenousRegime} {L : List E.R}
    (hsep : LengthSeparating E) (hT : Tower E L) : FreshChain L := by
  induction hT with
  | nil => exact FreshChain.nil
  | @snoc L r hT hv ih =>
    exact FreshChain.snoc ih (fun hm => tower_novel hsep hT r hm hv)

/-- Terms 1, 2 and 3 force both `NovelSummary` and `RenewAt` at every tower stage. -/
theorem renewal_package_forces_novel_and_renew {E : EndogenousRegime}
    (hsep : LengthSeparating E) (hexp : TowerExpressible E) :
    ∀ L : List E.R, Tower E L → NovelSummary E L ∧ RenewAt E L :=
  fun L hT => ⟨tower_novel hsep hT, hexp L hT⟩

/-- Under the three terms, the renewing report is new and extends the tower. -/
theorem tower_extends {E : EndogenousRegime} {L : List E.R}
    (hsep : LengthSeparating E) (hexp : TowerExpressible E) (hT : Tower E L) :
    ∃ r : E.R, r ∉ L ∧ Tower E (L ++ [r]) := by
  obtain ⟨r, hv⟩ := hexp L hT
  exact ⟨r, fun hm => tower_novel hsep hT r hm hv, Tower.snoc hT hv⟩

/-- Under the three terms, towers of every finite length exist and are pairwise distinct. -/
theorem renewal_unbounded {E : EndogenousRegime}
    (hsep : LengthSeparating E) (hexp : TowerExpressible E) :
    ∀ n : Nat, ∃ L : List E.R, Tower E L ∧ FreshChain L ∧ L.length = n
  | 0 => ⟨[], Tower.nil, FreshChain.nil, rfl⟩
  | n + 1 => by
    obtain ⟨L, hT, hF, hlen⟩ := renewal_unbounded hsep hexp n
    obtain ⟨r, hr, hT'⟩ := tower_extends hsep hexp hT
    refine ⟨L ++ [r], hT', FreshChain.snoc hF hr, ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- On a carrier with at most one element, a length-separating regime has no tower of length 2. -/
theorem subsingleton_no_tower_two {E : EndogenousRegime}
    (hsub : ∀ x y : E.R, x = y) (hsep : LengthSeparating E) :
    ¬ ∃ L : List E.R, Tower E L ∧ L.length = 2 := by
  rintro ⟨L, hT, hlen⟩
  cases hT with
  | nil => simp at hlen
  | @snoc L0 r hT0 hv =>
    cases L0 with
    | nil => simp at hlen
    | cons b t =>
      have hmem : r ∈ b :: t := by
        rw [hsub r b]
        exact List.Mem.head t
      exact tower_novel hsep hT0 r hmem hv

/-- On a carrier with at most one element, terms 2 and 3 cannot both hold. -/
theorem subsingleton_blocks_renewal {E : EndogenousRegime}
    (hsub : ∀ x y : E.R, x = y) (hsep : LengthSeparating E) :
    ¬ TowerExpressible E := fun hexp =>
  subsingleton_no_tower_two hsub hsep (by
    obtain ⟨L, hT, _, hlen⟩ := renewal_unbounded hsep hexp 2
    exact ⟨L, hT, hlen⟩)

/-- Regime whose report carrier is the mark presentation `Unit`. -/
abbrev markRegime (M : Type) (val : Unit → M) (summary : List Unit → M) : EndogenousRegime where
  R       := Unit
  M       := M
  val     := val
  summary := summary

/-- Over the mark carrier, a length-separating summary cannot be renewed at every tower stage. -/
theorem mark_carrier_blocks_renewal (M : Type) (val : Unit → M) (summary : List Unit → M)
    (hsep : LengthSeparating (markRegime M val summary)) :
    ¬ TowerExpressible (markRegime M val summary) :=
  subsingleton_blocks_renewal (fun _ _ => rfl) hsep

/-- Mark carrier, counting summary, one meaning (drop term 3). -/
abbrev markCountRegime : EndogenousRegime where
  R       := Unit
  M       := Nat
  val     := fun _ => 0
  summary := List.length

theorem mark_sustains_first_step_only :
    LengthSeparating markCountRegime ∧
      Tower markCountRegime [()] ∧
      NovelSummary markCountRegime [()] ∧
      ¬ RenewAt markCountRegime [()] ∧
      ¬ TowerExpressible markCountRegime := by
  have hsep : LengthSeparating markCountRegime := fun _ _ h => h
  have hT : Tower markCountRegime [()] :=
    Tower.snoc (E := markCountRegime) (L := []) (r := ()) Tower.nil rfl
  refine ⟨hsep, hT, tower_novel hsep hT, ?_, ?_⟩
  · rintro ⟨_, hr⟩
    have h01 : (0 : Nat) = 1 := hr
    exact absurd h01 (by decide)
  · intro hexp
    obtain ⟨_, hr⟩ := hexp [()] hT
    have h01 : (0 : Nat) = 1 := hr
    exact absurd h01 (by decide)

/-- Mark carrier, constant summary (drop term 2). -/
abbrev markConstRegime : EndogenousRegime where
  R       := Unit
  M       := Unit
  val     := fun _ => ()
  summary := fun _ => ()

theorem mark_const_renews_without_novelty :
    TowerExpressible markConstRegime ∧
      ¬ LengthSeparating markConstRegime ∧
      Tower markConstRegime [(), ()] ∧
      ¬ NovelSummary markConstRegime [()] ∧
      (∀ r : markConstRegime.R,
        markConstRegime.val r = markConstRegime.summary [()] → r ∈ ([()] : List Unit)) := by
  refine ⟨fun _ _ => ⟨(), rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro h
    have h01 : (0 : Nat) = 1 := h [] [()] rfl
    exact absurd h01 (by decide)
  · exact Tower.snoc (E := markConstRegime) (L := [()]) (r := ())
      (Tower.snoc (E := markConstRegime) (L := []) (r := ()) Tower.nil rfl) rfl
  · intro h
    exact h () (List.Mem.head []) rfl
  · intro r _
    cases r
    exact List.Mem.head []

/-- Infinite carrier with identity meanings and counting summary: terms 2 and 3 hold. -/
abbrev natRegime : EndogenousRegime where
  R       := Nat
  M       := Nat
  val     := id
  summary := List.length

theorem nat_regime_satisfies_package :
    LengthSeparating natRegime ∧ TowerExpressible natRegime :=
  ⟨fun _ _ h => h, fun L _ => ⟨L.length, rfl⟩⟩

/-- `[0, 1, 3]` keeps terms 2 and 3 but is not retention-coherent (drop term 1). -/
theorem cm_drop_tower :
    LengthSeparating natRegime ∧
      TowerExpressible natRegime ∧
      ¬ NovelSummary natRegime ([0, 1, 3] : List Nat) ∧
      ¬ Tower natRegime ([0, 1, 3] : List Nat) := by
  have hnov : ¬ NovelSummary natRegime ([0, 1, 3] : List Nat) := fun h =>
    h 3 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) rfl
  refine ⟨nat_regime_satisfies_package.1, nat_regime_satisfies_package.2, hnov, ?_⟩
  intro hT
  exact hnov (tower_novel nat_regime_satisfies_package.1 hT)

/-- The natural-number regime renews without bound. -/
theorem nat_regime_unbounded :
    ∀ n : Nat, ∃ L : List Nat, Tower natRegime L ∧ FreshChain L ∧ L.length = n :=
  renewal_unbounded nat_regime_satisfies_package.1 nat_regime_satisfies_package.2

/-- Consecutive prefixes summarize to their length; every other list summarizes to `0`. -/
abbrev prefixSummaryRegime : EndogenousRegime where
  R       := Nat
  M       := Nat
  val     := id
  summary := fun L => if L = List.range L.length then L.length else 0

private theorem summary_range (n : Nat) :
    prefixSummaryRegime.summary (List.range n) = n := by
  simp [prefixSummaryRegime, List.length_range]

private theorem range_is_tower : ∀ n : Nat, Tower prefixSummaryRegime (List.range n)
  | 0 => Tower.nil
  | n + 1 => by
    have hv : prefixSummaryRegime.val n = prefixSummaryRegime.summary (List.range n) :=
      (summary_range n).symm
    rw [List.range_succ]
    exact Tower.snoc (range_is_tower n) hv

private theorem range_novel (n : Nat) : NovelSummary prefixSummaryRegime (List.range n) := by
  intro r hr heq
  have hrlt : r < n := List.mem_range.mp hr
  have hrn : r = n := by
    simpa [prefixSummaryRegime, summary_range n] using heq
  exact absurd hrn (Nat.ne_of_lt hrlt)

private theorem range_renew_at (n : Nat) : RenewAt prefixSummaryRegime (List.range n) :=
  ⟨n, (summary_range n).symm⟩

private theorem empty_singleton_summary :
    prefixSummaryRegime.summary ([] : List Nat) = 0 ∧
      prefixSummaryRegime.summary [1] = 0 := by
  simp [prefixSummaryRegime]

theorem consecutive_prefix_renews_without_pairwise_length_separation :
    prefixSummaryRegime.val = id ∧
      prefixSummaryRegime.summary ([] : List Nat) = prefixSummaryRegime.summary [1] ∧
      ¬ LengthSeparating prefixSummaryRegime ∧
      ∀ n : Nat,
        Tower prefixSummaryRegime (List.range n) ∧
          NovelSummary prefixSummaryRegime (List.range n) ∧
          RenewAt prefixSummaryRegime (List.range n) := by
  refine ⟨rfl, ?_, ?_, fun n => ⟨range_is_tower n, range_novel n, range_renew_at n⟩⟩
  · have hs := empty_singleton_summary
    exact hs.1.trans hs.2.symm
  · intro hsep
    have hs := empty_singleton_summary
    have hlen := hsep [] [1] (hs.1.trans hs.2.symm)
    simp at hlen

/-- Terms 2 and 3 yield a `FirstAdmissionSystem` meeting all four first-admission terms. -/
theorem package_supplies_first_admission {E : EndogenousRegime}
    (hsep : LengthSeparating E) (hexp : TowerExpressible E) :
    ∃ F : FirstAdmissionSystem,
      T_report F ∧ T_retain F ∧ T_distinct F ∧ T_renew F := by
  obtain ⟨r0, hv0⟩ := hexp [] Tower.nil
  have hT1 : Tower E [r0] := Tower.snoc (L := []) (r := r0) Tower.nil hv0
  obtain ⟨r1, hv1⟩ := hexp [r0] hT1
  have hne : E.summary [] ≠ E.summary [r0] := fun h => by
    have hlen := hsep [] [r0] h
    simp at hlen
  refine ⟨{ R := E.R, M := E.M, cZero := E.summary [], cOne := E.summary [r0], lblNe := hne,
            val0 := E.val, val1 := E.val, count := E.summary, countNil := rfl,
            initRep := some r0, rep1 := [r0] },
          ⟨r0, rfl, hv0⟩, ?_, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, ⟨r1, hv1⟩⟩
  intro r h
  cases h
  exact List.Mem.head []

end Renewal

/-- Live glyph stock `S(n)` under fresh admission (`g_new`) and erasure (`g_erased`).
    `SnAntiAdmission.Ledger` tracks `live` (`S(n)`) and `fresh` (`G(n)`) separately
    under `live + retired ≤ fresh`. -/
def surviving (g_curr g_new g_erased : Nat) : Nat :=
  g_curr + g_new - g_erased

/-- Under pure retention (`g_erased = 0`), `CertifiedHistory.glyphStock` (`G(n)`)
    coincides with `surviving` (`S(n)`). -/
theorem history_step_is_retention_branch {First : Prop} {X : Type}
    {S : Stage.{0, 0} X} (h : CertifiedHistory First S)
    {Y : Type} (need : X → Y) (Pol : Policy S) (s : CertifiedStep S need Pol) :
    (CertifiedHistory.advance h need Pol s).glyphStock =
      surviving h.glyphStock s.lift.addedGlyphs 0 := by
  unfold surviving
  rw [Nat.sub_zero]
  exact s.lift.countLaw

/-! ## 4. Layer 4 — Concrete `CertifiedStep` Witnesses & `separated` Countermodel (`SnKernel` §4–§5) -/

namespace ConcreteSteps

private abbrev constFin1Stage : Stage.{0, 0} Bool :=
  ⟨1, Fin 1, fun _ => ⟨0, Nat.zero_lt_one⟩⟩

private def capPolicy : Policy constFin1Stage where
  admissible S' _ := HasCapacity id S'
  internal _ l := l.addedGlyphs = 0
  internal_zero_fresh _ _ h := h

private theorem capPolicy_forces_fresh_ge_one (S' : Stage.{0, 0} Bool)
    (l : LawfulLift constFin1Stage S')
    (hFeas : Feasible (id : Bool → Bool) capPolicy S' l) :
    1 ≤ l.addedGlyphs := by
  rcases hFeas with ⟨⟨code, hInj⟩, hRes⟩
  cases hf : l.addedGlyphs with
  | zero =>
    have hSum : S'.glyphCount = 1 := by
      rw [l.countLaw, hf, Nat.add_zero]
    have hLt0 : (code (S'.rep false)).val < 1 :=
      Nat.lt_of_lt_of_eq (code (S'.rep false)).isLt hSum
    have hLt1 : (code (S'.rep true)).val < 1 :=
      Nat.lt_of_lt_of_eq (code (S'.rep true)).isLt hSum
    have h0 : (code (S'.rep false)).val = 0 := Nat.lt_one_iff.mp hLt0
    have h1 : (code (S'.rep true)).val = 0 := Nat.lt_one_iff.mp hLt1
    have hEqCode : code (S'.rep false) = code (S'.rep true) := Fin.ext (h0.trans h1.symm)
    have hEqRep : S'.rep false = S'.rep true := hInj hEqCode
    exact Bool.noConfusion (hRes false true hEqRep)
  | succ k =>
    exact Nat.succ_le_succ (Nat.zero_le k)

private abbrev fin2BoolStage : Stage.{0, 0} Bool :=
  ⟨2, Fin 2, fun b => if b then ⟨1, Nat.lt_succ_self 1⟩ else ⟨0, Nat.zero_lt_succ 1⟩⟩

private def fin1ToFin2Lift : LawfulLift constFin1Stage fin2BoolStage where
  addedGlyphs := 1
  countLaw := rfl
  glyphEmbed := Fin.castSucc
  glyphEmbed_inj := fun _ _ h => Fin.ext (congrArg (fun z : Fin 2 => z.val) h)
  embed := Fin.castSucc
  retract := fun y => if h : y.val < 1 then some ⟨y.val, h⟩ else none
  retract_iff := fun e' e => by
    constructor
    · intro h
      split at h
      · injection h with heq
        subst heq
        exact Fin.ext rfl
      · cases h
    · intro h
      subst h
      split
      · rfl
      · rename_i hnl
        exact absurd e.isLt hnl
  zeroCost_surj := fun hz => absurd hz (Nat.succ_ne_zero 0)
  forget := fun _ => ⟨0, Nat.zero_lt_one⟩
  forget_rep := fun _ => rfl

/-- Concrete `CertifiedStep` from a 1-glyph constant report on `Bool` to a 2-glyph separating report,
attaining `lift.addedGlyphs = 1` with explicit sufficiency, necessity, and Rule-I priority. -/
def first_minimal_lift_step : CertifiedStep constFin1Stage (id : Bool → Bool) capPolicy where
  a := false
  b := true
  obstruction := ⟨rfl, Bool.noConfusion⟩
  target := fin2BoolStage
  lift := fin1ToFin2Lift
  sufficient := by
    refine ⟨⟨id, fun _ _ h => h⟩, ?_⟩
    intro a b h
    cases a <;> cases b
    · rfl
    · exact Nat.noConfusion (congrArg Fin.val h)
    · exact Nat.noConfusion (congrArg Fin.val h)
    · rfl
  necessary := fun S₀ l₀ hFeas => capPolicy_forces_fresh_ge_one S₀ l₀ hFeas
  priority := by
    rintro ⟨S₀, l₀, hFeas, hInt⟩
    have hGe : 1 ≤ l₀.addedGlyphs := capPolicy_forces_fresh_ge_one S₀ l₀ hFeas
    rw [hInt] at hGe
    exact absurd hGe (Nat.not_succ_le_zero 0)

private abbrev constBoolStage : Stage.{0, 0} Bool :=
  ⟨2, Bool, fun _ => false⟩

private abbrev boolIdentityStage : Stage.{0, 0} Bool :=
  ⟨2, Bool, id⟩

private def boolIdentityLift : LawfulLift constBoolStage boolIdentityStage where
  addedGlyphs := 0
  countLaw := rfl
  glyphEmbed := id
  glyphEmbed_inj := fun _ _ h => h
  embed := id
  retract := some
  retract_iff := fun e' e => ⟨fun h => by cases h; rfl, fun h => by subst h; rfl⟩
  zeroCost_surj := fun _ b => ⟨b, rfl⟩
  forget := fun _ => false
  forget_rep := fun _ => rfl

private def freeInternalPolicy : Policy constBoolStage where
  admissible _ _ := True
  internal _ l := l.addedGlyphs = 0
  internal_zero_fresh _ _ h := h

/-- Concrete `CertifiedStep` with `lift.addedGlyphs = 0` that resolves an obstructed demand. -/
def zero_glyph_growth_step : CertifiedStep constBoolStage (id : Bool → Bool) freeInternalPolicy where
  a := false
  b := true
  obstruction := ⟨rfl, Bool.noConfusion⟩
  target := boolIdentityStage
  lift := boolIdentityLift
  sufficient := ⟨trivial, fun _ _ h => h⟩
  necessary := fun _ _ _ => Nat.zero_le _
  priority := fun _ => rfl

theorem zero_glyph_growth_gains_distinction :
    zero_glyph_growth_step.lift.addedGlyphs = 0 ∧
      zero_glyph_growth_step.target.rep false ≠ zero_glyph_growth_step.target.rep true :=
  ⟨rfl, Bool.noConfusion⟩

/-- Policy treating zero-fresh repairs as already admitted internal operations. -/
def identityAdmittedPolicy : Policy constBoolStage where
  admissible _ l := l.addedGlyphs = 0
  internal _ l := l.addedGlyphs = 0
  internal_zero_fresh _ _ h := h

/-- Policy treating zero-fresh repairs as new (non-internal) operations. -/
def newOperationPolicy : Policy constBoolStage where
  admissible _ l := l.addedGlyphs = 0
  internal _ _ := False
  internal_zero_fresh _ _ h := False.elim h

def identity_admitted_step : CertifiedStep constBoolStage (id : Bool → Bool) identityAdmittedPolicy where
  a := false
  b := true
  obstruction := ⟨rfl, Bool.noConfusion⟩
  target := boolIdentityStage
  lift := boolIdentityLift
  sufficient := ⟨rfl, fun _ _ h => h⟩
  necessary := fun _ _ _ => Nat.zero_le _
  priority := fun _ => rfl

def identity_new_operation_step : CertifiedStep constBoolStage (id : Bool → Bool) newOperationPolicy where
  a := false
  b := true
  obstruction := ⟨rfl, Bool.noConfusion⟩
  target := boolIdentityStage
  lift := boolIdentityLift
  sufficient := ⟨rfl, fun _ _ h => h⟩
  necessary := fun _ _ _ => Nat.zero_le _
  priority := by
    rintro ⟨_, _, _, hInt⟩
    exact False.elim hInt

theorem same_repair_different_rule :
    identity_admitted_step.target = identity_new_operation_step.target ∧
      identity_admitted_step.lift.addedGlyphs = 0 ∧
      identityAdmittedPolicy.internal identity_admitted_step.target identity_admitted_step.lift ∧
      ¬ newOperationPolicy.internal identity_new_operation_step.target identity_new_operation_step.lift :=
  ⟨rfl, rfl, rfl, fun h => h⟩

/-- Two-case identity presentation: no demand on `Bool` exhibits an obstruction `AlephCore.Kernel.O`. -/
abbrev separatedStage : Stage.{0, 0} Bool :=
  ⟨2, Bool, id⟩

theorem separated_no_obstruction {Y : Type} (need : Bool → Y) :
    ¬ ∃ a b, AlephCore.Kernel.O separatedStage.rep need a b := by
  rintro ⟨a, b, h⟩
  exact h.2 (congrArg need h.1)

theorem separated_no_step {Y : Type} (need : Bool → Y) (Pol : Policy separatedStage) :
    CertifiedStep separatedStage need Pol → False :=
  fun s => separated_no_obstruction need ⟨s.a, s.b, s.obstruction⟩

end ConcreteSteps

end Aleph.Capacity

#print axioms Aleph.Capacity.lawfulLift_preserves
#print axioms Aleph.Capacity.CertifiedStep.splits_witness
#print axioms Aleph.Capacity.CertifiedStep.rule_one_zero_fresh
#print axioms Aleph.Capacity.CertifiedStep.cost_unique
#print axioms Aleph.Capacity.CertifiedStep.rules_out_zero_cost
#print axioms Aleph.Capacity.CertifiedStep.toEvolutionStep
#print axioms Aleph.Capacity.CertifiedHistory.G_additive
#print axioms Aleph.Capacity.CertifiedHistory.glyphStock_eq_init_plus_sum
#print axioms Aleph.Capacity.Renewal.renewal_collision_gives_kernelO
#print axioms Aleph.Capacity.history_step_is_retention_branch
#print axioms Aleph.Capacity.CertifiedHistory.step_extends_separated
#print axioms Aleph.Capacity.CertifiedHistory.nodup_fin_length_le
#print axioms Aleph.Capacity.CertifiedHistory.history_separated_growth
#print axioms Aleph.Capacity.CertifiedHistory.history_advances_le_image_gap
#print axioms Aleph.Capacity.CertifiedHistory.image_full_blocks_advance
#print axioms Aleph.Capacity.CertifiedHistory.no_step_of_full_separation
#print axioms Aleph.Capacity.CertifiedHistory.self_containing_repertoire_halts
#print axioms Aleph.Capacity.Renewal.first_four_terms_force_second_distinct_report
#print axioms Aleph.Capacity.Renewal.cm_fa_drop_report_empty
#print axioms Aleph.Capacity.Renewal.cm_fa_drop_retain_external
#print axioms Aleph.Capacity.Renewal.cm_fa_drop_distinct_rebind
#print axioms Aleph.Capacity.Renewal.cm_fa_drop_renew_one_shot
#print axioms Aleph.Capacity.Renewal.cm_fa_drop_report_only_singleton
#print axioms Aleph.Capacity.Renewal.first_admission_forces_kernelO_on_constant_report
#print axioms Aleph.Capacity.Renewal.minimal_renewal_forces_fresh_report
#print axioms Aleph.Capacity.Renewal.cm_drop_novel_summary_self_containing
#print axioms Aleph.Capacity.Renewal.first_admission_four_term_independence_bundle
#print axioms Aleph.Capacity.Renewal.tower_mem_prefix
#print axioms Aleph.Capacity.Renewal.tower_novel
#print axioms Aleph.Capacity.Renewal.tower_fresh
#print axioms Aleph.Capacity.Renewal.renewal_package_forces_novel_and_renew
#print axioms Aleph.Capacity.Renewal.tower_extends
#print axioms Aleph.Capacity.Renewal.renewal_unbounded
#print axioms Aleph.Capacity.Renewal.subsingleton_no_tower_two
#print axioms Aleph.Capacity.Renewal.subsingleton_blocks_renewal
#print axioms Aleph.Capacity.Renewal.mark_carrier_blocks_renewal
#print axioms Aleph.Capacity.Renewal.mark_sustains_first_step_only
#print axioms Aleph.Capacity.Renewal.mark_const_renews_without_novelty
#print axioms Aleph.Capacity.Renewal.nat_regime_satisfies_package
#print axioms Aleph.Capacity.Renewal.cm_drop_tower
#print axioms Aleph.Capacity.Renewal.nat_regime_unbounded
#print axioms Aleph.Capacity.Renewal.consecutive_prefix_renews_without_pairwise_length_separation
#print axioms Aleph.Capacity.Renewal.package_supplies_first_admission
#print axioms Aleph.Capacity.ConcreteSteps.first_minimal_lift_step
#print axioms Aleph.Capacity.ConcreteSteps.zero_glyph_growth_gains_distinction
#print axioms Aleph.Capacity.ConcreteSteps.same_repair_different_rule
#print axioms Aleph.Capacity.ConcreteSteps.separated_no_obstruction
#print axioms Aleph.Capacity.ConcreteSteps.separated_no_step
