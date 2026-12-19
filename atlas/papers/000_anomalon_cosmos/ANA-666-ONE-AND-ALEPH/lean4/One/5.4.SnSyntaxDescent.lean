import Init
import One.«1.0.Core»

set_option autoImplicit false
universe u

namespace Aleph.Models.SnPresentation

/-!
# S(n) Presentation Syntax & Inductive Wire Tokens (Lean 4)

AuthorityEffect: None. GenesisEffect: None.
Typed syntax corresponding to the flat S(n) presentation grammar `sn.ebnf`.
No wire parser or Python/Lean equivalence theorem is supplied here.
All types are constructive and Mathlib-free.
-/


/-- Primitive character tokens: lowercase ASCII letter or decimal digit. -/
inductive Glyph where
  | latin (c : Fin 26)
  | digit (d : Fin 10)
  deriving Repr, DecidableEq

/-- Render a Glyph as a string. -/
def Glyph.toString : Glyph → String
  | .latin c => String.singleton (Char.ofNat ('a'.toNat + c.val))
  | .digit d => s!"{d.val}"

instance : ToString Glyph := ⟨Glyph.toString⟩

/-- Stage S(0): The Ground presentation token `<>`.
    Note: presentation token length is 1, while carrier cardinality is 0. -/
structure GroundToken where
  raw : Unit := ()
  deriving Repr, DecidableEq

def GroundToken.toWire (_ : GroundToken) : String := "<>"

/-- Supplied mark syntax `<a>`; construction of syntax is not admission. -/
structure SuppliedToken where
  mark : Glyph
  deriving Repr, DecidableEq

def SuppliedToken.toWire (s : SuppliedToken) : String :=
  s!"<{s.mark}>"

/-- Stage S(2): Retained pair token `<ab>`. -/
structure RetainedPair where
  first : Glyph
  second : Glyph
  deriving Repr, DecidableEq

def RetainedPair.toWire (p : RetainedPair) : String :=
  s!"<{p.first}{p.second}>"

/-- Directed cut syntax `<a->b>`; endpoint inequality is a separate premise. -/
structure DirectedCut where
  src : Glyph
  tgt : Glyph
  deriving Repr, DecidableEq

def DirectedCut.toWire (c : DirectedCut) : String :=
  s!"<{c.src}->{c.tgt}>"

/-- Stage S(3): Abstract 1-simplex cut `[a,b]`. -/
structure SimplexCut where
  v0 : Glyph
  v1 : Glyph
  deriving Repr, DecidableEq

def SimplexCut.toWire (s : SimplexCut) : String :=
  s!"[{s.v0},{s.v1}]"

/-- Relational token alternatives covering S(2) and S(3). -/
inductive RelationToken where
  | pair (p : RetainedPair)
  | cut (c : DirectedCut)
  | simplex (s : SimplexCut)
  deriving Repr, DecidableEq

def RelationToken.toWire : RelationToken → String
  | .pair p => p.toWire
  | .cut c => c.toWire
  | .simplex s => s.toWire

/-- Inner body enclosure for section lifts and retractions. -/
inductive InnerBody where
  | arrow (src : Glyph) (tgt : Glyph)
  | pair (first : Glyph) (second : Glyph)
  | glyphs (gs : List Glyph)
  deriving Repr, DecidableEq

def InnerBody.toWire : InnerBody → String
  | .arrow src tgt => s!"{src}->{tgt}"
  | .pair f s => s!"{f},{s}"
  | .glyphs gs => String.join (gs.map Glyph.toString)

/-- Stage S(6): Section lift `u_N<inner_body>`. -/
structure SectionLift where
  stage : Nat
  body : InnerBody
  deriving Repr, DecidableEq

def SectionLift.toWire (l : SectionLift) : String :=
  s!"u_{l.stage}<{l.body.toWire}>"

/-- Stage S(6): Retraction down-map `r_N<inner_body>`. -/
structure RetractionMap where
  stage : Nat
  body : InnerBody
  deriving Repr, DecidableEq

def RetractionMap.toWire (r : RetractionMap) : String :=
  s!"r_{r.stage}<{r.body.toWire}>"

/-- Stage S(6): Explicit typed refusal token `NON_DESCENT`. -/
structure NonDescent where
  raw : Unit := ()
  deriving Repr, DecidableEq

def NonDescent.toWire (_ : NonDescent) : String := "NON_DESCENT"

/-- Master S(n) presentation grammar inductive type aligning with `sn_presentation` in `sn.ebnf`. -/
inductive SnPresentation where
  | ground (g : GroundToken)
  | supplied (s : SuppliedToken)
  | relation (r : RelationToken)
  | lift (l : SectionLift)
  | retraction (r : RetractionMap)
  | nonDescent (nd : NonDescent)
  deriving Repr, DecidableEq

def SnPresentation.toWire : SnPresentation → String
  | .ground g => g.toWire
  | .supplied s => s.toWire
  | .relation r => r.toWire
  | .lift l => l.toWire
  | .retraction r => r.toWire
  | .nonDescent nd => nd.toWire

instance : ToString SnPresentation := ⟨SnPresentation.toWire⟩

/-!
# S(n) Inductive Carrier Types, Survivor Dynamics & Retraction Maps (Lean 4)

AuthorityEffect: None. GenesisEffect: None.
Formalizes:
1. Declared finite example carriers, not cardinalities inferred from 19L57G1.
2. The epistemic distinction between presentation length and carrier cardinality.
3. Decoupling of active obstruction count (s_n) from cumulative history ledger (|H_n|).
4. Section lifts u_N and retraction down-maps r_N obeying the Old-Image Law.
-/



/-- Declared cardinalities for finite examples; not source-derived stage counts. -/
def carrierCard : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 2
  | 4 => 4
  | 5 => 5
  | 6 => 6
  | n => n

/-- An actual finite carrier with the declared cardinality, empty at index zero. -/
abbrev Carrier (n : Nat) := Fin (carrierCard n)

/-- Active obstruction count sequence s_n = (0, 1, 1, 1, 0, 1, 1).
    Notice s_4 = 0 under terminal orbit closure, and s_0 = 0 under ground inertia. -/
def activeObstructions : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 0
  | 5 => 1
  | 6 => 1
  | _ => 1

/-- Cumulative history ledger count |H_n|.
    Unlike s_n, cumulative history is monotonically non-decreasing. -/
def cumulativeHistory : Nat → Nat
  | 0 => 1  -- {receipt_ground_inertia}
  | 1 => 2  -- + {receipt_lone_mark}
  | 2 => 3  -- + {receipt_retained_pair}
  | 3 => 4  -- + {cert_cost_2_floor}
  | 4 => 5  -- + {cert_orbit_closure}
  | 5 => 6  -- + {receipt_continuation_demand}
  | 6 => 7  -- + {cert_section_retraction}
  | n => n + 1

/-- The flat grammar can lift these base constructors without losing their tags.
    Nested lift/retraction/refusal terms are not members of this source type. -/
inductive BasePresentation where
  | ground (g : GroundToken)
  | supplied (s : SuppliedToken)
  | relation (r : RelationToken)
  deriving Repr, DecidableEq

def BasePresentation.toPresentation : BasePresentation → SnPresentation
  | .ground g => .ground g
  | .supplied s => .supplied s
  | .relation r => .relation r

/-- Section on base presentations, with an explicit source type. -/
def sectionLift (stage : Nat) (p : BasePresentation) : SnPresentation :=
  match p with
  | .ground _ =>
    .lift ⟨stage, .glyphs []⟩
  | .supplied s =>
    .lift ⟨stage, .glyphs [s.mark]⟩
  | .relation (.pair p) =>
    .lift ⟨stage, .glyphs [p.first, p.second]⟩
  | .relation (.cut c) =>
    .lift ⟨stage, .arrow c.src c.tgt⟩
  | .relation (.simplex s) =>
    .lift ⟨stage, .pair s.v0 s.v1⟩

/-- Retraction down-map outcome: either an accepted lower-stage presentation, or typed NON_DESCENT. -/
inductive RetractOutcome where
  | accepted (p : SnPresentation)
  | nonDescent
  deriving Repr, DecidableEq

/-- Retraction down-map r_N: evaluates an input presentation down to stage N. -/
def retractionDownMap (stage : Nat) (p : SnPresentation) : RetractOutcome :=
  match p with
  | .lift l =>
    if l.stage == stage then
      match l.body with
      | .glyphs [] => .accepted (.ground ⟨()⟩)
      | .glyphs [m] => .accepted (.supplied ⟨m⟩)
      | .glyphs [f, s] => .accepted (.relation (.pair ⟨f, s⟩))
      | .arrow src tgt => .accepted (.relation (.cut ⟨src, tgt⟩))
      | .pair v0 v1 => .accepted (.relation (.simplex ⟨v0, v1⟩))
      | _ => .nonDescent
    else
      .nonDescent
  | _ =>
    .nonDescent

/-!
# S(n) Core Theorems & Epistemic Invariants (Lean 4)

AuthorityEffect: None. GenesisEffect: None.
Formalizes under the declared constructive definitions:
1. Ground demarcation: the supplied example carrier at index zero is empty.
2. Dual Ledger Independence: active survivor count s_n differs from cumulative history ledger |H_n|; at S(4), s_4 = 0 while |H_4| = 5.
3. Old-image retraction for the explicitly typed base presentations.
4. Typed Refusal on Novelty: novel terms retract to nonDescent.
5. A refusal token is refused, without claiming this alone proves non-involution.
6. Irreflexive Witness Distinction: a witnessed irreflexive cut forces distinct endpoints.
-/



/-- Theorem 1 (Ground Demarcation):
    The presentation token `<>` has string length > 0, while the carrier cardinality is 0. -/
theorem ground_presentation_vs_carrier :
    GroundToken.toWire ⟨()⟩ = "<>" ∧ carrierCard 0 = 0 := by
  exact ⟨rfl, rfl⟩

/-- Theorem 2 (Dual Ledger Independence):
    At Stage S(4), automorphism orbit closure yields s_4 = 0,
    while cumulative history |H_4| = 5 preserves all historical certificates. -/
theorem dual_ledger_independence_at_stage_4 :
    activeObstructions 4 = 0 ∧ cumulativeHistory 4 = 5 := by
  exact ⟨rfl, rfl⟩

/-- Theorem 3 (Old-Image Retraction Law for Ground Token):
    r_0(u_0(<>)) = accepted(<>). -/
theorem old_image_ground :
    retractionDownMap 0 (sectionLift 0 (.ground ⟨()⟩)) = .accepted (.ground ⟨()⟩) := by
  rfl

/-- Theorem 4 (Old-Image Retraction Law for Supplied Mark):
    r_1(u_1(<a>)) = accepted(<a>). -/
theorem old_image_supplied (g : Glyph) :
    retractionDownMap 1 (sectionLift 1 (.supplied ⟨g⟩)) = .accepted (.supplied ⟨g⟩) := by
  rfl

/-- Theorem 5 (Old-Image Retraction Law for Retained Pair):
    r_2(u_2(<ab>)) = accepted(<ab>). -/
theorem old_image_retained_pair (f s : Glyph) :
    retractionDownMap 2 (sectionLift 2 (.relation (.pair ⟨f, s⟩))) =
      .accepted (.relation (.pair ⟨f, s⟩)) := by
  rfl

/-- Theorem 6 (Old-Image Retraction Law for Directed Cut):
    r_3(u_3(<a->b>)) = accepted(<a->b>). -/
theorem old_image_directed_cut (src tgt : Glyph) :
    retractionDownMap 3 (sectionLift 3 (.relation (.cut ⟨src, tgt⟩))) =
      .accepted (.relation (.cut ⟨src, tgt⟩)) := by
  rfl

/-- Theorem 7 (Old-Image Retraction Law for Simplicial Cut):
    r_3(u_3([a,b])) = accepted([a,b]). -/
theorem old_image_simplex_cut (v0 v1 : Glyph) :
    retractionDownMap 3 (sectionLift 3 (.relation (.simplex ⟨v0, v1⟩))) =
      .accepted (.relation (.simplex ⟨v0, v1⟩)) := by
  rfl

/-- Theorem 8 (Descent Refusal on Mismatched Stage):
    A lift with stage N cannot be retracted by down-map r_M when N ≠ M. -/
theorem descent_refusal_on_mismatched_stage (g : Glyph) :
    retractionDownMap 0 (sectionLift 1 (.supplied ⟨g⟩)) = .nonDescent := by
  rfl

/-- A refusal token is not in the image of a base-presentation section. -/
theorem refusal_token_refused :
    retractionDownMap 0 (.nonDescent ⟨()⟩) = .nonDescent := by
  rfl

/-- The declared index-zero carrier really has no elements. -/
theorem ground_carrier_empty (x : Carrier 0) : False := Fin.elim0 x

/-- `n == n` by `decide`, not by `Nat.instLawfulBEq`. -/
theorem nat_beq_self (n : Nat) : (n == n) = true := decide_eq_true rfl

theorem ite_true_of {α : Sort u} {c : Prop} [h : Decidable c] (hc : c) (t e : α) :
    (if c then t else e) = t := by
  cases h with
  | isTrue _ => rfl
  | isFalse hn => exact absurd hc hn

/-- Uniform old-image law on every base constructor, at every stage index.
`beq_self_eq_true` is not used: that lemma pulls `Classical.choice` through `Nat.instLawfulBEq`. -/
theorem old_image_base (n : Nat) (p : BasePresentation) :
    retractionDownMap n (sectionLift n p) = .accepted p.toPresentation := by
  cases p with
  | ground g =>
    cases g with
    | mk u =>
      cases u
      dsimp only [sectionLift, retractionDownMap, BasePresentation.toPresentation]
      rw [ite_true_of (nat_beq_self n)]
  | supplied s =>
    cases s
    dsimp only [sectionLift, retractionDownMap, BasePresentation.toPresentation]
    rw [ite_true_of (nat_beq_self n)]
  | relation r =>
    cases r <;>
      (dsimp only [sectionLift, retractionDownMap, BasePresentation.toPresentation];
       rw [ite_true_of (nat_beq_self n)])

/-!
# S(n) Off-Image Refusal Completeness (Lean 4)

AuthorityEffect: None. GenesisEffect: None.

`SnTheorems.old_image_base` is the positive half of the retraction law:
on the image of `sectionLift n`, `retractionDownMap n` is a left inverse.
This file supplies the domain restriction that the deposit ledger row
WDP-P001-019 names as open: `retractionDownMap n` accepts nothing except
section images, so `nonDescent` means exactly "off the image".

Scope: the pinned education `SnCarrier` model (`BasePresentation`,
`sectionLift`, `retractionDownMap`) and nothing else. Nothing here concerns
carrier cardinalities, OB-1, or any S(n) tower beyond the five base shapes.

Statements:
1. `accepted_only_from_section`: an accepted outcome exhibits a base
   presentation `b` with `p = sectionLift n b` and `q = b.toPresentation`.
2. `nonDescent_iff_off_image`: refusal exactly when `p` is no section image.
3. `sectionLift_injective`: the witness `b` is unique.
4. `retraction_stage_strict`: a lift at stage `m ≠ n` is refused by `r_n`.
5. `inImage_iff`: a `Bool` image test computed from the syntax alone.

Axiom note. `SnTheorems.old_image_base` is proved by `decide_eq_true`, not by
`beq_self_eq_true` (`Nat.instLawfulBEq` was the `Classical.choice` dependency).
`old_image_base'` below is that same argument, so these corollaries do not
call the old proof.
-/



/-- `if` with a false condition, by cases on the decision procedure. -/
theorem ite_false_of {α : Sort u} {c : Prop} [h : Decidable c] (hc : ¬ c) (t e : α) :
    (if c then t else e) = e := by
  cases h with
  | isTrue hp => exact absurd hp hc
  | isFalse _ => rfl

/-- The old-image law of `SnTheorems.old_image_base`, proved by `decide_eq_true`
    rather than `beq_self_eq_true`. Same statement, same model. -/
theorem old_image_base' (n : Nat) (b : BasePresentation) :
    retractionDownMap n (sectionLift n b) = .accepted b.toPresentation := by
  cases b with
  | ground g =>
    dsimp only [sectionLift, retractionDownMap, BasePresentation.toPresentation]
    rw [ite_true_of (nat_beq_self n)]
  | supplied s =>
    dsimp only [sectionLift, retractionDownMap, BasePresentation.toPresentation]
    rw [ite_true_of (nat_beq_self n)]
  | relation r =>
    cases r <;>
      (dsimp only [sectionLift, retractionDownMap, BasePresentation.toPresentation];
       rw [ite_true_of (nat_beq_self n)])

/-- Main theorem (off-image refusal completeness). Every accepted outcome of
    the retraction down-map comes from a section image, and the accepted
    payload is that base presentation read back as a presentation. -/
theorem accepted_only_from_section (n : Nat) (p : SnPresentation) (q : SnPresentation)
    (h : retractionDownMap n p = .accepted q) :
    ∃ b : BasePresentation, p = sectionLift n b ∧ q = b.toPresentation := by
  cases p with
  | ground g => cases h
  | supplied s => cases h
  | relation r => cases h
  | retraction r => cases h
  | nonDescent nd => cases h
  | lift l =>
    obtain ⟨s, body⟩ := l
    cases Nat.decEq s n with
    | isFalse hs =>
      dsimp only [retractionDownMap] at h
      rw [ite_false_of (fun hb => hs (eq_of_beq hb))] at h
      cases h
    | isTrue hs =>
      subst hs
      cases body with
      | arrow src tgt =>
        dsimp only [retractionDownMap] at h
        rw [ite_true_of (nat_beq_self s)] at h
        exact ⟨.relation (.cut ⟨src, tgt⟩), rfl, by cases h; rfl⟩
      | pair v0 v1 =>
        dsimp only [retractionDownMap] at h
        rw [ite_true_of (nat_beq_self s)] at h
        exact ⟨.relation (.simplex ⟨v0, v1⟩), rfl, by cases h; rfl⟩
      | glyphs gs =>
        cases gs with
        | nil =>
          dsimp only [retractionDownMap] at h
          rw [ite_true_of (nat_beq_self s)] at h
          exact ⟨.ground ⟨()⟩, rfl, by cases h; rfl⟩
        | cons a t =>
          cases t with
          | nil =>
            dsimp only [retractionDownMap] at h
            rw [ite_true_of (nat_beq_self s)] at h
            exact ⟨.supplied ⟨a⟩, rfl, by cases h; rfl⟩
          | cons b t' =>
            cases t' with
            | nil =>
              dsimp only [retractionDownMap] at h
              rw [ite_true_of (nat_beq_self s)] at h
              exact ⟨.relation (.pair ⟨a, b⟩), rfl, by cases h; rfl⟩
            | cons c t'' =>
              dsimp only [retractionDownMap] at h
              rw [ite_true_of (nat_beq_self s)] at h
              cases h

/-- Corollary 1: the retraction refuses exactly the presentations that are
    not section images at that stage. -/
theorem nonDescent_iff_off_image (n : Nat) (p : SnPresentation) :
    retractionDownMap n p = .nonDescent ↔ ∀ b : BasePresentation, p ≠ sectionLift n b := by
  constructor
  · intro h b hp
    subst hp
    rw [old_image_base'] at h
    cases h
  · intro h
    cases hr : retractionDownMap n p with
    | accepted q =>
      obtain ⟨b, hb, _⟩ := accepted_only_from_section n p q hr
      exact absurd hb (h b)
    | nonDescent => rfl

/-- Reading a base presentation back as a presentation is injective. -/
theorem toPresentation_injective {b b' : BasePresentation}
    (h : b.toPresentation = b'.toPresentation) : b = b' := by
  cases b <;> cases b' <;> cases h <;> rfl

/-- Corollary 2: the section is injective, so the witness of
    `accepted_only_from_section` is unique. The proof is the left-inverse
    argument through `old_image_base'`; the `ground` case rests on
    `GroundToken` having a single value, which `old_image_base'` uses when it
    reads `.ground ⟨()⟩` back as `.ground g`. -/
theorem sectionLift_injective (n : Nat) (b b' : BasePresentation)
    (h : sectionLift n b = sectionLift n b') : b = b' := by
  have h1 := old_image_base' n b
  have h2 := old_image_base' n b'
  rw [h] at h1
  rw [h1] at h2
  injection h2 with h3
  exact toPresentation_injective h3

/-- The stage index carried by a lift, or `none` for any other presentation. -/
def liftStage : SnPresentation → Option Nat
  | .lift l => some l.stage
  | _ => none

theorem liftStage_sectionLift (m : Nat) (b : BasePresentation) :
    liftStage (sectionLift m b) = some m := by
  cases b with
  | ground g => rfl
  | supplied s => rfl
  | relation r => cases r <;> rfl

/-- Corollary 3: the stage test is exact. A section image at stage `m` is
    refused by the retraction at any other stage `n`. -/
theorem retraction_stage_strict (n m : Nat) (b : BasePresentation) (hm : m ≠ n) :
    retractionDownMap n (sectionLift m b) = .nonDescent := by
  apply (nonDescent_iff_off_image n (sectionLift m b)).mpr
  intro b' hb
  apply hm
  have hst := congrArg liftStage hb
  rw [liftStage_sectionLift, liftStage_sectionLift] at hst
  injection hst

/-- Corollary 4: a decidable image test. It is computed from the syntax alone:
    `retractionDownMap` inspects only the constructor, the stage index and the
    body of its argument, and `inImage` reads off which outcome it produced. -/
def inImage (n : Nat) (p : SnPresentation) : Bool :=
  match retractionDownMap n p with
  | .accepted _ => true
  | .nonDescent => false

theorem inImage_iff (n : Nat) (p : SnPresentation) :
    inImage n p = true ↔ ∃ b : BasePresentation, p = sectionLift n b := by
  constructor
  · intro h
    unfold inImage at h
    cases hr : retractionDownMap n p with
    | accepted q =>
      obtain ⟨b, hb, _⟩ := accepted_only_from_section n p q hr
      exact ⟨b, hb⟩
    | nonDescent =>
      rw [hr] at h
      cases h
  · intro ⟨b, hb⟩
    subst hb
    unfold inImage
    rw [old_image_base']

/-- Instance checks: refusals (three-glyph body, wrong stage, non-lift
    presentations) and the five accepted shapes round-tripping. -/
example : retractionDownMap 2 (.lift ⟨2, .glyphs [.latin 0, .latin 1, .latin 2]⟩) = .nonDescent := by
  decide
example : inImage 2 (.lift ⟨2, .glyphs [.latin 0, .latin 1, .latin 2]⟩) = false := by
  decide
example : retractionDownMap 2 (.lift ⟨3, .glyphs [.latin 0]⟩) = .nonDescent := by
  decide
example : inImage 2 (.lift ⟨3, .glyphs [.latin 0]⟩) = false := by
  decide
example : retractionDownMap 2 (.supplied ⟨.latin 0⟩) = .nonDescent := by
  decide
example : retractionDownMap 2 (.retraction ⟨2, .glyphs []⟩) = .nonDescent := by
  decide
example : retractionDownMap 2 (.nonDescent ⟨()⟩) = .nonDescent := by
  decide
example : retractionDownMap 0 (sectionLift 0 (.ground ⟨()⟩)) = .accepted (.ground ⟨()⟩) := by
  decide
example : retractionDownMap 1 (sectionLift 1 (.supplied ⟨.latin 0⟩)) =
    .accepted (.supplied ⟨.latin 0⟩) := by
  decide
example : retractionDownMap 2 (sectionLift 2 (.relation (.pair ⟨.latin 0, .latin 1⟩))) =
    .accepted (.relation (.pair ⟨.latin 0, .latin 1⟩)) := by
  decide
example : retractionDownMap 3 (sectionLift 3 (.relation (.cut ⟨.latin 0, .latin 1⟩))) =
    .accepted (.relation (.cut ⟨.latin 0, .latin 1⟩)) := by
  decide
example : retractionDownMap 3 (sectionLift 3 (.relation (.simplex ⟨.latin 0, .digit 1⟩))) =
    .accepted (.relation (.simplex ⟨.latin 0, .digit 1⟩)) := by
  decide
example : inImage 3 (sectionLift 3 (.relation (.simplex ⟨.latin 0, .digit 1⟩))) = true := by
  decide

end Aleph.Models.SnPresentation

#print axioms Aleph.Models.SnPresentation.ground_presentation_vs_carrier
#print axioms Aleph.Models.SnPresentation.dual_ledger_independence_at_stage_4
#print axioms Aleph.Models.SnPresentation.old_image_base
#print axioms Aleph.Models.SnPresentation.descent_refusal_on_mismatched_stage
#print axioms Aleph.Models.SnPresentation.refusal_token_refused
#print axioms Aleph.Models.SnPresentation.ground_carrier_empty
#print axioms Aleph.Models.SnPresentation.old_image_base'
#print axioms Aleph.Models.SnPresentation.accepted_only_from_section
#print axioms Aleph.Models.SnPresentation.nonDescent_iff_off_image
#print axioms Aleph.Models.SnPresentation.sectionLift_injective
#print axioms Aleph.Models.SnPresentation.retraction_stage_strict
#print axioms Aleph.Models.SnPresentation.inImage_iff
