import Init

/-!
# CosmosCanonical — portable mathematical witness program

Single-file consolidation of AlephCanonical and the mathematical Cosmos ladder.
The retained Aleph kernels are not replaced by a claim of a new foundation.
Run with: lean --run CosmosCanonical.lean
Verified using Lean 4.14.0; imports only Init.

Scope:
* the supplied floor, readings, alphabets, arithmetic and histories are host data;
* the extra ladder witnesses are conditional finite models;
* the triangle below is a graph without a filled two-simplex;
* an implementation join is not a mathematical derivation between its domains;
* referenced Rust assembly code and wider Aleph owners are not included here;
* raw-occurrence licensing (OWE-05), universal generation and completion stay open.

The executable reports mathematical checks and open obligations. Its outputs
do not make empirical predictions or grant authority.
-/


/-!
# AlephCanonical: a self-contained condensation of the supplied Lean sources

Only Lean core is imported. No Mathlib or project-local import is required.

Namespaces preserve different models rather than identifying their types:
* `AlephCanonical.Projection`: report collisions and lawful refinement.
* `Woland`: readings, events, live inventory, witnesses, and quiescence.
* `Genesis`: dependency withdrawal, renewal, reachability, and recurrence.
* `WordModel`: the older prefix-retention model and class-relative obstruction.

Retained declarations keep their source proof bodies. Redundant declarations,
unused helpers, aggregate modules, and repeated audit commands are omitted.
The Projection section formalizes the earlier supplied mathematical core.

Scope fences:
* host types, lists, equality, Nat, and recursion are supplied, not derived;
* K7 already means sameness implies full host-list equality;
* `Woland.coherent` checks current standing, not certification at each prefix;
* `Woland.terminationPossible` means quiescence, not absence of successors;
* `Woland.MSS` certifies coherence, not minimum construction cost;
* bare event-suffix satisfiability need not preserve other obligations;
* tally collapse concerns the set reading, not every reading lacking K6;
* no universal generation, continuum, cyclotomic, or MUB theorem is asserted.

Source families: WolandFoundation (reading/event version and older word version),
WolandGenesis, and the supplied ALEPH_CANONICAL mathematical synthesis.
-/

namespace AlephCanonical.Projection

universe u v w z

def Obstruction {X : Type u} {R : Type v} {Q : Type w}
    (report : X → R) (need : X → Q) (a b : X) : Prop :=
  report a = report b ∧ need a ≠ need b

def Factors {X : Type u} {R : Type v} {Q : Type w}
    (report : X → R) (need : X → Q) : Prop :=
  ∃ decode : R → Q, ∀ x, decode (report x) = need x

structure Certificate (X : Type u) (R : Type v) (Q : Type w) where
  report : X → R
  need : X → Q
  left : X
  right : X
  sameReport : report left = report right
  differentNeed : need left ≠ need right

theorem obstruction_blocks_factorization {X : Type u} {R : Type v} {Q : Type w}
    {report : X → R} {need : X → Q} {a b : X}
    (h : Obstruction report need a b) : ¬ Factors report need := by
  rintro ⟨decode, hd⟩
  exact h.2 ((hd a).symm.trans ((congrArg decode h.1).trans (hd b)))

theorem postprocessing_preserves_collision
    {X : Type u} {R : Type v} {Q : Type w} {T : Type z}
    {report : X → R} {need : X → Q} {a b : X}
    (h : Obstruction report need a b) (f : R → T) :
    Obstruction (fun x => f (report x)) need a b :=
  ⟨congrArg f h.1, h.2⟩

def joint {X : Type u} {R : Type v} {Q : Type w}
    (report : X → R) (need : X → Q) : X → R × Q :=
  fun x => (report x, need x)

theorem joint_retains_and_resolves {X : Type u} {R : Type v} {Q : Type w}
    (report : X → R) (need : X → Q) :
    Factors (joint report need) report ∧ Factors (joint report need) need :=
  ⟨⟨Prod.fst, fun _ => rfl⟩, ⟨Prod.snd, fun _ => rfl⟩⟩

theorem joint_kernel {X : Type u} {R : Type v} {Q : Type w}
    (report : X → R) (need : X → Q) (a b : X) :
    joint report need a = joint report need b ↔
      report a = report b ∧ need a = need b :=
  ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
    fun h => Prod.ext h.1 h.2⟩

theorem joint_least {X : Type u} {R : Type v} {Q : Type w} {T : Type z}
    (report : X → R) (need : X → Q) (refined : X → T)
    (p : T → R) (d : T → Q)
    (hp : ∀ x, p (refined x) = report x)
    (hd : ∀ x, d (refined x) = need x) :
    Factors refined (joint report need) :=
  ⟨fun t => (p t, d t), fun x => Prod.ext (hp x) (hd x)⟩

theorem strict_refinement_of_certificate
    {X : Type u} {R : Type v} {Q : Type w} (c : Certificate X R Q) :
    c.report c.left = c.report c.right ∧
      joint c.report c.need c.left ≠ joint c.report c.need c.right :=
  ⟨c.sameReport, fun h => c.differentNeed (congrArg Prod.snd h)⟩

theorem repeated_demand_adds_no_distinction
    {X : Type u} {R : Type v} {Q : Type w}
    (report : X → R) (need : X → Q) (a b : X) :
    joint (joint report need) need a = joint (joint report need) need b ↔
      joint report need a = joint report need b :=
  ⟨fun h => congrArg Prod.fst h,
    fun h => Prod.ext h (congrArg (fun p : R × Q => p.2) h)⟩

theorem injective_report_has_no_collision
    {X : Type u} {R : Type v} {Q : Type w}
    (report : X → R) (need : X → Q)
    (hinj : ∀ a b, report a = report b → a = b) (a b : X) :
    ¬ Obstruction report need a b :=
  fun h => h.2 (congrArg need (hinj a b h.1))

theorem first_coordinate_loses_second :
    ¬ Factors (Prod.fst : Bool × Bool → Bool) Prod.snd := by
  apply obstruction_blocks_factorization
    (a := (false, false)) (b := (false, true))
  exact ⟨rfl, by decide⟩

theorem asymmetric_witness_distinguishes
    {X : Type u} (r : X → X → Prop) {a b : X}
    (forward : r a b) (reverseFails : ¬ r b a) : a ≠ b := by
  intro h
  subst b
  exact reverseFails forward

theorem irreflexive_witness_distinguishes
    {X : Type u} (r : X → X → Prop) (hi : ∀ x, ¬ r x x)
    {a b : X} (h : r a b) : a ≠ b := by
  intro heq
  subst b
  exact hi a h

end AlephCanonical.Projection

/-! ## Woland: source-inspected conditional models -/

namespace Woland

-- Source: Glyph.lean
inductive Glyph where
  | gA : Glyph
  | gB : Glyph
  deriving DecidableEq, Repr

abbrev Expr := List Glyph

def occOf {α : Type} [DecidableEq α] (g : α) : List α → Nat
  | [] => 0
  | a :: t => (if a = g then 1 else 0) + occOf g t

def subL {α : Type} (x y : List α) : Prop := ∀ a, a ∈ x → a ∈ y

theorem occOf_single_self {α : Type} [DecidableEq α] (a : α) : occOf a [a] = 1 := by
  simp [occOf]

theorem occOf_single_of_ne {α : Type} [DecidableEq α] {a b : α} (h : b ≠ a) :
    occOf a [b] = 0 := by
  simp [occOf, h]

theorem subL_refl {α : Type} (x : List α) : subL x x := fun _ h => h

theorem subL_trans {α : Type} {x y z : List α} (h1 : subL x y) (h2 : subL y z) :
    subL x z := fun a ha => h2 a (h1 a ha)

theorem singleInj {α : Type} (a b : α) (h : [a] = [b]) : a = b := by
  injection h

-- Source: Reading.lean
structure Reading (α : Type) where
  rel : List α → List α → Prop

def Reading.reflR {α : Type} (R : Reading α) : Prop := ∀ x, R.rel x x

def Reading.symmR {α : Type} (R : Reading α) : Prop := ∀ ⦃x y⦄, R.rel x y → R.rel y x

def Reading.transR {α : Type} (R : Reading α) : Prop :=
  ∀ ⦃x y z⦄, R.rel x y → R.rel y z → R.rel x z

def Reading.distinctive {α : Type} (R : Reading α) : Prop :=
  ∀ a b : α, R.rel [a] [b] → a = b

def Reading.frameSeparating {α : Type} (R : Reading α) : Prop :=
  ∀ x : List α, x ≠ [] → ¬ R.rel [] x

def Reading.multiplicityRespecting {α : Type} [DecidableEq α] (R : Reading α) : Prop :=
  ∀ (g : α) (x y : List α), R.rel x y → occOf g x = occOf g y

def Reading.orderRespecting {α : Type} (R : Reading α) : Prop :=
  ∀ ⦃x y⦄, R.rel x y → x = y

def faithful {α : Type} : Reading α := ⟨fun x y => x = y⟩

def multisetR {α : Type} [DecidableEq α] : Reading α :=
  ⟨fun x y => ∀ g : α, occOf g x = occOf g y⟩

def setR {α : Type} : Reading α := ⟨fun x y => subL x y ∧ subL y x⟩

def coarsest {α : Type} : Reading α := ⟨fun _ _ => True⟩

def vacuous {α : Type} : Reading α := ⟨fun _ _ => False⟩

def directedR {α : Type} : Reading α :=
  ⟨fun x y => x = y ∨ ∃ a : α, x = [] ∧ y = [a]⟩

def nontransR {α : Type} : Reading α :=
  ⟨fun x y => x = y ∨ (x = [] ∧ y ≠ []) ∨ (y = [] ∧ x ≠ [])⟩

def bridgeCan {α : Type} [DecidableEq α] (a : α) (x : List α) : List α :=
  if x = [a] then [] else x

def bridgeR {α : Type} [DecidableEq α] (a : α) : Reading α :=
  ⟨fun x y => bridgeCan a x = bridgeCan a y⟩

def mergeCan (x : List Glyph) : List Glyph :=
  if x = [Glyph.gA, Glyph.gB] then [Glyph.gA, Glyph.gA] else x

def mergeR : Reading Glyph := ⟨fun x y => mergeCan x = mergeCan y⟩

theorem faithful_rel {α : Type} (x y : List α) :
    (faithful : Reading α).rel x y ↔ x = y := Iff.rfl

theorem setR_rel {α : Type} (x y : List α) :
    (setR : Reading α).rel x y ↔ subL x y ∧ subL y x := Iff.rfl

theorem mergeR_rel (x y : List Glyph) :
    (mergeR : Reading Glyph).rel x y ↔ mergeCan x = mergeCan y := Iff.rfl

theorem faithful_reflR {α : Type} : (faithful : Reading α).reflR := fun _ => rfl

theorem faithful_symmR {α : Type} : (faithful : Reading α).symmR := fun _ _ h => h.symm

theorem faithful_transR {α : Type} : (faithful : Reading α).transR :=
  fun _ _ _ h1 h2 => h1.trans h2

theorem faithful_distinctive {α : Type} : (faithful : Reading α).distinctive :=
  fun a b h => singleInj a b h

theorem faithful_frameSeparating {α : Type} : (faithful : Reading α).frameSeparating :=
  fun _ hx h => hx h.symm

theorem faithful_multiplicityRespecting {α : Type} [DecidableEq α] :
    (faithful : Reading α).multiplicityRespecting := by
  intro g x y h
  rw [faithful_rel] at h
  rw [h]

theorem multisetR_reflR {α : Type} [DecidableEq α] : (multisetR : Reading α).reflR :=
  fun _ _ => rfl

theorem multisetR_symmR {α : Type} [DecidableEq α] : (multisetR : Reading α).symmR :=
  fun _ _ h g => (h g).symm

theorem multisetR_transR {α : Type} [DecidableEq α] : (multisetR : Reading α).transR :=
  fun _ _ _ h1 h2 g => (h1 g).trans (h2 g)

theorem multisetR_distinctive {α : Type} [DecidableEq α] :
    (multisetR : Reading α).distinctive := by
  intro a b h
  by_cases hba : b = a
  · exact hba.symm
  · have h1 : occOf a [a] = occOf a [b] := h a
    rw [occOf_single_self, occOf_single_of_ne hba] at h1
    exact absurd h1 (by omega)

theorem multisetR_frameSeparating {α : Type} [DecidableEq α] :
    (multisetR : Reading α).frameSeparating := by
  intro x hx h
  cases x with
  | nil => exact absurd rfl hx
  | cons a t =>
    have h1 : occOf a [] = occOf a (a :: t) := h a
    simp [occOf] at h1
    omega

theorem multisetR_multiplicityRespecting {α : Type} [DecidableEq α] :
    (multisetR : Reading α).multiplicityRespecting := fun g _ _ h => h g

theorem multisetR_relatesSwap :
    (multisetR : Reading Glyph).rel [Glyph.gA, Glyph.gB] [Glyph.gB, Glyph.gA] := by
  intro g
  cases g <;> decide

theorem setR_reflR {α : Type} : (setR : Reading α).reflR :=
  fun x => ⟨subL_refl x, subL_refl x⟩

theorem setR_symmR {α : Type} : (setR : Reading α).symmR := fun _ _ h => ⟨h.2, h.1⟩

theorem setR_transR {α : Type} : (setR : Reading α).transR :=
  fun _ _ _ h1 h2 => ⟨subL_trans h1.1 h2.1, subL_trans h2.2 h1.2⟩

theorem setR_distinctive {α : Type} : (setR : Reading α).distinctive := by
  intro a b h
  have h1 : a ∈ [b] := h.1 a (by simp)
  rw [List.mem_singleton] at h1
  exact h1

theorem setR_frameSeparating {α : Type} : (setR : Reading α).frameSeparating := by
  intro x hx h
  cases x with
  | nil => exact absurd rfl hx
  | cons a t =>
    exact absurd (h.2 a (by simp)) (by simp)

theorem setR_relatesRepeat (a : Glyph) : (setR : Reading Glyph).rel [a] [a, a] := by
  rw [setR_rel]
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · rw [List.mem_singleton] at hz
    subst hz
    simp
  · rw [List.mem_cons, List.mem_singleton] at hz
    rw [List.mem_singleton]
    exact hz.elim id id

theorem directedR_reflR {α : Type} : (directedR : Reading α).reflR := fun _ => Or.inl rfl

theorem directedR_transR {α : Type} : (directedR : Reading α).transR := by
  intro x y z hxy hyz
  have hxy' : x = y ∨ ∃ a : α, x = [] ∧ y = [a] := hxy
  have hyz' : y = z ∨ ∃ a : α, y = [] ∧ z = [a] := hyz
  cases hxy' with
  | inl h1 =>
    cases hyz' with
    | inl h2 => exact Or.inl (h1.trans h2)
    | inr h2 =>
      have ⟨b, hb⟩ := h2
      subst h1
      exact Or.inr ⟨b, hb.1, hb.2⟩
  | inr h1 =>
    have ⟨a, ha⟩ := h1
    cases hyz' with
    | inl h2 =>
      exact Or.inr ⟨a, ha.1, by rw [← h2]; exact ha.2⟩
    | inr h2 =>
      have ⟨b, hb⟩ := h2
      rw [ha.2] at hb
      exact absurd hb.1 (by simp)

theorem directedR_not_symmR {α : Type} (a : α) : ¬ (directedR : Reading α).symmR := by
  intro hS
  have h1 : (directedR : Reading α).rel [] [a] := Or.inr ⟨a, rfl, rfl⟩
  have h2 : (directedR : Reading α).rel [a] [] := hS h1
  have h2' : [a] = [] ∨ ∃ b : α, [a] = [] ∧ [] = [b] := h2
  cases h2' with
  | inl h => exact absurd h (by simp)
  | inr h =>
    have ⟨b, hb⟩ := h
    exact absurd hb.1 (by simp)

theorem nontransR_reflR {α : Type} : (nontransR : Reading α).reflR := fun _ => Or.inl rfl

theorem nontransR_symmR {α : Type} : (nontransR : Reading α).symmR := by
  intro x y h
  have h' : x = y ∨ (x = [] ∧ y ≠ []) ∨ (y = [] ∧ x ≠ []) := h
  cases h' with
  | inl h1 => exact Or.inl h1.symm
  | inr h1 =>
    cases h1 with
    | inl h2 => exact Or.inr (Or.inr h2)
    | inr h2 => exact Or.inr (Or.inl h2)

theorem nontransR_not_transR {α : Type} (a b : α) (hab : a ≠ b) :
    ¬ (nontransR : Reading α).transR := by
  intro hT
  have h1 : (nontransR : Reading α).rel [a] [] := Or.inr (Or.inr ⟨rfl, by simp⟩)
  have h2 : (nontransR : Reading α).rel [] [b] := Or.inr (Or.inl ⟨rfl, by simp⟩)
  have h3 : (nontransR : Reading α).rel [a] [b] := hT h1 h2
  have h3' : [a] = [b] ∨ ([a] = [] ∧ [b] ≠ []) ∨ ([b] = [] ∧ [a] ≠ []) := h3
  cases h3' with
  | inl h => exact absurd (singleInj a b h) hab
  | inr h =>
    cases h with
    | inl h4 => exact absurd h4.1 (by simp)
    | inr h4 => exact absurd h4.1 (by simp)

theorem bridgeCan_single_eq {α : Type} [DecidableEq α] (a : α) :
    bridgeCan a [a] = [] := by simp [bridgeCan]

theorem bridgeCan_eq_nil {α : Type} [DecidableEq α] {a c : α}
    (h : bridgeCan a [c] = []) : c = a := by
  rw [bridgeCan] at h
  split at h
  · next hcond => exact singleInj c a hcond
  · exact absurd h (by simp)

theorem bridgeR_reflR {α : Type} [DecidableEq α] (a : α) : (bridgeR a : Reading α).reflR :=
  fun _ => rfl

theorem bridgeR_symmR {α : Type} [DecidableEq α] (a : α) : (bridgeR a : Reading α).symmR :=
  fun _ _ h => h.symm

theorem bridgeR_transR {α : Type} [DecidableEq α] (a : α) : (bridgeR a : Reading α).transR :=
  fun _ _ _ h1 h2 => h1.trans h2

theorem bridgeR_distinctive {α : Type} [DecidableEq α] (a : α) :
    (bridgeR a : Reading α).distinctive := by
  intro b c h
  have h' : bridgeCan a [b] = bridgeCan a [c] := h
  by_cases hba : b = a
  · subst hba
    rw [bridgeCan_single_eq] at h'
    exact (bridgeCan_eq_nil h'.symm).symm
  · have hnb : ¬ ([b] = [a]) := fun h2 => hba (singleInj b a h2)
    have hb : bridgeCan a [b] = [b] := by
      rw [bridgeCan]
      simp [hnb]
    rw [hb] at h'
    by_cases hca : c = a
    · subst hca
      rw [bridgeCan_single_eq] at h'
      exact absurd h' (by simp)
    · have hnc : ¬ ([c] = [a]) := fun h2 => hca (singleInj c a h2)
      have hc : bridgeCan a [c] = [c] := by
        rw [bridgeCan]
        simp [hnc]
      rw [hc] at h'
      exact singleInj b c h'

theorem bridgeR_violatesFrameSeparation {α : Type} [DecidableEq α] (a : α) :
    (bridgeR a : Reading α).rel [] [a] := by
  simp [bridgeR, bridgeCan]

theorem mergeR_reflR : (mergeR : Reading Glyph).reflR := fun _ => rfl

theorem mergeR_symmR : (mergeR : Reading Glyph).symmR := fun _ _ h => h.symm

theorem mergeR_transR : (mergeR : Reading Glyph).transR := fun _ _ _ h1 h2 => h1.trans h2

theorem mergeCan_single (a : Glyph) : mergeCan [a] = [a] := by
  simp [mergeCan]

theorem mergeR_distinctive : (mergeR : Reading Glyph).distinctive := by
  intro a b h
  rw [mergeR_rel, mergeCan_single, mergeCan_single] at h
  exact singleInj a b h

theorem mergeCan_nil : mergeCan [] = [] := by simp [mergeCan]

theorem mergeCan_ne_nil {x : List Glyph} (hx : x ≠ []) : mergeCan x ≠ [] := by
  by_cases hxc : x = [Glyph.gA, Glyph.gB]
  · rw [hxc]
    decide
  · have hc : mergeCan x = x := by rw [mergeCan]; simp [hxc]
    rw [hc]
    exact hx

theorem mergeR_frameSeparating : (mergeR : Reading Glyph).frameSeparating := by
  intro x hx h
  rw [mergeR_rel, mergeCan_nil] at h
  exact absurd h.symm (mergeCan_ne_nil hx)

theorem mergeR_relates : (mergeR : Reading Glyph).rel [Glyph.gA, Glyph.gA] [Glyph.gA, Glyph.gB] := by
  rw [mergeR_rel]
  decide

theorem multisetR_not_relatesMixed :
    ¬ (multisetR : Reading Glyph).rel [Glyph.gA, Glyph.gA] [Glyph.gA, Glyph.gB] := by
  intro h
  have h1 := h Glyph.gB
  simp [occOf] at h1

theorem vacuous_negative_commitments {α : Type} [DecidableEq α] :
    (vacuous : Reading α).symmR ∧ (vacuous : Reading α).transR ∧
    (vacuous : Reading α).distinctive ∧ (vacuous : Reading α).frameSeparating ∧
    (vacuous : Reading α).multiplicityRespecting ∧
    (vacuous : Reading α).orderRespecting ∧ ¬ (vacuous : Reading α).reflR := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ h; exact h
  · intro _ _ _ h1 _; exact h1
  · intro a b h; exact h.elim
  · intro x hx h; exact h.elim
  · intro g x y h; exact h.elim
  · intro x y h; exact h.elim
  · intro hR
    exact (hR []).elim

-- Source: Distinction.lean
theorem minimalDistinction {α : Type} (R : Reading α) (hR : R.reflR)
    (hD : R.distinctive) (a b : α) :
    R.rel [a] [b] ↔ a = b :=
  ⟨hD a b, fun h => by subst h; exact hR _⟩

theorem faithfulUnique {α : Type} (R : Reading α) (hR : R.reflR)
    (hO : R.orderRespecting) (x y : List α) :
    R.rel x y ↔ x = y :=
  ⟨fun hrel => hO hrel, fun h => by subst h; exact hR _⟩

def MinimalDiscipline {α : Type} (R : Reading α) : Prop :=
  R.reflR ∧ R.symmR ∧ R.transR ∧ R.distinctive ∧ R.frameSeparating

def MultisetDiscipline {α : Type} [DecidableEq α] (R : Reading α) : Prop :=
  MinimalDiscipline R ∧ R.multiplicityRespecting

theorem faithful_minimalDiscipline {α : Type} :
    MinimalDiscipline (faithful : Reading α) :=
  ⟨faithful_reflR, faithful_symmR, faithful_transR, faithful_distinctive,
    faithful_frameSeparating⟩

theorem faithful_multisetDiscipline {α : Type} [DecidableEq α] :
    MultisetDiscipline (faithful : Reading α) :=
  ⟨faithful_minimalDiscipline, faithful_multiplicityRespecting⟩

theorem multisetR_minimalDiscipline :
    MinimalDiscipline (multisetR : Reading Glyph) :=
  ⟨multisetR_reflR, multisetR_symmR, multisetR_transR, multisetR_distinctive,
    multisetR_frameSeparating⟩

theorem multisetR_multisetDiscipline :
    MultisetDiscipline (multisetR : Reading Glyph) :=
  ⟨multisetR_minimalDiscipline, multisetR_multiplicityRespecting⟩

theorem setR_minimalDiscipline {α : Type} :
    MinimalDiscipline (setR : Reading α) :=
  ⟨setR_reflR, setR_symmR, setR_transR, setR_distinctive, setR_frameSeparating⟩

theorem equivalenceAloneDecidesNothing :
    (coarsest : Reading Glyph).reflR ∧ (coarsest : Reading Glyph).symmR ∧
    (coarsest : Reading Glyph).transR ∧ ¬ (coarsest : Reading Glyph).distinctive := by
  refine ⟨fun _ => trivial, ?_, ?_, ?_⟩
  · intro x y _; trivial
  · intro x y z _ _; trivial
  · intro hD
    exact absurd (hD Glyph.gA Glyph.gB trivial) (by decide)

theorem symmetryIsACommitment {α : Type} (a : α) :
    (directedR : Reading α).reflR ∧ (directedR : Reading α).transR ∧
    ¬ (directedR : Reading α).symmR :=
  ⟨directedR_reflR, directedR_transR, directedR_not_symmR a⟩

theorem transitivityIsACommitment {α : Type} (a b : α) (hab : a ≠ b) :
    (nontransR : Reading α).reflR ∧ (nontransR : Reading α).symmR ∧
    ¬ (nontransR : Reading α).transR :=
  ⟨nontransR_reflR, nontransR_symmR, nontransR_not_transR a b hab⟩

theorem faithful_not_singleDouble :
    ¬ (faithful : Reading Glyph).rel [Glyph.gA] [Glyph.gA, Glyph.gA] := by
  rw [faithful_rel]
  decide

theorem faithful_not_swap :
    ¬ (faithful : Reading Glyph).rel [Glyph.gA, Glyph.gB] [Glyph.gB, Glyph.gA] := by
  rw [faithful_rel]
  decide

theorem multiplicityUnderdetermined :
    ∃ R1 R2 : Reading Glyph,
      MinimalDiscipline R1 ∧ MinimalDiscipline R2 ∧
      ¬ R1.rel [Glyph.gA] [Glyph.gA, Glyph.gA] ∧
      R2.rel [Glyph.gA] [Glyph.gA, Glyph.gA] :=
  ⟨faithful, setR, faithful_minimalDiscipline, setR_minimalDiscipline,
    faithful_not_singleDouble, setR_relatesRepeat Glyph.gA⟩

theorem orderUnderdetermined :
    ∃ R1 R2 : Reading Glyph,
      MultisetDiscipline R1 ∧ MultisetDiscipline R2 ∧
      ¬ R1.rel [Glyph.gA, Glyph.gB] [Glyph.gB, Glyph.gA] ∧
      R2.rel [Glyph.gA, Glyph.gB] [Glyph.gB, Glyph.gA] :=
  ⟨faithful, multisetR, faithful_multisetDiscipline, multisetR_multisetDiscipline,
    faithful_not_swap, multisetR_relatesSwap⟩

theorem contentUnderdetermined :
    ∃ R1 R2 : Reading Glyph,
      MultisetDiscipline R1 ∧ MinimalDiscipline R2 ∧
      ¬ R1.rel [Glyph.gA, Glyph.gA] [Glyph.gA, Glyph.gB] ∧
      R2.rel [Glyph.gA, Glyph.gA] [Glyph.gA, Glyph.gB] :=
  ⟨multisetR, mergeR, multisetR_multisetDiscipline,
    ⟨mergeR_reflR, mergeR_symmR, mergeR_transR, mergeR_distinctive,
      mergeR_frameSeparating⟩,
    multisetR_not_relatesMixed, mergeR_relates⟩

theorem voidUnderdetermined :
    ∃ R1 R2 : Reading Glyph,
      (R1.reflR ∧ R1.symmR ∧ R1.transR ∧ R1.distinctive ∧ R1.frameSeparating) ∧
      (R2.reflR ∧ R2.symmR ∧ R2.transR ∧ R2.distinctive) ∧
      ¬ R1.rel [] [Glyph.gA] ∧ R2.rel [] [Glyph.gA] :=
  ⟨faithful, bridgeR Glyph.gA,
    faithful_minimalDiscipline,
    ⟨bridgeR_reflR Glyph.gA, bridgeR_symmR Glyph.gA, bridgeR_transR Glyph.gA,
      bridgeR_distinctive Glyph.gA⟩,
    faithful_frameSeparating [Glyph.gA] (by simp),
    bridgeR_violatesFrameSeparation Glyph.gA⟩

theorem presentationLosesDistinctness :
    (∀ x y : Expr, (faithful : Reading Glyph).rel x y → (setR : Reading Glyph).rel x y) ∧
    ¬ (faithful : Reading Glyph).rel [Glyph.gA] [Glyph.gA, Glyph.gA] ∧
    (setR : Reading Glyph).rel [Glyph.gA] [Glyph.gA, Glyph.gA] := by
  refine ⟨?_, faithful_not_singleDouble, setR_relatesRepeat Glyph.gA⟩
  intro x y h
  rw [faithful_rel] at h
  subst h
  exact setR_reflR x

theorem quotientCoherence {α : Type} (R : Reading α)
    (hS : R.symmR) (hT : R.transR) {x y : List α} (h : R.rel x y) (z : List α) :
    R.rel x z ↔ R.rel y z :=
  ⟨fun hxz => hT (hS h) hxz, fun hyz => hT h hyz⟩

theorem symmetryNeededForQuotients :
    ¬ ∀ R : Reading Glyph, R.reflR → R.transR →
      ∀ x y z : Expr, R.rel x y → (R.rel x z ↔ R.rel y z) := by
  intro H
  have hR : (directedR : Reading Glyph).reflR := directedR_reflR
  have h1 : (directedR : Reading Glyph).rel [] [Glyph.gA] := Or.inr ⟨Glyph.gA, rfl, rfl⟩
  have h2 : (directedR : Reading Glyph).rel [Glyph.gA] [] :=
    (H directedR hR directedR_transR [] [Glyph.gA] [] h1).mp (hR [])
  have h2' : [Glyph.gA] = [] ∨ ∃ a : Glyph, [Glyph.gA] = [] ∧ [] = [a] := h2
  cases h2' with
  | inl h => exact absurd h (by simp)
  | inr h =>
    have ⟨a, ha⟩ := h
    exact absurd ha.1 (by simp)

theorem transitivityNeededForQuotients :
    ¬ ∀ R : Reading Glyph, R.reflR → R.symmR →
      ∀ x y z : Expr, R.rel x y → (R.rel x z ↔ R.rel y z) := by
  intro H
  have hR : (nontransR : Reading Glyph).reflR := nontransR_reflR
  have hS : (nontransR : Reading Glyph).symmR := nontransR_symmR
  have hab : Glyph.gA ≠ Glyph.gB := by decide
  have h1 : (nontransR : Reading Glyph).rel [Glyph.gA] [] :=
    Or.inr (Or.inr ⟨rfl, by simp⟩)
  have h2 : (nontransR : Reading Glyph).rel [] [Glyph.gB] :=
    Or.inr (Or.inl ⟨rfl, by simp⟩)
  have h3 : (nontransR : Reading Glyph).rel [Glyph.gA] [Glyph.gB] :=
    (H nontransR hR hS [Glyph.gA] [] [Glyph.gB] h1).mpr h2
  have h3' : [Glyph.gA] = [Glyph.gB] ∨
    ([Glyph.gA] = [] ∧ [Glyph.gB] ≠ []) ∨ ([Glyph.gB] = [] ∧ [Glyph.gA] ≠ []) := h3
  cases h3' with
  | inl h => exact absurd (singleInj Glyph.gA Glyph.gB h) hab
  | inr h =>
    cases h with
    | inl h4 => exact absurd h4.1 (by simp)
    | inr h4 => exact absurd h4.1 (by simp)

-- Source: Counting(1).lean
def rep {α : Type} (a : α) : Nat → List α
  | 0 => []
  | n + 1 => a :: rep a n

theorem rep_inj {α : Type} (a : α) : ∀ (n m : Nat), rep a n = rep a m → n = m := by
  intro n
  induction n with
  | zero =>
    intro m h
    cases m with
    | zero => rfl
    | succ m' => exact absurd h.symm (by simp [rep])
  | succ n' ih =>
    intro m h
    cases m with
    | zero => exact absurd h (by simp [rep])
    | succ m' =>
      have hc : a :: rep a n' = a :: rep a m' := h
      injection hc with _ hl
      exact congrArg Nat.succ (ih m' hl)

theorem mem_rep {α : Type} (a : α) : ∀ (n : Nat) (z : α), z ∈ rep a n → z = a := by
  intro n
  induction n with
  | zero => intro z h; exact absurd h (by simp [rep])
  | succ n' ih =>
    intro z h
    rw [rep, List.mem_cons] at h
    cases h with
    | inl h => exact h
    | inr h => exact ih z h

theorem rep_mem_of_pos {α : Type} (a : α) : ∀ {n : Nat}, 1 ≤ n → a ∈ rep a n := by
  intro n hn
  cases n with
  | zero => exact absurd hn (by omega)
  | succ n' =>
    rw [rep, List.mem_cons]
    exact Or.inl rfl

theorem countingEmerges (n m : Nat) :
    (faithful : Reading Glyph).rel (rep Glyph.gA n) (rep Glyph.gA m) ↔ n = m := by
  rw [faithful_rel]
  exact ⟨rep_inj Glyph.gA n m, fun h => by subst h; rfl⟩

theorem countingDoesNotEmergeWithoutMultiplicity (n m : Nat) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (setR : Reading Glyph).rel (rep Glyph.gA n) (rep Glyph.gA m) := by
  rw [setR_rel]
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · have hza : z = Glyph.gA := mem_rep Glyph.gA n z hz
    subst hza
    exact rep_mem_of_pos Glyph.gA hm
  · have hza : z = Glyph.gA := mem_rep Glyph.gA m z hz
    subst hza
    exact rep_mem_of_pos Glyph.gA hn

theorem appendPresentsAddition (n m : Nat) :
    rep Glyph.gA (n + m) = rep Glyph.gA n ++ rep Glyph.gA m := by
  induction n with
  | zero => simp [rep]
  | succ n' ih =>
    have hkey : n' + 1 + m = (n' + m) + 1 := by omega
    rw [hkey, rep, rep, ih, List.cons_append]

-- Source: History(1).lean
inductive Requirement where
  | reqSame : Expr → Expr → Requirement
  | reqDiff : Expr → Expr → Requirement
  | reqAbsent : Expr → Requirement
  deriving DecidableEq

inductive Event where
  | evAdmit : Expr → Event
  | evWithdraw : Expr → Event
  | evCompare : Expr → Expr → Event
  | evSame : Expr → Expr → Event
  | evRequire : Requirement → Event
  | evObstruct : Requirement → Event
  deriving DecidableEq

abbrev History := List Event

def admitsOnly : History → Prop
  | [] => True
  | e :: t => (∃ y, e = Event.evAdmit y) ∧ admitsOnly t

def stepA (x : Expr) (b : Bool) (e : Event) : Bool :=
  match e with
  | Event.evAdmit y => if y = x then true else b
  | Event.evWithdraw y => if y = x then false else b
  | _ => b

def foldE {β : Type} (f : β → Event → β) (b : β) : History → β
  | [] => b
  | e :: t => foldE f (f b e) t

def avail (h : History) (x : Expr) : Bool := foldE (stepA x) false h

def anyEv (p : Event → Bool) : History → Bool
  | [] => false
  | e :: t => p e || anyEv p t

def isAdmitOf (x : Expr) (e : Event) : Bool :=
  match e with
  | Event.evAdmit y => decide (y = x)
  | _ => false

def isWithdrawOf (x : Expr) (e : Event) : Bool :=
  match e with
  | Event.evWithdraw y => decide (y = x)
  | _ => false

def availP2 (h : History) (x : Expr) : Bool :=
  avail h x && !anyEv (isWithdrawOf x) h

theorem foldE_append {β : Type} (f : β → Event → β) : ∀ (b : β) (h es : History),
    foldE f b (h ++ es) = foldE f (foldE f b h) es := by
  intro b h
  induction h generalizing b with
  | nil => intro es; rfl
  | cons e t ih =>
    intro es
    rw [List.cons_append, foldE, foldE, ih]

theorem foldE_single {β : Type} (f : β → Event → β) (b : β) (e : Event) :
    foldE f b [e] = f b e := rfl

theorem avail_step (h : History) (x : Expr) (e : Event) :
    avail (h ++ [e]) x = stepA x (avail h x) e := by
  simp only [avail, foldE_append, foldE_single]

theorem stepA_admit_true (x y : Expr) {b : Bool} (hb : b = true) :
    stepA x b (Event.evAdmit y) = true := by
  by_cases hxy : y = x
  · subst hxy
    simp [stepA]
  · simp [stepA, hb, hxy]

theorem avail_admit (h : History) (x : Expr) :
    avail (h ++ [Event.evAdmit x]) x = true := by
  rw [avail_step]
  simp [stepA]

theorem avail_withdraw (h : History) (x : Expr) :
    avail (h ++ [Event.evWithdraw x]) x = false := by
  rw [avail_step]
  simp [stepA]

theorem avail_stays_after_admit (h : History) (x y : Expr) (hb : avail h x = true) :
    avail (h ++ [Event.evAdmit y]) x = true := by
  rw [avail_step]
  exact stepA_admit_true x y hb

theorem avail_admitsOnly (x : Expr) : ∀ (h es : History), admitsOnly es →
    avail h x = true → avail (h ++ es) x = true := by
  intro h es
  induction es generalizing h with
  | nil => intro _ hb; rw [List.append_nil]; exact hb
  | cons e t ih =>
    intro hes hb
    have ⟨⟨y, hy⟩, ht⟩ := hes
    subst hy
    have key : h ++ (Event.evAdmit y :: t) = (h ++ [Event.evAdmit y]) ++ t := by simp
    rw [key]
    exact ih (h ++ [Event.evAdmit y]) ht (avail_stays_after_admit h x y hb)

theorem avail_admitTail (x : Expr) (h : History) : ∀ (rest : History), admitsOnly rest →
    avail (h ++ (Event.evAdmit x :: rest)) x = true := by
  intro rest
  induction rest generalizing h with
  | nil => intro _; exact avail_admit h x
  | cons e t ih =>
    intro ht
    have ⟨⟨y, hy⟩, ht'⟩ := ht
    subst hy
    have key : h ++ (Event.evAdmit x :: Event.evAdmit y :: t)
        = (h ++ [Event.evAdmit x]) ++ (Event.evAdmit y :: t) := by simp
    rw [key]
    exact avail_admitsOnly x (h ++ [Event.evAdmit x]) (Event.evAdmit y :: t)
      (⟨⟨y, rfl⟩, ht'⟩) (avail_admit h x)

theorem avail_admitLast (x y : Expr) (h : History) :
    avail (h ++ [Event.evAdmit y, Event.evAdmit x]) x = true := by
  have key : h ++ [Event.evAdmit y, Event.evAdmit x]
      = (h ++ [Event.evAdmit y]) ++ [Event.evAdmit x] := by simp
  rw [key, avail_step]
  simp [stepA]

theorem admissionSource (h : History) (x : Expr) :
    avail h x = true → anyEv (isAdmitOf x) h = true := by
  have key : ∀ (h : History) (b : Bool), foldE (stepA x) b h = true →
      b = true ∨ anyEv (isAdmitOf x) h = true := by
    intro h
    induction h with
    | nil => intro b hb; exact Or.inl hb
    | cons e t ih =>
      intro b hb
      cases e with
      | evAdmit y =>
        by_cases hxy : y = x
        · subst hxy
          refine Or.inr ?_
          simp [anyEv, isAdmitOf]
        · have hstep : stepA x b (Event.evAdmit y) = b := by simp [stepA, hxy]
          rw [foldE, hstep] at hb
          have hany : anyEv (isAdmitOf x) (Event.evAdmit y :: t)
              = anyEv (isAdmitOf x) t := by
            rw [anyEv, isAdmitOf]
            simp [hxy]
          rw [hany]
          exact ih b hb
      | evWithdraw y =>
        by_cases hxy : y = x
        · have hstep : stepA x b (Event.evWithdraw y) = false := by
            rw [hxy]
            simp [stepA]
          rw [foldE, hstep] at hb
          cases ih false hb with
          | inl hcon => exact absurd hcon (by decide)
          | inr hann => exact Or.inr hann
        · have hstep : stepA x b (Event.evWithdraw y) = b := by simp [stepA, hxy]
          rw [foldE, hstep] at hb
          exact ih b hb
      | evCompare u v => exact ih b hb
      | evSame u v => exact ih b hb
      | evRequire r => exact ih b hb
      | evObstruct r => exact ih b hb
  intro ha
  cases key h false ha with
  | inl hcon => exact absurd hcon (by decide)
  | inr hann => exact hann

theorem sharedWithdrawalLaw (h : History) (x : Expr) :
    avail (h ++ [Event.evWithdraw x]) x = false ∧
    ¬ (availP2 (h ++ [Event.evWithdraw x]) x = true) := by
  refine ⟨avail_withdraw h x, ?_⟩
  intro hcon
  unfold availP2 at hcon
  rw [avail_withdraw h x] at hcon
  simp at hcon

theorem policyUnderdetermined :
    avail [Event.evAdmit [], Event.evWithdraw [], Event.evAdmit []] [] = true ∧
    availP2 [Event.evAdmit [], Event.evWithdraw [], Event.evAdmit []] [] = false := by
  constructor
  · decide
  · decide

-- Source: Obstruction(2).lean
def Satisfied (R : Reading Glyph) (h : History) : Requirement → Prop
  | .reqSame x y => avail h x = true ∧ avail h y = true ∧ R.rel x y
  | .reqDiff x y => avail h x = true ∧ avail h y = true ∧ ¬ R.rel x y
  | .reqAbsent x => avail h x = false

def SatisfiableFrom (R : Reading Glyph) (h : History) (r : Requirement) : Prop :=
  ∃ es : History, Satisfied R (h ++ es) r

def Satisfiable (R : Reading Glyph) (r : Requirement) : Prop :=
  SatisfiableFrom R [] r

def ObstructedAt (R : Reading Glyph) (h : History) (r : Requirement) : Prop :=
  ¬ SatisfiableFrom R h r

def AbsObstructed (R : Reading Glyph) (r : Requirement) : Prop :=
  ObstructedAt R [] r

theorem satFrom_reqSame (R : Reading Glyph) (h : History) (x y : Expr) :
    SatisfiableFrom R h (.reqSame x y) ↔ R.rel x y := by
  constructor
  · intro hh
    have ⟨es, hs⟩ := hh
    exact hs.2.2
  · intro hrel
    exact ⟨[Event.evAdmit x, Event.evAdmit y],
      avail_admitTail x h [Event.evAdmit y] ⟨⟨y, rfl⟩, trivial⟩,
      avail_admitLast y x h, hrel⟩

theorem satFrom_reqDiff (R : Reading Glyph) (h : History) (x y : Expr) :
    SatisfiableFrom R h (.reqDiff x y) ↔ ¬ R.rel x y := by
  constructor
  · intro hh
    have ⟨es, hs⟩ := hh
    exact hs.2.2
  · intro hnrel
    exact ⟨[Event.evAdmit x, Event.evAdmit y],
      avail_admitTail x h [Event.evAdmit y] ⟨⟨y, rfl⟩, trivial⟩,
      avail_admitLast y x h, hnrel⟩

theorem satFrom_reqAbsent (R : Reading Glyph) (h : History) (x : Expr) :
    SatisfiableFrom R h (.reqAbsent x) :=
  ⟨[Event.evWithdraw x], avail_withdraw h x⟩

theorem selfDiffNeverSatisfiable (R : Reading Glyph) (hR : R.reflR) (x : Expr) :
    ¬ SatisfiableFrom R h (.reqDiff x x) := by
  intro ⟨es, hs⟩
  exact hs.2.2 (hR x)

theorem noWitnessIsNotANegativeWitness (R : Reading Glyph) :
    ¬ Satisfied R [] (.reqSame [] []) ∧ ¬ Satisfied R [] (.reqDiff [] []) := by
  constructor
  · intro ⟨h1, h2, _⟩
    exact absurd h1 (by decide)
  · intro ⟨h1, h2, _⟩
    exact absurd h1 (by decide)

theorem localNotGlobal (R : Reading Glyph) (hR : R.reflR) :
    Satisfiable R (.reqSame [Glyph.gA] [Glyph.gA]) ∧
    Satisfiable R (.reqAbsent [Glyph.gA]) ∧
    ¬ ∃ h : History, Satisfied R h (.reqSame [Glyph.gA] [Glyph.gA]) ∧
      Satisfied R h (.reqAbsent [Glyph.gA]) := by
  refine ⟨(satFrom_reqSame R [] [Glyph.gA] [Glyph.gA]).mpr (hR [Glyph.gA]),
    ⟨[], rfl⟩, ?_⟩
  intro ⟨h, hs1, hs2⟩
  have h1 : avail h [Glyph.gA] = true := hs1.1
  have h2 : avail h [Glyph.gA] = false := hs2
  rw [h2] at h1
  exact absurd h1 (by decide)

def MonotoneReq (R : Reading Glyph) (r : Requirement) : Prop :=
  ∀ (h es : History), admitsOnly es → Satisfied R h r → Satisfied R (h ++ es) r

theorem reqSameMonotone (R : Reading Glyph) (x y : Expr) :
    MonotoneReq R (.reqSame x y) := by
  intro h es hes hs
  exact ⟨avail_admitsOnly x h es hes hs.1,
    avail_admitsOnly y h es hes hs.2.1, hs.2.2⟩

theorem reqDiffMonotone (R : Reading Glyph) (x y : Expr) :
    MonotoneReq R (.reqDiff x y) := by
  intro h es hes hs
  exact ⟨avail_admitsOnly x h es hes hs.1,
    avail_admitsOnly y h es hes hs.2.1, hs.2.2⟩

theorem reqAbsentAntimonotone :
    ¬ ∀ R : Reading Glyph, MonotoneReq R (.reqAbsent [Glyph.gA]) := by
  intro H
  have h0 : Satisfied (faithful : Reading Glyph) [] (.reqAbsent [Glyph.gA]) := rfl
  have h1 := H (faithful : Reading Glyph) [] [Event.evAdmit [Glyph.gA]]
    ⟨⟨[Glyph.gA], rfl⟩, trivial⟩ h0
  have htrue : avail ([] ++ [Event.evAdmit [Glyph.gA]]) [Glyph.gA] = true :=
    avail_admit [] [Glyph.gA]
  have h2 : avail ([] ++ [Event.evAdmit [Glyph.gA]]) [Glyph.gA] = false := h1
  rw [htrue] at h2
  exact absurd h2 (by decide)

theorem reqSameCompose (R : Reading Glyph) (x1 y1 x2 y2 : Expr)
    (hrel1 : R.rel x1 y1) (hrel2 : R.rel x2 y2) :
    ∃ h : History, Satisfied R h (.reqSame x1 y1) ∧ Satisfied R h (.reqSame x2 y2) :=
  ⟨[Event.evAdmit x1, Event.evAdmit y1, Event.evAdmit x2, Event.evAdmit y2],
    ⟨avail_admitTail x1 [] [Event.evAdmit y1, Event.evAdmit x2, Event.evAdmit y2]
        (⟨⟨y1, rfl⟩, ⟨⟨x2, rfl⟩, ⟨⟨y2, rfl⟩, trivial⟩⟩⟩),
      avail_admitTail y1 [Event.evAdmit x1] [Event.evAdmit x2, Event.evAdmit y2]
        (⟨⟨x2, rfl⟩, ⟨⟨y2, rfl⟩, trivial⟩⟩),
      hrel1⟩,
    ⟨avail_admitTail x2 [Event.evAdmit x1, Event.evAdmit y1] [Event.evAdmit y2]
        (⟨⟨y2, rfl⟩, trivial⟩),
      avail_admitLast y2 x2 [Event.evAdmit x1, Event.evAdmit y1],
      hrel2⟩⟩

theorem obstructionRequiresDisciplineChange :
    AbsObstructed (faithful : Reading Glyph) (.reqSame [Glyph.gA] [Glyph.gA, Glyph.gA]) ∧
    Satisfiable (setR : Reading Glyph) (.reqSame [Glyph.gA] [Glyph.gA, Glyph.gA]) := by
  constructor
  · intro ⟨es, hs⟩
    exact faithful_not_singleDouble hs.2.2
  · exact (satFrom_reqSame setR [] [Glyph.gA] [Glyph.gA, Glyph.gA]).mpr
      (setR_relatesRepeat Glyph.gA)

theorem obstructionRemovableByPermittedOperation :
    ¬ Satisfied (faithful : Reading Glyph) [Event.evAdmit [Glyph.gA]] (.reqAbsent [Glyph.gA]) ∧
    SatisfiableFrom (faithful : Reading Glyph) [Event.evAdmit [Glyph.gA]]
      (.reqAbsent [Glyph.gA]) := by
  constructor
  · intro hs
    have h1 : avail [Event.evAdmit [Glyph.gA]] [Glyph.gA] = false := hs
    exact absurd h1 (by decide)
  · exact satFrom_reqAbsent _ _ _

-- Source: Continuation(1).lean
def evCertified (R : Reading Glyph) (h : History) : Event → Prop
  | .evSame x y => avail h x = true ∧ avail h y = true ∧ R.rel x y
  | .evObstruct r => Event.evRequire r ∈ h ∧ ObstructedAt R h r
  | _ => True

def coherent (R : Reading Glyph) (h : History) : Prop :=
  ∀ e ∈ h, evCertified R h e

theorem satFrom_extend (R : Reading Glyph) (h : History) (e : Event) (r : Requirement)
    (hS : SatisfiableFrom R (h ++ [e]) r) : SatisfiableFrom R h r := by
  have ⟨es, hs⟩ := hS
  refine ⟨[e] ++ es, ?_⟩
  rw [← List.append_assoc]
  exact hs

theorem admissionPreservesCoherence (R : Reading Glyph) (h : History) (x : Expr) :
    coherent R h → coherent R (h ++ [Event.evAdmit x]) := by
  intro hc
  intro e he
  rw [List.mem_append] at he
  cases he with
  | inl he =>
    have hcert := hc e he
    cases e with
    | evAdmit y => trivial
    | evWithdraw y => trivial
    | evCompare u v => trivial
    | evSame u v =>
      exact ⟨avail_stays_after_admit h u x hcert.1,
        avail_stays_after_admit h v x hcert.2.1, hcert.2.2⟩
    | evRequire r => trivial
    | evObstruct r =>
      refine ⟨List.mem_append.mpr (Or.inl hcert.1), ?_⟩
      intro hS
      exact hcert.2 (satFrom_extend R h (Event.evAdmit x) r hS)
  | inr he =>
    rw [List.mem_singleton] at he
    subst he
    trivial

theorem withdrawalBreaksCoherence (R : Reading Glyph) (hR : R.reflR) :
    coherent R [Event.evAdmit [Glyph.gA], Event.evSame [Glyph.gA] [Glyph.gA]] ∧
    ¬ coherent R ([Event.evAdmit [Glyph.gA], Event.evSame [Glyph.gA] [Glyph.gA]] ++
      [Event.evWithdraw [Glyph.gA]]) := by
  constructor
  · intro e he
    rw [List.mem_cons] at he
    cases he with
    | inl he =>
      subst he
      trivial
    | inr he =>
      rw [List.mem_singleton] at he
      subst he
      exact ⟨by decide, by decide, hR [Glyph.gA]⟩
  · intro hc
    have hcert := hc (Event.evSame [Glyph.gA] [Glyph.gA]) (by simp)
    have h1 : avail ([Event.evAdmit [Glyph.gA], Event.evSame [Glyph.gA] [Glyph.gA]] ++
        [Event.evWithdraw [Glyph.gA]]) [Glyph.gA] = false :=
      avail_withdraw _ _
    have h2 : avail ([Event.evAdmit [Glyph.gA], Event.evSame [Glyph.gA] [Glyph.gA]] ++
        [Event.evWithdraw [Glyph.gA]]) [Glyph.gA] = true := hcert.1
    rw [h1] at h2
    exact absurd h2 (by decide)

def witnessedDistinct (R : Reading Glyph) (h : History) (x y : Expr) : Prop :=
  avail h x = true ∧ avail h y = true ∧ Event.evCompare x y ∈ h ∧ ¬ R.rel x y

theorem witnessedDistinctStableUnderAdmission (R : Reading Glyph) (h : History)
    (x y z : Expr) (hw : witnessedDistinct R h x y) :
    witnessedDistinct R (h ++ [Event.evAdmit z]) x y :=
  ⟨avail_stays_after_admit h x z hw.1, avail_stays_after_admit h y z hw.2.1,
    List.mem_append.mpr (Or.inl hw.2.2.1), hw.2.2.2⟩

theorem witnessedDistinctDestroyedByWithdrawal :
    ∃ (h : History) (x y : Expr), witnessedDistinct (faithful : Reading Glyph) h x y ∧
      ¬ witnessedDistinct (faithful : Reading Glyph) (h ++ [Event.evWithdraw x]) x y := by
  refine ⟨[Event.evAdmit [Glyph.gA], Event.evAdmit [Glyph.gA, Glyph.gA],
    Event.evCompare [Glyph.gA] [Glyph.gA, Glyph.gA]], [Glyph.gA], [Glyph.gA, Glyph.gA], ?_, ?_⟩
  · exact ⟨by decide, by decide, by simp, faithful_not_singleDouble⟩
  · intro hw
    have h1 : avail ([Event.evAdmit [Glyph.gA], Event.evAdmit [Glyph.gA, Glyph.gA],
        Event.evCompare [Glyph.gA] [Glyph.gA, Glyph.gA]] ++ [Event.evWithdraw [Glyph.gA]])
        [Glyph.gA] = true := hw.1
    rw [avail_withdraw _ _] at h1
    exact absurd h1 (by decide)

theorem continuationUndirected (R : Reading Glyph) :
    coherent R [] ∧ coherent R [Event.evAdmit [Glyph.gA]] ∧
    coherent R [Event.evAdmit [Glyph.gB]] ∧
    avail [Event.evAdmit [Glyph.gA]] [Glyph.gA] = true ∧
    avail [Event.evAdmit [Glyph.gB]] [Glyph.gA] = false := by
  refine ⟨?_, ?_, ?_, by decide, by decide⟩
  · intro e he
    simp at he
  · intro e he
    rw [List.mem_singleton] at he
    subst he
    trivial
  · intro e he
    rw [List.mem_singleton] at he
    subst he
    trivial

def quiescent (R : Reading Glyph) (h : History) : Prop :=
  coherent R h ∧ ∀ r, Event.evRequire r ∈ h → Satisfied R h r

theorem terminationPossible (R : Reading Glyph) (hR : R.reflR) :
    quiescent R [Event.evAdmit [Glyph.gA], Event.evRequire (.reqSame [Glyph.gA] [Glyph.gA])] := by
  constructor
  · intro e he
    rw [List.mem_cons] at he
    cases he with
    | inl he =>
      subst he
      trivial
    | inr he =>
      rw [List.mem_singleton] at he
      subst he
      trivial
  · intro r hr
    rw [List.mem_cons] at hr
    cases hr with
    | inl hr => exact absurd hr (by simp)
    | inr hr =>
      rw [List.mem_singleton] at hr
      injection hr with hr'
      subst hr'
      exact ⟨by decide, by decide, hR [Glyph.gA]⟩

theorem quiescencePreservedUnderAbsenceFreeAdmission (R : Reading Glyph) (h : History)
    (x : Expr) (hq : quiescent R h)
    (hnoAbsent : ∀ r, Event.evRequire r ∈ h →
      ∃ u v : Expr, r = .reqSame u v ∨ r = .reqDiff u v) :
    quiescent R (h ++ [Event.evAdmit x]) := by
  refine ⟨admissionPreservesCoherence R h x hq.1, ?_⟩
  intro r hr
  rw [List.mem_append] at hr
  cases hr with
  | inl hr =>
    have ⟨u, v, hrv⟩ := hnoAbsent r hr
    have hsat := hq.2 r hr
    cases hrv with
    | inl hrv =>
      subst hrv
      exact ⟨avail_stays_after_admit h u x hsat.1,
        avail_stays_after_admit h v x hsat.2.1, hsat.2.2⟩
    | inr hrv =>
      subst hrv
      exact ⟨avail_stays_after_admit h u x hsat.1,
        avail_stays_after_admit h v x hsat.2.1, hsat.2.2⟩
  | inr hr =>
    rw [List.mem_singleton] at hr
    exact absurd hr (by simp)

theorem admissionBreaksAbsentQuiescence (R : Reading Glyph) :
    quiescent R [Event.evRequire (.reqAbsent [Glyph.gA])] ∧
    ¬ quiescent R ([Event.evRequire (.reqAbsent [Glyph.gA])] ++
      [Event.evAdmit [Glyph.gA]]) := by
  constructor
  · refine ⟨?_, ?_⟩
    · intro e he
      rw [List.mem_singleton] at he
      subst he
      trivial
    · intro r hr
      rw [List.mem_singleton] at hr
      injection hr with hr'
      subst hr'
      rfl
  · intro hq
    have hsat := hq.2 (Requirement.reqAbsent [Glyph.gA]) (by simp)
    have h1 : avail ([Event.evRequire (.reqAbsent [Glyph.gA])] ++
        [Event.evAdmit [Glyph.gA]]) [Glyph.gA] = false := hsat
    have h2 : avail ([Event.evRequire (.reqAbsent [Glyph.gA])] ++
        [Event.evAdmit [Glyph.gA]]) [Glyph.gA] = true := avail_admit _ _
    rw [h1] at h2
    exact absurd h2 (by decide)

-- Source: MSS.lean
def glyphAdmitted (h : History) (g : Glyph) : Bool := avail h [g]

def glyphCount (h : History) : Nat :=
  (if glyphAdmitted h Glyph.gA then 1 else 0) + (if glyphAdmitted h Glyph.gB then 1 else 0)

def retains (h h' : History) : Prop :=
  ∀ g, glyphAdmitted h g = true → glyphAdmitted h' g = true

theorem boolSplit (b b' : Bool) (hb : b = true → b' = true) :
    (if b' then 1 else 0) = (if b then 1 else 0) + (if b' && !b then 1 else 0) := by
  cases b with
  | true =>
    cases b' with
    | true => rfl
    | false => exact absurd (hb rfl) (by simp)
  | false =>
    cases b' with
    | true => rfl
    | false => rfl

theorem additiveAccountingLaw (h h' : History) (hr : retains h h') :
    ∃ k : Nat, glyphCount h' = glyphCount h + k :=
  ⟨(if glyphAdmitted h' Glyph.gA && !glyphAdmitted h Glyph.gA then 1 else 0) +
    (if glyphAdmitted h' Glyph.gB && !glyphAdmitted h Glyph.gB then 1 else 0),
   by
    have e1 := boolSplit (glyphAdmitted h Glyph.gA) (glyphAdmitted h' Glyph.gA) (hr Glyph.gA)
    have e2 := boolSplit (glyphAdmitted h Glyph.gB) (glyphAdmitted h' Glyph.gB) (hr Glyph.gB)
    simp only [glyphCount]
    omega⟩

theorem additiveLawFailsWithoutRetention :
    glyphCount [Event.evAdmit [Glyph.gA]] = 1 ∧
    glyphCount ([Event.evAdmit [Glyph.gA]] ++ [Event.evWithdraw [Glyph.gA]]) = 0 := by
  constructor
  · decide
  · decide

theorem S_not_monotone :
    ∃ h h' : History, (∃ es, h' = h ++ es) ∧ glyphCount h' < glyphCount h := by
  refine ⟨[Event.evAdmit [Glyph.gA]],
    [Event.evAdmit [Glyph.gA]] ++ [Event.evWithdraw [Glyph.gA]],
    ⟨[Event.evWithdraw [Glyph.gA]], rfl⟩, ?_⟩
  rw [additiveLawFailsWithoutRetention.1, additiveLawFailsWithoutRetention.2]
  omega

theorem glyphCountIsNotPower :
    (∀ n m : Nat, n ≠ m → ¬ (faithful : Reading Glyph).rel (rep Glyph.gA n) (rep Glyph.gA m)) ∧
    (∀ n m : Nat, 1 ≤ n → 1 ≤ m → (setR : Reading Glyph).rel (rep Glyph.gA n) (rep Glyph.gA m)) :=
  ⟨fun n m hnm hrel => hnm ((countingEmerges n m).mp hrel),
   countingDoesNotEmergeWithoutMultiplicity⟩

structure MSS where
  reading : Reading Glyph
  history : History
  certifies : coherent reading history

-- Source: Extension(1).lean
theorem twoGlyphsBoundDistinctSingles (R : Reading Glyph) (hR : R.reflR) :
    ∀ a b c : Glyph, ¬ (¬ R.rel [a] [b] ∧ ¬ R.rel [b] [c] ∧ ¬ R.rel [a] [c]) := by
  intro a b c h
  have ⟨h1, h2, h3⟩ := h
  cases a with
  | gA =>
    cases b with
    | gA => exact h1 (hR [Glyph.gA])
    | gB =>
      cases c with
      | gA => exact h3 (hR [Glyph.gA])
      | gB => exact h2 (hR [Glyph.gB])
  | gB =>
    cases b with
    | gA =>
      cases c with
      | gA => exact h2 (hR [Glyph.gA])
      | gB => exact h3 (hR [Glyph.gB])
    | gB =>
      cases c with
      | gA => exact h1 (hR [Glyph.gB])
      | gB => exact h1 (hR [Glyph.gB])

inductive Glyph3 where
  | t1 : Glyph3
  | t2 : Glyph3
  | t3 : Glyph3
  deriving DecidableEq

theorem faithful3_reflR : (faithful : Reading Glyph3).reflR := fun _ => rfl

theorem threeGlyphsAttainDistinctSingles :
    ∃ R : Reading Glyph3, R.reflR ∧ ∃ a b c : Glyph3,
      ¬ R.rel [a] [b] ∧ ¬ R.rel [b] [c] ∧ ¬ R.rel [a] [c] := by
  refine ⟨faithful, faithful3_reflR, Glyph3.t1, Glyph3.t2, Glyph3.t3, ?_, ?_, ?_⟩
  · rw [faithful_rel]; decide
  · rw [faithful_rel]; decide
  · rw [faithful_rel]; decide

theorem oneGlyphCannotMix : ¬ ∃ a b : Unit, a ≠ b := by
  intro ⟨a, b, hab⟩
  exact hab rfl

theorem twoGlyphsPresentMixedFrame :
    (faithful : Reading Glyph).reflR ∧
    ¬ (faithful : Reading Glyph).rel [Glyph.gA, Glyph.gB] [Glyph.gA] ∧
    ¬ (faithful : Reading Glyph).rel [Glyph.gA, Glyph.gB] [Glyph.gB] := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · rw [faithful_rel]; decide
  · rw [faithful_rel]; decide

end Woland

/-! ## Genesis: source-inspected conditional models -/

namespace Genesis

-- Source: Core(5).lean
inductive Glyph where
  | a : Glyph
  | b : Glyph
  deriving DecidableEq, Repr

abbrev Word := List Glyph

def origin : Word := []

-- Source: Admission(1).lean
structure AdmissionState where
  current : List Nat
  history : List Nat
  prohibited : List Nat

def available (s : AdmissionState) (x : Nat) : Prop := x ∈ s.current

def withdrawn (s : AdmissionState) (x : Nat) : Prop :=
  x ∈ s.history ∧ x ∉ s.current

def neverAdmitted (s : AdmissionState) (x : Nat) : Prop :=
  x ∉ s.history ∧ x ∉ s.current ∧ x ∉ s.prohibited

def sampleState : AdmissionState :=
  { current := [1], history := [0, 1], prohibited := [2] }

theorem sample_withdrawn : withdrawn sampleState 0 := by
  simp [withdrawn, sampleState]

theorem sample_never : neverAdmitted sampleState 3 := by
  simp [neverAdmitted, sampleState]

theorem availability_alone_loses_history :
    ¬ available sampleState 0 ∧ ¬ available sampleState 3 ∧
    withdrawn sampleState 0 ∧ neverAdmitted sampleState 3 := by
  refine ⟨?_, ?_, sample_withdrawn, sample_never⟩
  · simp [available, sampleState]
  · simp [available, sampleState]

structure Dependency where
  requires : Nat → List Nat

def root (D : Dependency) (x : Nat) : Prop := D.requires x = []

def sampleDependency : Dependency :=
  { requires := fun n => if n = 1 then [0] else [] }

inductive SupportedWithout (D : Dependency) (W : List Nat) : Nat → Prop where
  | base (x : Nat) (hroot : root D x) (hnot : x ∉ W) :
      SupportedWithout D W x
  | step (x : Nat) (hnot : x ∉ W)
      (h : ∀ y ∈ D.requires x, SupportedWithout D W y) :
      SupportedWithout D W x

def withdrawnSet : List Nat := [0]

theorem zero_not_supported_after_withdrawal :
    ¬ SupportedWithout sampleDependency withdrawnSet 0 := by
  intro h
  cases h with
  | base x hroot hnot => simp [withdrawnSet] at hnot
  | step x hnot hdeps => simp [withdrawnSet] at hnot

theorem one_not_supported_after_withdrawal :
    ¬ SupportedWithout sampleDependency withdrawnSet 1 := by
  intro h
  cases h with
  | base x hroot hnot =>
      simp [root, sampleDependency] at hroot
  | step x hnot hdeps =>
      have h0 : SupportedWithout sampleDependency withdrawnSet 0 := by
        apply hdeps
        simp [sampleDependency]
      exact zero_not_supported_after_withdrawal h0

theorem two_survives_withdrawal :
    SupportedWithout sampleDependency withdrawnSet 2 := by
  apply SupportedWithout.base
  · simp [root, sampleDependency]
  · simp [withdrawnSet]

theorem dependent_lost_independent_survives :
    ¬ SupportedWithout sampleDependency withdrawnSet 1 ∧
    SupportedWithout sampleDependency withdrawnSet 2 :=
  ⟨one_not_supported_after_withdrawal, two_survives_withdrawal⟩

-- Source: Comparison(1).lean
inductive CResult where
  | same : CResult
  | different : CResult
  | unavailable : CResult
  deriving DecidableEq, Repr

def S (r : CResult) : Prop := r = CResult.same

def Compared (r : CResult) : Prop := r ≠ CResult.unavailable

def absentCompare (_x _y : Bool) : CResult := CResult.unavailable

theorem absent_has_no_decision :
    ¬ S (absentCompare false true) ∧
    ¬ (absentCompare false true = CResult.different) ∧
    ¬ Compared (absentCompare false true) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [S, Compared, absentCompare]

-- Source: Distinction(1).lean
structure WitnessedDistinction where
  Carrier : Type
  rel : Carrier → Carrier → Prop
  left : Carrier
  right : Carrier
  forward : rel left right
  reverse_fails : ¬ rel right left

theorem witnessed_distinction_endpoints_distinct
    (D : WitnessedDistinction) : D.left ≠ D.right := by
  intro h
  apply D.reverse_fails
  have hf : D.rel D.right D.right := by
    simpa [h] using D.forward
  rw [h]
  exact hf

-- Source: Renewal.lean
inductive StationaryState where
  | quiet : StationaryState
  deriving DecidableEq, Repr

def stationaryStep : StationaryState → StationaryState
  | StationaryState.quiet => StationaryState.quiet

theorem stationary_every_state_fixed (s : StationaryState) :
    stationaryStep s = s := by
  cases s
  rfl

def toggleStep : Bool → Bool
  | true => false
  | false => true

theorem toggle_involutive (b : Bool) : toggleStep (toggleStep b) = b := by
  cases b <;> rfl

theorem toggle_has_nonfixed_state : toggleStep true ≠ true := by
  decide

theorem toggle_period_two :
    toggleStep (toggleStep true) = true ∧ toggleStep true ≠ true :=
  ⟨toggle_involutive true, toggle_has_nonfixed_state⟩

def haltStep : Option Bool → Option Bool
  | some _ => none
  | none => none

theorem halt_reaches_none (s : Option Bool) : haltStep s = none := by
  cases s <;> rfl

theorem halt_absorbing : haltStep none = none := rfl

def successorStep (n : Nat) : Nat := Nat.succ n

theorem successor_strict (n : Nat) : n < successorStep n := by
  simp [successorStep]

def iterateStep {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iterateStep f n x)

theorem successor_iterate_eq_add (n k : Nat) :
    iterateStep successorStep k n = n + k := by
  induction k with
  | zero => simp [iterateStep]
  | succ k ih =>
      simp [iterateStep, successorStep, ih, Nat.add_assoc]

theorem successor_iterate_strict (n k : Nat) :
    n < iterateStep successorStep (k + 1) n := by
  rw [successor_iterate_eq_add]
  exact Nat.lt_add_of_pos_right (Nat.succ_pos k)

theorem successor_iterate_unbounded (n b : Nat) :
    ∃ k : Nat, b < iterateStep successorStep k n := by
  refine ⟨b + 1, ?_⟩
  rw [successor_iterate_eq_add]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self b) (Nat.le_add_left (b + 1) n)

theorem successor_growth_necessary :
    (∀ n k : Nat, n < iterateStep successorStep (k + 1) n) ∧
    (∀ n b : Nat, ∃ k : Nat, b < iterateStep successorStep k n) :=
  ⟨successor_iterate_strict, successor_iterate_unbounded⟩

theorem renewal_profiles_distinct :
    (∀ s : StationaryState, stationaryStep s = s) ∧
    (toggleStep (toggleStep true) = true ∧ toggleStep true ≠ true) ∧
    (haltStep (some true) = none ∧ haltStep none = none) ∧
    (∀ n : Nat, n < successorStep n) := by
  refine ⟨stationary_every_state_fixed, toggle_period_two, ?_, successor_strict⟩
  exact ⟨halt_reaches_none (some true), halt_absorbing⟩

-- Source: AntiSaturation.lean
structure GrowthSystem where
  State : Type
  step : State → State
  realizes : State → Nat → Prop

def Unbounded (G : GrowthSystem) : Prop :=
  ∀ n : Nat, ∃ s : G.State, G.realizes s n

def AntiSaturated (G : GrowthSystem) : Prop :=
  ¬ ∃ s : G.State, ∀ n : Nat, G.realizes s n

def emptyGrowth : GrowthSystem where
  State := Empty
  step := fun s => Empty.elim s
  realizes := fun _ _ => False

theorem emptyGrowth_antiSaturated : AntiSaturated emptyGrowth := by
  rintro ⟨s, _hs⟩
  cases s

theorem emptyGrowth_not_unbounded : ¬ Unbounded emptyGrowth := by
  intro h
  rcases h 0 with ⟨s, hs⟩
  exact hs

theorem antiSaturation_not_unbounded :
    AntiSaturated emptyGrowth ∧ ¬ Unbounded emptyGrowth :=
  ⟨emptyGrowth_antiSaturated, emptyGrowth_not_unbounded⟩

-- Source: Extension(2).lean
structure Extension (g : Glyph) where
  word : Nat → Word
  zero : word 0 = origin
  succ : ∀ n : Nat, word (n + 1) = word n ++ [g]

def appendTrace (g : Glyph) : Nat → Word
  | 0 => origin
  | n + 1 => appendTrace g n ++ [g]

theorem extension_unique {g : Glyph} (E F : Extension g) :
    ∀ n : Nat, E.word n = F.word n := by
  intro n
  induction n with
  | zero => rw [E.zero, F.zero]
  | succ n ih =>
      rw [E.succ n, F.succ n, ih]

theorem appendTrace_one (g : Glyph) : appendTrace g 1 = [g] := by
  simp [appendTrace, origin]

theorem appendTrace_a_ne_b : appendTrace Glyph.a 1 ≠ appendTrace Glyph.b 1 := by
  rw [appendTrace_one, appendTrace_one]
  decide

-- Source: Counting(2).lean
inductive GenNat where
  | zero : GenNat
  | succ : GenNat → GenNat
  deriving DecidableEq, Repr

inductive ReachableGen : GenNat → Prop where
  | zero : ReachableGen GenNat.zero
  | succ {n : GenNat} : ReachableGen n → ReachableGen (GenNat.succ n)

theorem genNat_all_reachable (n : GenNat) : ReachableGen n := by
  induction n with
  | zero => exact ReachableGen.zero
  | succ n ih => exact ReachableGen.succ ih

inductive StrayCarrier where
  | zero : StrayCarrier
  | succ : StrayCarrier → StrayCarrier
  | stray : StrayCarrier
  deriving DecidableEq, Repr

inductive ReachableStray : StrayCarrier → Prop where
  | zero : ReachableStray StrayCarrier.zero
  | succ {n : StrayCarrier} : ReachableStray n → ReachableStray (StrayCarrier.succ n)

theorem stray_not_reachable : ¬ ReachableStray StrayCarrier.stray := by
  intro h
  cases h

end Genesis

/-! ## WordModel: source-inspected conditional models -/

namespace WordModel

-- Source: Syntax(1).lean
inductive Glyph where
  | a : Glyph
  | b : Glyph
  deriving DecidableEq, Repr

abbrev Word := List Glyph

-- Source: Stage(1).lean
abbrev Stage := Word

def Extends (s t : Stage) : Prop := ∃ u : Word, t = s ++ u

theorem extends_trans {s t u : Stage} (hst : Extends s t) (htu : Extends t u) :
    Extends s u := by
  rcases hst with ⟨v, rfl⟩
  rcases htu with ⟨w, rfl⟩
  exact ⟨v ++ w, by simp [List.append_assoc]⟩

def origin : Stage := []

def policyA (s : Stage) : Stage := s ++ [Glyph.a]

def policyB (s : Stage) : Stage := s ++ [Glyph.b]

theorem policyA_extends (s : Stage) : Extends s (policyA s) := ⟨[Glyph.a], rfl⟩

theorem policyB_extends (s : Stage) : Extends s (policyB s) := ⟨[Glyph.b], rfl⟩

theorem policies_disagree : policyA origin ≠ policyB origin := by
  decide

-- Source: Admission(2).lean
def Admits (s t : Stage) : Prop := Extends s t

def AntiAdmits (s t : Stage) : Prop := Extends t s

theorem admission_not_anti_admission :
    Admits origin [Glyph.a] ∧ ¬ AntiAdmits origin [Glyph.a] := by
  constructor
  · exact ⟨[Glyph.a], rfl⟩
  · intro h
    rcases h with ⟨u, hu⟩
    cases hu

-- Source: Accounting(1).lean
abbrev CostHistory := List Nat

def totalCost : CostHistory → Nat
  | [] => 0
  | k :: ks => k + totalCost ks

def Sn (initial : Nat) (costs : CostHistory) (n : Nat) : Nat :=
  initial + totalCost (costs.take n)

theorem totalCost_append_single (costs : CostHistory) (k : Nat) :
    totalCost (costs ++ [k]) = totalCost costs + k := by
  induction costs with
  | nil => simp [totalCost]
  | cons h t ih => simp [totalCost, ih, Nat.add_assoc]

theorem accounting_additive (initial : Nat) (costs : CostHistory) (k : Nat) :
    Sn initial (costs ++ [k]) (costs.length + 1) = Sn initial costs costs.length + k := by
  unfold Sn
  have htake : (costs ++ [k]).take (costs.length + 1) = costs ++ [k] := by
    rw [List.take_append]
    simp
  rw [htake]
  have htake2 : costs.take costs.length = costs := by simp
  rw [htake2, totalCost_append_single]
  simp [Nat.add_assoc]

theorem sn_not_determined_by_index :
    ∃ (c₁ c₂ : CostHistory),
      c₁.length = c₂.length ∧ Sn 0 c₁ c₁.length ≠ Sn 0 c₂ c₂.length := by
  refine ⟨[1, 0], [1, 1], ?_, ?_⟩
  · rfl
  · decide

-- Source: Obstruction(4).lean
abbrev Requirement := Stage → Prop

inductive Reach (R : Stage → Stage → Prop) : Stage → Stage → Prop where
  | refl (s : Stage) : Reach R s s
  | step {s t u : Stage} : R s t → Reach R t u → Reach R s u

def Obstructed (R : Stage → Stage → Prop) (r : Requirement) (s : Stage) : Prop :=
  ∀ t : Stage, Reach R s t → ¬ r t

theorem extends_length {s t : Stage} (h : Extends s t) : s.length ≤ t.length := by
  rcases h with ⟨u, rfl⟩
  simp

theorem reach_extends_length {s t : Stage} (h : Reach Extends s t) :
    s.length ≤ t.length := by
  induction h with
  | refl s => exact Nat.le_refl s.length
  | step hst _ ih => exact Nat.le_trans (extends_length hst) ih

def lengthZero : Requirement := fun s => s.length = 0

theorem lengthZero_obstructed_under_extension :
    Obstructed Extends lengthZero [Glyph.a] := by
  intro t hreach hzero
  have hle := reach_extends_length hreach
  unfold lengthZero at hzero
  have hle' : 1 ≤ t.length := by
    simpa using hle
  omega

def Withdraw (_s t : Stage) : Prop := t = []

theorem withdraw_reaches_empty (s : Stage) : Reach Withdraw s [] := by
  exact Reach.step (show Withdraw s [] from rfl) (Reach.refl [])

theorem obstruction_is_class_relative :
    Obstructed Extends lengthZero [Glyph.a] ∧
    ¬ Obstructed Withdraw lengthZero [Glyph.a] := by
  constructor
  · exact lengthZero_obstructed_under_extension
  · intro h
    have hnil : Reach Withdraw [Glyph.a] [] := withdraw_reaches_empty _
    have hnot := h [] hnil
    exact hnot rfl

def containsB : Requirement := fun s => Glyph.b ∈ s

theorem unsat_not_obstructed :
    ¬ containsB [Glyph.a] ∧
    ¬ Obstructed Extends containsB [Glyph.a] := by
  constructor
  · simp [containsB]
  · intro h
    have hreach : Reach Extends [Glyph.a] [Glyph.a, Glyph.b] :=
      Reach.step (show Extends [Glyph.a] [Glyph.a, Glyph.b] from ⟨[Glyph.b], rfl⟩)
        (Reach.refl _)
    have hnot := h [Glyph.a, Glyph.b] hreach
    exact hnot (by simp [containsB])

-- Source: Composition(1).lean
def Admissible (s t : Stage) : Prop := Extends s t ∧ t.length ≤ 2

theorem local_admissibility_not_joint :
    ∃ (s : Stage) (u v : Word),
      Admissible s (s ++ u) ∧
      Admissible s (s ++ v) ∧
      ¬ Admissible s (s ++ (u ++ v)) := by
  refine ⟨[Glyph.a], [Glyph.b], [Glyph.a], ?_, ?_, ?_⟩
  · constructor
    · exact ⟨[Glyph.b], rfl⟩
    · decide
  · constructor
    · exact ⟨[Glyph.a], rfl⟩
    · decide
  · intro h
    have hlen : ([Glyph.a] ++ ([Glyph.b] ++ [Glyph.a])).length ≤ 2 := h.2
    simp at hlen

theorem retention_composes {s t u : Stage} (hst : Extends s t) (htu : Extends t u) :
    Extends s u := extends_trans hst htu

-- Source: Evidence(1).lean
def branchingExtensions : List Stage := [[], [Glyph.b]]

def Forces (r : Requirement) (_s : Stage) : Prop :=
  ∀ t : Stage, t ∈ branchingExtensions → r t

def ForcesNeg (r : Requirement) (_s : Stage) : Prop :=
  ∀ t : Stage, t ∈ branchingExtensions → ¬ r t

theorem absence_is_not_negation :
    ¬ Forces containsB [] ∧ ¬ ForcesNeg containsB [] := by
  constructor
  · intro h
    have hnil : ([] : Stage) ∈ branchingExtensions := by decide
    have hb : containsB [] := h [] hnil
    simp [containsB] at hb
  · intro h
    have hb : [Glyph.b] ∈ branchingExtensions := by decide
    have hnot : ¬ containsB [Glyph.b] := h [Glyph.b] hb
    exact hnot (by simp [containsB])

-- Source: Presentation(2).lean
def lengthView (s : Word) : Nat := s.length

def Determines (view : Word → Nat) (r : Requirement) : Prop :=
  ∀ s t : Word, view s = view t → (r s ↔ r t)

theorem lengthView_preserves_zero : Determines lengthView lengthZero := by
  intro s t h
  unfold lengthView lengthZero at *
  rw [h]

theorem lengthView_loses_containsB : ¬ Determines lengthView containsB := by
  intro h
  have hiff : containsB [Glyph.a] ↔ containsB [Glyph.b] := by
    apply h
    rfl
  have hfalse : ¬ containsB [Glyph.a] := by simp [containsB]
  have htrue : containsB [Glyph.b] := by simp [containsB]
  exact hfalse (hiff.mpr htrue)

-- Source: History(2).lean
abbrev Trace := List Stage

def sampleTrace : Trace := [[Glyph.a, Glyph.b], [Glyph.a]]

def finalStage : Stage := [Glyph.a]

theorem trace_has_intermediate_b :
    ([Glyph.a, Glyph.b] : Stage) ∈ sampleTrace := by
  decide

theorem final_lacks_b : Glyph.b ∉ finalStage := by
  decide

theorem history_not_preserved_in_result :
    ([Glyph.a, Glyph.b] : Stage) ∈ sampleTrace ∧ Glyph.b ∉ finalStage := by
  exact ⟨trace_has_intermediate_b, final_lacks_b⟩

-- Source: Continuation(2).lean
abbrev Seed := Glyph

def iterStage (g : Seed) : Nat → Stage
  | 0 => []
  | n + 1 => iterStage g n ++ [g]

theorem iterStage_length (g : Seed) : ∀ n : Nat, (iterStage g n).length = n
  | 0 => rfl
  | n + 1 => by
      simp [iterStage, iterStage_length g n]

theorem seeded_unbounded (g : Seed) (m : Nat) :
    ∃ n : Nat, (iterStage g n).length ≥ m := by
  refine ⟨m, ?_⟩
  rw [iterStage_length]
  exact Nat.le_refl m

theorem no_unique_unseeded_successor :
    policyA origin ≠ policyB origin ∧
    Extends origin (policyA origin) ∧
    Extends origin (policyB origin) := by
  exact ⟨policies_disagree, policyA_extends _, policyB_extends _⟩

end WordModel

/-! ## Representative axiom audit (executed on compilation) -/
#print axioms AlephCanonical.Projection.obstruction_blocks_factorization
#print axioms AlephCanonical.Projection.joint_least
#print axioms Woland.minimalDistinction
#print axioms Woland.countingEmerges
#print axioms Woland.additiveAccountingLaw
#print axioms Woland.admissionPreservesCoherence
#print axioms Genesis.dependent_lost_independent_survives
#print axioms Genesis.successor_growth_necessary
#print axioms Genesis.extension_unique
#print axioms WordModel.obstruction_is_class_relative

namespace Cosmos

inductive Mark where
  | lo
  | hi

def dif (a b : Mark) : Bool :=
  match a, b with
  | .lo, .lo => false
  | .hi, .hi => false
  | .lo, .hi => true
  | .hi, .lo => true

theorem dif_irrefl (a : Mark) : dif a a = false := by
  cases a <;> rfl

inductive Atom where
  | lt
  | gt

def RawStream : Type := List Atom

def pairStream : RawStream := [Atom.lt, Atom.gt]

structure Reading where
  stream : RawStream
  carrier : Mark

def observe : Reading → RawStream := fun r => r.stream

theorem carrier_underspecified :
    ∃ r₁ r₂ : Reading,
      observe r₁ = observe r₂ ∧ dif r₁.carrier r₂.carrier = true :=
  ⟨⟨pairStream, Mark.lo⟩, ⟨pairStream, Mark.hi⟩, rfl, rfl⟩

def near (x y : Nat) : Bool := (x - y).ble 1 && (y - x).ble 1

def D (x y : Nat) : Bool := !near x y

theorem D_irrefl (x : Nat) : D x x = false := by
  have h : x - x = 0 := by omega
  have e : D x x = !((x - x).ble 1 && (x - x).ble 1) := rfl
  rw [e, h]
  rfl

theorem g3_not_transitive :
    D 10 11 = false ∧ D 11 12 = false ∧ D 10 12 = true := by
  unfold D near
  decide

theorem collision4into3 (f : Nat → Nat) (h3 : ∀ n, f n < 3) :
    ∃ i j : Nat, i < 4 ∧ j < 4 ∧ i ≠ j ∧ f i = f j := by
  by_cases h01 : f 0 = f 1
  · exact ⟨0, 1, by omega, by omega, by omega, h01⟩
  by_cases h02 : f 0 = f 2
  · exact ⟨0, 2, by omega, by omega, by omega, h02⟩
  by_cases h03 : f 0 = f 3
  · exact ⟨0, 3, by omega, by omega, by omega, h03⟩
  by_cases h12 : f 1 = f 2
  · exact ⟨1, 2, by omega, by omega, by omega, h12⟩
  by_cases h13 : f 1 = f 3
  · exact ⟨1, 3, by omega, by omega, by omega, h13⟩
  by_cases h23 : f 2 = f 3
  · exact ⟨2, 3, by omega, by omega, by omega, h23⟩
  exfalso
  have h0 := h3 0
  have h1 := h3 1
  have h2 := h3 2
  have h3v := h3 3
  omega

theorem pigeon10into3 (f : Nat → Nat) (h3 : ∀ n, f n < 3) :
    ∃ i j : Nat, i < 10 ∧ j < 10 ∧ i ≠ j ∧ f i = f j := by
  obtain ⟨i, j, hi, hj, hne, heq⟩ := collision4into3 f h3
  exact ⟨i, j, by omega, by omega, hne, heq⟩

def disagree (k₁ k₂ : Nat → Bool) (x : Nat) : Bool := !(k₁ x == k₂ x)

theorem same_ancestry_zero_disagreement
    (k₁ k₂ : Nat → Bool) (same : ∀ n, k₁ n = k₂ n) (x : Nat) :
    disagree k₁ k₂ x = false := by
  simp [disagree, same x]

theorem zero_disagreement_with_all_wrong
    (k truth : Nat → Bool) (wrong : ∀ n, k n = !truth n) (x : Nat) :
    disagree k k x = false ∧ k x ≠ truth x := by
  constructor
  · simp [disagree]
  · intro h
    rw [wrong x] at h
    cases hb : truth x with
    | false => rw [hb] at h; simp at h
    | true => rw [hb] at h; simp at h


/-! ## Scope is information

The observation discards scope while the protected question retains it.
-/

def contentOnly (x : Nat × Bool) : Bool := x.2
def scopeOf (x : Nat × Bool) : Nat := x.1

theorem scope_cannot_be_recovered_from_content :
    ¬ AlephCanonical.Projection.Factors contentOnly scopeOf := by
  apply AlephCanonical.Projection.obstruction_blocks_factorization
    (a := (0, false)) (b := (1, false))
  exact ⟨rfl, by decide⟩

theorem raw_reading_has_no_stream_decoder :
    ¬ AlephCanonical.Projection.Factors observe Reading.carrier := by
  apply AlephCanonical.Projection.obstruction_blocks_factorization
    (a := ⟨pairStream, Mark.lo⟩) (b := ⟨pairStream, Mark.hi⟩)
  exact ⟨rfl, by intro h; cases h⟩

/-! ## A finite quotation policy, not a universal self-reference theorem -/

structure TowerReport where
  level : Nat
  quotes : List Nat

def wellFormed (cap : Nat) (r : TowerReport) : Prop :=
  r.level < cap ∧ ∀ q, q ∈ r.quotes → q < r.level

theorem wellFormed_forbids_self_quote (cap : Nat) (r : TowerReport)
    (h : wellFormed cap r) : r.level ∉ r.quotes :=
  fun hmem => Nat.lt_irrefl r.level (h.2 r.level hmem)

theorem valid_tower_example : wellFormed 4 ⟨2, [0, 1]⟩ := by
  constructor
  · decide
  · intro q h
    simp at h
    rcases h with rfl | rfl <;> decide

theorem self_quote_example_refused : ¬ wellFormed 4 ⟨2, [2]⟩ := by
  intro h
  exact wellFormed_forbids_self_quote 4 ⟨2, [2]⟩ h (by simp)

/-! ## Lossy memory: parity does not recover an unknown drop position

These two distinct ordered messages leave exactly the same surviving body
and the same CLEAN parity. This is a stronger counterexample to whole-message
recovery than merely corrupting parity. Recovery of a missing value and of
its position are different tasks.
-/

abbrev MemoryHistory := List Bool × Nat

def xorParity (xs : List Bool) : Bool := xs.foldl Bool.xor false

def memoryReport (x : MemoryHistory) : List Bool × Bool :=
  (x.1.take x.2 ++ x.1.drop (x.2 + 1), xorParity x.1)

def memoryA : MemoryHistory := ([false, true, true], 0)
def memoryB : MemoryHistory := ([true, false, true], 1)

theorem clean_parity_still_loses_order :
    memoryReport memoryA = memoryReport memoryB ∧ memoryA.1 ≠ memoryB.1 := by
  constructor
  · rfl
  · decide

theorem memory_has_no_total_reconstruction :
    ¬ AlephCanonical.Projection.Factors memoryReport
      (Prod.fst : MemoryHistory → List Bool) :=
  AlephCanonical.Projection.obstruction_blocks_factorization
    (a := memoryA) (b := memoryB) clean_parity_still_loses_order

/-! ## Kernel refinement: one-way inclusion need not reverse -/

def kernelIncluded {X A B : Type} (fine : X → A) (coarse : X → B) : Prop :=
  ∀ x y, fine x = fine y → coarse x = coarse y

theorem paired_report_refines_first {X A B : Type}
    (a : X → A) (b : X → B) :
    kernelIncluded (fun x => (a x, b x)) a :=
  fun _ _ h => congrArg Prod.fst h

theorem first_report_does_not_refine_pair :
    ¬ kernelIncluded (Prod.fst : Bool × Bool → Bool) id := by
  intro h
  have hbad := h (false, false) (false, true) rfl
  exact (by decide : (false, false) ≠ (false, true)) hbad

/-! ## An odd XOR cycle has no vertex-potential repair

Only the edge graph is present. A filled triangle would impose another
condition; this file does not identify this graph witness with a general
cohomology theorem or with a social mechanism.
-/

def allThreeEdges (a b c : Bool) : Prop :=
  Bool.xor a b = true ∧ Bool.xor b c = true ∧ Bool.xor c a = true

theorem triangle_no_vertex_potential : ¬ ∃ a b c : Bool, allThreeEdges a b c := by
  rintro ⟨a, b, c, h⟩
  cases a <;> cases b <;> cases c <;> simp [allThreeEdges, Bool.xor] at h

theorem path_has_vertex_potential :
    ∃ a b c : Bool, Bool.xor a b = true ∧ Bool.xor b c = true :=
  ⟨false, true, false, rfl, rfl⟩

/-! ## Duration is a declared additive readout, not an historical anchor -/

def duration : List Nat → Nat := WordModel.totalCost

theorem duration_append (xs ys : List Nat) :
    duration (xs ++ ys) = duration xs + duration ys := by
  induction xs with
  | nil => simp [duration, WordModel.totalCost]
  | cons x xs ih =>
    change x + duration (xs ++ ys) = (x + duration xs) + duration ys
    rw [ih, Nat.add_assoc]

/-! ## Refusing an assertion is not asserting its complement -/

inductive Polarity where
  | positive
  | negative
  deriving DecidableEq

inductive SpeechAct where
  | assert : Polarity → SpeechAct
  | refuse : Polarity → SpeechAct
  deriving DecidableEq

theorem refusal_is_not_opposite_assertion :
    SpeechAct.refuse .negative ≠ SpeechAct.assert .positive := by
  intro h
  cases h

/-! ## Correlated agreement supplies no accuracy guarantee

The original conditional kernel result above is supplemented by an explicit
pair of worlds with equal observed reports and opposite truth labels.
-/

def silentReport (_truth : Bool) : Bool := false

theorem silent_agreement_cannot_decode_truth :
    ¬ AlephCanonical.Projection.Factors silentReport (id : Bool → Bool) := by
  apply AlephCanonical.Projection.obstruction_blocks_factorization
    (a := false) (b := true)
  exact ⟨rfl, by decide⟩

/-! ## A repair certificate, not an optimizer or an existence assertion

Admission, resolution, preservation and cost are supplied separately.
Nothing below manufactures an admissible repair or proves global minimality.
-/

structure RepairProblem (P : Type) where
  admissible : P → Prop
  resolves : P → Prop
  preserves : P → Prop
  cost : P → Nat

structure MinimumRepair {P : Type} (problem : RepairProblem P) where
  target : P
  allowed : problem.admissible target
  resolved : problem.resolves target
  retained : problem.preserves target
  minimal : ∀ p, problem.admissible p → problem.resolves p →
    problem.preserves p → problem.cost target ≤ problem.cost p

theorem no_cheaper_lawful_repair {P : Type} (problem : RepairProblem P)
    (c : MinimumRepair problem) (p : P) (ha : problem.admissible p)
    (hr : problem.resolves p) (hp : problem.preserves p) :
    ¬ problem.cost p < problem.cost c.target :=
  Nat.not_lt.mpr (c.minimal p ha hr hp)

end Cosmos

/-! ## Executable mathematical receipt

The full file is elaborated and its proofs checked before `main` runs.
The small Bool checks below are additional executable examples, not substitutes
for the general theorems above. No external sources or services are called.
-/

def cosmosChecks : List (String × Bool) := [
  ("irreflexive mark difference", Cosmos.dif .lo .lo == false),
  ("tolerance is not transitive",
    (!Cosmos.D 10 11) && (!Cosmos.D 11 12) && Cosmos.D 10 12),
  ("clean-parity memory collision",
    decide (Cosmos.memoryReport Cosmos.memoryA = Cosmos.memoryReport Cosmos.memoryB)),
  ("distinct memory originals", decide (Cosmos.memoryA.1 ≠ Cosmos.memoryB.1)),
  ("readmission revives under selected policy",
    Woland.avail [.evAdmit [], .evWithdraw [], .evAdmit []] []),
  ("permanent withdrawal differs",
    !Woland.availP2 [.evAdmit [], .evWithdraw [], .evAdmit []] []),
  ("withdrawal shrinks live inventory",
    decide (Woland.glyphCount [.evAdmit [.gA], .evWithdraw [.gA]] = 0))
]

theorem cosmosChecks_pass : cosmosChecks.all (fun row => row.2) = true := by
  decide

#print axioms Cosmos.raw_reading_has_no_stream_decoder
#print axioms Cosmos.memory_has_no_total_reconstruction
#print axioms Cosmos.triangle_no_vertex_potential
#print axioms Cosmos.no_cheaper_lawful_repair
#print axioms cosmosChecks_pass

def main : IO Unit := do
  IO.println "CosmosCanonical: mathematical witness program"
  for row in cosmosChecks do
    if row.2 then
      IO.println ("PASS: " ++ row.1)
    else
      throw (IO.userError ("Failed: " ++ row.1))
  IO.println "Open: raw-occurrence licensing, productive generation, completion."
