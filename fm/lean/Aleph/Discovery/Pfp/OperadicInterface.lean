import Aleph.Discovery.Pfp.ProposalFidelityCore

/-!
# Operadic interface (Discovery/Pfp, piece 9)

Source: `atlas/papers/008_proposal_fidelity_protocol/` at
`cf80c893245e0de65906f4d519d406d766444569` — Paper 018 (operadic
composition and bounded DDC repair, an implementation study, not a
theorem) and the canonical operads paper / claim ledger
(OP-01–OP-24, SW-01–02, WOL-OP-01–05).
AuthorityEffect: None.

Licence gate (verified at file level, piece 9; see
OWNER_RECOVERY.md): Paper 018's package carries `LICENSE` =
CC BY 4.0 text and no `LICENSE-CODE`, despite the collection
README stating code PolyForm Noncommercial 1.0.0 in each package;
the operads paper folder carries no licence file; the live Moscow
operads crate declares `PolyForm-Noncommercial-1.0.0` in its
`Cargo.toml`; standalone Woland manifests declare
`MIT OR Apache-2.0`; the repository root `LICENSE` is Apache-2.0.
No source code or text is copied or reused here across any of
those boundaries: every definition and proof below is written
from scratch about an abstract finite interface.  The closed
C₁₀ kernel, OP-18 subcolour table, planar tree grafting, and
parity witnesses remain owned externally by the operads kernel
(EXTERNAL ledger rows) and are NOT restated or reimplemented;
the seven Woland v001 response colours are a distinct sort from
C₁₀ and are not modelled here at all.

Terms: colours `C` and subcolours `S` are abstract finite sorts
supplied by the caller, with a supplied erasure `S → C`.  This
file states only the interface residue the external kernel does
not state inside Aleph: refusal-code separation between
base-level and exact-subcolour checking (including where the
recorded prototype and live checkers disagree), signature-level
plugging and its checker, structural identity recognition,
fidelity versus colour matching, admission versus
discovery/compilation, and the 018 six-step trace discipline.
Full operad algebra, symmetric equivariance (OP-22 NONCLAIM),
cohomology, and empirical executor behaviour are priced Terms,
not claimed.
-/

namespace Aleph.Discovery.Pfp

/-! ## 1. Ports, erasure, and refinement (OP-01/OP-18 interface) -/

/-- Refusal codes at the interface.  Distinct constructors are
distinct refusals; collapsing them loses information the source
ledgers keep separate. -/
inductive Refusal
  | colourMismatch
  | slotOutOfRange
  | oi2Port
  | oi5Refines
  | facetMissing
  | facetUnknown
  | facetDuplicate
  | sliceViolation
  | notAdmitted
  deriving DecidableEq, Repr

/-- A port is either a base colour or a subcolour.  Abstract:
no concrete colour table is reproduced. -/
inductive Port (C S : Type)
  | base (c : C)
  | sub (s : S)
  deriving DecidableEq

/-- Erasure to the base colour, given a supplied subcolour
erasure.  Erasure is many-to-one in general. -/
def erasePort {C S : Type} (erase : S → C) : Port C S → C
  | .base c => c
  | .sub s => erase s

/-- Base-level refinement: the port erases to the expected base. -/
def RefinesBase {C S : Type} (erase : S → C) (p : Port C S) (c : C) : Prop :=
  erasePort erase p = c

theorem base_refines_self {C S : Type} (erase : S → C) (c : C) :
    RefinesBase erase (.base c) c := rfl

theorem sub_refines_its_base {C S : Type} (erase : S → C) (s : S) :
    RefinesBase erase (.sub s) (erase s) := rfl

theorem sub_not_refines_other_base {C S : Type} (erase : S → C)
    (s : S) (c : C) (h : erase s ≠ c) :
    ¬ RefinesBase erase (.sub s) c := h

/-- Erasure does not determine the port: distinct subcolours of
one base colour erase alike.  This is the swap falsifier shape;
base-level checking cannot see it (see §2). -/
theorem erasure_not_injective {C S : Type} (erase : S → C)
    {s₁ s₂ : S} (h : s₁ ≠ s₂) (he : erase s₁ = erase s₂) :
    (Port.sub s₁ : Port C S) ≠ Port.sub s₂ ∧
    erasePort erase (Port.sub s₁) = erasePort erase (Port.sub s₂) :=
  ⟨fun hcon => h (Port.sub.inj hcon), he⟩

/-- Port refinement order: exact equality, or a subcolour
refining its own base.  A base port never refines a subcolour:
the Audit-as-actual-value boundary. -/
def RefinesPort {C S : Type} (erase : S → C) (p q : Port C S) : Prop :=
  p = q ∨ ∃ s, p = .sub s ∧ q = .base (erase s)

theorem refinesPort_refl {C S : Type} (erase : S → C) (p : Port C S) :
    RefinesPort erase p p := Or.inl rfl

theorem sub_refinesPort_base {C S : Type} (erase : S → C) (s : S) :
    RefinesPort erase (.sub s) (.base (erase s)) :=
  Or.inr ⟨s, rfl, rfl⟩

/-- A base port does not refine a subcolour port, even its own
erasure's: refinement is not symmetric across the sort boundary. -/
theorem base_not_refinesPort_sub {C S : Type} (erase : S → C)
    (c : C) (s : S) :
    ¬ RefinesPort erase (.base c) (.sub s) := by
  rintro (h | ⟨s', h1, h2⟩)
  · cases h
  · cases h1

theorem refinesPort_trans {C S : Type} (erase : S → C)
    {p q r : Port C S} (h₁ : RefinesPort erase p q)
    (h₂ : RefinesPort erase q r) : RefinesPort erase p r := by
  rcases h₁ with rfl | ⟨s, rfl, rfl⟩
  · exact h₂
  · rcases h₂ with h | ⟨s', h1, -⟩
    · exact Or.inr ⟨s, rfl, h.symm⟩
    · cases h1

theorem refinesPort_antisymm {C S : Type} (erase : S → C)
    {p q : Port C S} (h₁ : RefinesPort erase p q)
    (h₂ : RefinesPort erase q p) : p = q := by
  rcases h₁ with h | ⟨s, rfl, rfl⟩
  · exact h
  · rcases h₂ with h | ⟨s', h1, -⟩
    · exact h.symm
    · cases h1

/-! ## 2. Two checker shapes, and where they disagree

The recorded prototype/live mismatch, stated abstractly: a
base-level checker accepts a base port where the base matches;
an exact-subcolour checker refuses base ports outright
(`OI2_PORT`) and refuses a swapped subcolour (`OI5_REFINES`).
Neither checker is wrong; they check different claims, and
conflating them silently widens acceptance. -/

/-- Base-level checker (live `check_port_refines_base` shape). -/
def checkBase {C S : Type} [DecidableEq C] (erase : S → C)
    (expected : C) (actual : Port C S) : Except Refusal Unit :=
  if erasePort erase actual = expected then .ok ()
  else .error .colourMismatch

/-- Exact-subcolour checker (prototype `check_port` shape). -/
def checkExactSub {C S : Type} [DecidableEq S]
    (expected : S) (actual : Port C S) : Except Refusal Unit :=
  match actual with
  | .base _ => .error .oi2Port
  | .sub s => if s = expected then .ok () else .error .oi5Refines

theorem checkBase_accepts_base {C S : Type} [DecidableEq C]
    (erase : S → C) (c : C) :
    checkBase erase c (.base c : Port C S) = .ok () := by
  simp [checkBase, erasePort]

theorem checkExactSub_refuses_base {C S : Type} [DecidableEq S]
    (s : S) (c : C) :
    checkExactSub s (.base c : Port C S) = .error .oi2Port := rfl

/-- The two checkers disagree on a base port at its own colour:
base-level acceptance is not exact-subcolour acceptance. -/
theorem checkers_disagree_on_base {C S : Type} [DecidableEq C]
    [DecidableEq S] (erase : S → C) (s : S) :
    checkBase erase (erase s) (.base (erase s) : Port C S) = .ok () ∧
    checkExactSub s (.base (erase s) : Port C S) = .error .oi2Port :=
  ⟨checkBase_accepts_base erase _, checkExactSub_refuses_base s _⟩

/-- Swap falsifier: a distinct subcolour of the same base passes
base-level checking and is refused exactly. -/
theorem swap_passes_base_fails_exact {C S : Type} [DecidableEq C]
    [DecidableEq S] (erase : S → C) {s₁ s₂ : S}
    (h : s₁ ≠ s₂) (he : erase s₁ = erase s₂) :
    checkBase erase (erase s₁) (.sub s₂ : Port C S) = .ok () ∧
    checkExactSub s₁ (.sub s₂ : Port C S) = .error .oi5Refines := by
  constructor
  · simp [checkBase, erasePort, he]
  · simp [checkExactSub, Ne.symm h]

theorem checkExactSub_accepts_exact {C S : Type} [DecidableEq S]
    (s : S) : checkExactSub s (.sub s : Port C S) = .ok () := by
  simp [checkExactSub]

/-- Soundness and completeness of the exact checker, by cases. -/
theorem checkExactSub_ok_iff {C S : Type} [DecidableEq S]
    (s : S) (p : Port C S) :
    checkExactSub s p = .ok () ↔ p = .sub s := by
  cases p with
  | base c => simp [checkExactSub]
  | sub s' =>
    by_cases h : s' = s
    · subst h; simp [checkExactSub]
    · simp [checkExactSub, h]

theorem checkBase_ok_iff {C S : Type} [DecidableEq C]
    (erase : S → C) (c : C) (p : Port C S) :
    checkBase erase c p = .ok () ↔ RefinesBase erase p c := by
  unfold checkBase RefinesBase
  by_cases h : erasePort erase p = c <;> simp [h]

/-- Settled-list admission, two recorded refusal conventions for
a well-formed but unlisted subcolour.  They disagree on the code
while agreeing on refusal; the code is part of the interface. -/
def checkSettledProto {S : Type} [DecidableEq S]
    (settled : List S) (s : S) : Except Refusal Unit :=
  if s ∈ settled then .ok () else .error .colourMismatch

def checkSettledLive {S : Type} [DecidableEq S]
    (settled : List S) (s : S) : Except Refusal Unit :=
  if s ∈ settled then .ok () else .error .oi2Port

theorem settled_conventions_disagree_on_unlisted {S : Type}
    [DecidableEq S] (settled : List S) (s : S) (h : s ∉ settled) :
    checkSettledProto settled s = .error .colourMismatch ∧
    checkSettledLive settled s = .error .oi2Port := by
  simp [checkSettledProto, checkSettledLive, h]

theorem settled_both_refuse_unlisted {S : Type} [DecidableEq S]
    (settled : List S) (s : S) (h : s ∉ settled) :
    checkSettledProto settled s ≠ .ok () ∧
    checkSettledLive settled s ≠ .ok () := by
  have := settled_conventions_disagree_on_unlisted settled s h
  constructor
  · rw [this.1]; simp
  · rw [this.2]; simp

/-! ## 3. Lifecycle facets: missing versus unknown order -/

/-- Facet-name checking, missing reported first. -/
def checkFacetsMissingFirst (required present : List Nat) :
    Except Refusal Unit :=
  if required.any (fun r => (Bool.not (present.contains r))) then
    .error .facetMissing
  else if present.any (fun g => (Bool.not (required.contains g))) then
    .error .facetUnknown
  else .ok ()

/-- Facet-name checking, unknown reported first. -/
def checkFacetsUnknownFirst (required present : List Nat) :
    Except Refusal Unit :=
  if present.any (fun g => (Bool.not (required.contains g))) then
    .error .facetUnknown
  else if required.any (fun r => (Bool.not (present.contains r))) then
    .error .facetMissing
  else .ok ()

/-- With both a missing and an unknown facet present, the two
orders report different refusals (recorded prototype/live
mismatch, abstracted to facet indices). -/
theorem facet_order_disagrees :
    checkFacetsMissingFirst [0, 1, 2, 3, 4] [0, 1, 2, 3, 9] =
      .error .facetMissing ∧
    checkFacetsUnknownFirst [0, 1, 2, 3, 4] [0, 1, 2, 3, 9] =
      .error .facetUnknown := ⟨rfl, rfl⟩

theorem facet_exact_accepted :
    checkFacetsMissingFirst [0, 1, 2, 3, 4] [4, 3, 2, 1, 0] = .ok () ∧
    checkFacetsUnknownFirst [0, 1, 2, 3, 4] [4, 3, 2, 1, 0] = .ok () :=
  ⟨rfl, rfl⟩

/-! ## 4. Operations, structural identity, signature plugging

Signature level only: an operation is its ordered input colours,
output colour, cost, wing, and identity flag.  Tree grafting,
evaluation, and hashing are the external kernel's (OP-03/OP-08),
not restated. -/

structure Op (C : Type) where
  name : String
  inputs : List C
  output : C
  cost : Nat
  wing : Nat
  isIdentity : Bool
  deriving DecidableEq

/-- Structural identity: flag set, sole input is the output,
zero cost.  The name is not consulted (OP-02 shape). -/
def IsStructuralIdentity {C : Type} (op : Op C) : Prop :=
  op.isIdentity = true ∧ op.inputs = [op.output] ∧ op.cost = 0

/-- Prefix spoofing fails: an `id_`-named operation with wrong
fields is not an identity. -/
theorem id_prefix_not_identity {C : Type} (c : C) :
    ¬ IsStructuralIdentity
      (⟨"id_spoof", [c, c], c, 0, 0, true⟩ : Op C) := by
  rintro ⟨-, h, -⟩
  have hl := congrArg List.length h
  simp at hl

/-- A structurally sound identity is one whatever its name. -/
theorem identity_name_irrelevant {C : Type} (c : C) (n : String) :
    IsStructuralIdentity (⟨n, [c], c, 0, 0, true⟩ : Op C) :=
  ⟨rfl, rfl, rfl⟩

/-- Plug `u` into input slot `i` of `t` at signature level:
splice `u`'s inputs in place of the slot, keep `t`'s output,
add costs once.  Refuses (returns `none`) out of range or on
colour mismatch. -/
def plug {C : Type} [DecidableEq C] (t u : Op C) (i : Nat) :
    Option (Op C) :=
  if h : i < t.inputs.length then
    if u.output = t.inputs[i] then
      some { t with
        inputs := t.inputs.take i ++ u.inputs ++ t.inputs.drop (i + 1)
        cost := t.cost + u.cost }
    else none
  else none

theorem plug_eq_of_match {C : Type} [DecidableEq C] {t u : Op C}
    {i : Nat} (hi : i < t.inputs.length)
    (hm : u.output = t.inputs[i]) :
    plug t u i = some { t with
      inputs := t.inputs.take i ++ u.inputs ++ t.inputs.drop (i + 1)
      cost := t.cost + u.cost } := by
  unfold plug
  rw [dif_pos hi, if_pos hm]

theorem plug_some_iff {C : Type} [DecidableEq C] (t u : Op C) (i : Nat) :
    (∃ v, plug t u i = some v) ↔
    ∃ h : i < t.inputs.length, u.output = t.inputs[i] := by
  constructor
  · rintro ⟨v, hv⟩
    by_cases hi : i < t.inputs.length
    · by_cases hm : u.output = t.inputs[i]
      · exact ⟨hi, hm⟩
      · unfold plug at hv
        rw [dif_pos hi, if_neg hm] at hv
        cases hv
    · unfold plug at hv
      rw [dif_neg hi] at hv
      cases hv
  · rintro ⟨hi, hm⟩
    exact ⟨_, plug_eq_of_match hi hm⟩

theorem plug_none_of_out_of_range {C : Type} [DecidableEq C]
    (t u : Op C) (i : Nat) (h : t.inputs.length ≤ i) :
    plug t u i = none := by
  unfold plug
  rw [dif_neg (Nat.not_lt.mpr h)]

theorem plug_fields {C : Type} [DecidableEq C] {t u v : Op C}
    {i : Nat} (h : plug t u i = some v) :
    v.output = t.output ∧ v.cost = t.cost + u.cost ∧
    v.wing = t.wing ∧
    v.inputs = t.inputs.take i ++ u.inputs ++ t.inputs.drop (i + 1) ∧
    ∃ hi : i < t.inputs.length, u.output = t.inputs[i] := by
  obtain ⟨hi, hm⟩ := (plug_some_iff t u i).mp ⟨v, h⟩
  rw [plug_eq_of_match hi hm] at h
  injection h with h
  have hv : v = { t with
      inputs := t.inputs.take i ++ u.inputs ++ t.inputs.drop (i + 1)
      cost := t.cost + u.cost } := h.symm
  subst hv
  exact ⟨rfl, rfl, rfl, rfl, hi, hm⟩

theorem plug_output {C : Type} [DecidableEq C] {t u v : Op C}
    {i : Nat} (h : plug t u i = some v) : v.output = t.output :=
  (plug_fields h).1

theorem plug_cost_add {C : Type} [DecidableEq C] {t u v : Op C}
    {i : Nat} (h : plug t u i = some v) :
    v.cost = t.cost + u.cost := (plug_fields h).2.1

theorem plug_inputs_length {C : Type} [DecidableEq C] {t u v : Op C}
    {i : Nat} (h : plug t u i = some v) :
    v.inputs.length = t.inputs.length + u.inputs.length - 1 := by
  obtain ⟨-, -, -, hin, hi, -⟩ := plug_fields h
  rw [hin]
  simp [List.length_append, List.length_take, List.length_drop,
    Nat.min_eq_left (Nat.le_of_lt hi)]
  omega

/-- Nullary plug removes the slot and adds no inputs. -/
theorem plug_nullary_length {C : Type} [DecidableEq C]
    {t u v : Op C} {i : Nat} (hu : u.inputs = [])
    (h : plug t u i = some v) :
    v.inputs.length = t.inputs.length - 1 := by
  have := plug_inputs_length h
  rw [hu] at this
  simpa using this

/-- Plugging a structural identity into a matching slot leaves
the input signature unchanged (unit law at signature level;
tree-level unit under normalize is OP-05, external). -/
theorem plug_identity_inputs {C : Type} [DecidableEq C]
    {t u v : Op C} {i : Nat} (hu : IsStructuralIdentity u)
    (h : plug t u i = some v) : v.inputs = t.inputs := by
  obtain ⟨-, -, -, hin, hi, hm⟩ := plug_fields h
  rw [hin, hu.2.1, hm]
  have h1 : t.inputs.drop i = t.inputs[i] :: t.inputs.drop (i + 1) :=
    List.drop_eq_getElem_cons hi
  have h2 : t.inputs.take i ++ t.inputs.drop i = t.inputs :=
    List.take_append_drop i t.inputs
  rw [h1] at h2
  simp

/-- Checker form of plugging: refusal codes distinguish slot
range from colour mismatch (OP-04 shape). -/
def graftCheck {C : Type} [DecidableEq C] (t u : Op C) (i : Nat) :
    Except Refusal (Op C) :=
  if hi : i < t.inputs.length then
    if u.output = t.inputs[i] then
      match plug t u i with
      | some v => .ok v
      | none => .error .colourMismatch
    else .error .colourMismatch
  else .error .slotOutOfRange

theorem graftCheck_out_of_range {C : Type} [DecidableEq C]
    (t u : Op C) (i : Nat) (h : t.inputs.length ≤ i) :
    graftCheck t u i = .error .slotOutOfRange := by
  unfold graftCheck
  rw [dif_neg (Nat.not_lt.mpr h)]

theorem graftCheck_mismatch {C : Type} [DecidableEq C]
    (t u : Op C) (i : Nat) (hi : i < t.inputs.length)
    (hm : u.output ≠ t.inputs[i]) :
    graftCheck t u i = .error .colourMismatch := by
  unfold graftCheck
  rw [dif_pos hi, if_neg hm]

theorem graftCheck_ok_iff {C : Type} [DecidableEq C]
    (t u : Op C) (i : Nat) :
    (∃ v, graftCheck t u i = .ok v) ↔
    ∃ h : i < t.inputs.length, u.output = t.inputs[i] := by
  constructor
  · intro h
    unfold graftCheck at h
    by_cases hi : i < t.inputs.length
    · rw [dif_pos hi] at h
      by_cases hm : u.output = t.inputs[i]
      · exact ⟨hi, hm⟩
      · rw [if_neg hm] at h
        obtain ⟨v, hv⟩ := h; cases hv
    · rw [dif_neg hi] at h
      obtain ⟨v, hv⟩ := h; cases hv
  · rintro ⟨hi, hm⟩
    obtain ⟨v, hv⟩ := (plug_some_iff t u i).mpr ⟨hi, hm⟩
    refine ⟨v, ?_⟩
    unfold graftCheck
    rw [dif_pos hi, if_pos hm, hv]

/-- Single-colour degenerate case: every in-range plug matches. -/
theorem single_colour_always_matches (t u : Op Unit) (i : Nat)
    (hi : i < t.inputs.length) :
    ∃ v, graftCheck t u i = .ok v :=
  (graftCheck_ok_iff t u i).mpr ⟨hi, Subsingleton.elim _ _⟩

/-- Empty interface: no slot exists, every plug is refused. -/
theorem empty_interface_refuses {C : Type} [DecidableEq C]
    (t u : Op C) (ht : t.inputs = []) (i : Nat) :
    graftCheck t u i = .error .slotOutOfRange :=
  graftCheck_out_of_range t u i (by rw [ht]; simp)

/-! ## 5. Associativity: strict where stated, quotient where not -/

/-- Unary signature composition is strictly associative where
defined: colour matching is transitive through the middle. -/
theorem unary_match_trans {C : Type} {a b c : C}
    (h₁ : a = b) (h₂ : b = c) : a = c := h₁.trans h₂

/-- Abstract tree syntax for the quotient countermodel. -/
inductive Tree
  | leaf (n : Nat)
  | graft (a b : Tree)
  deriving DecidableEq

def Tree.size : Tree → Nat
  | .leaf _ => 1
  | .graft a b => a.size + b.size + 1

/-- Adjacent idempotent reduction `A ∘ A = A` (WOL-OP-03 shape)
is a quotient identification, not strict tree equality. -/
theorem idempotent_quotient_not_strict (a : Tree) :
    Tree.graft a a ≠ a := by
  intro h
  have hs : (Tree.graft a a).size = a.size := by rw [h]
  simp [Tree.size] at hs
  omega

/-! ## 6. Wing confinement and residual closure (OP-10/OP-11 shape) -/

/-- Slice checker: plugging across wings is refused. -/
def sliceCheck {C : Type} [DecidableEq C] (t u : Op C) (i : Nat) :
    Except Refusal (Op C) :=
  if t.wing = u.wing then graftCheck t u i
  else .error .sliceViolation

theorem sliceCheck_escape_refused {C : Type} [DecidableEq C]
    (t u : Op C) (i : Nat) (h : t.wing ≠ u.wing) :
    sliceCheck t u i = .error .sliceViolation := by
  unfold sliceCheck
  rw [if_neg h]

theorem plug_wing {C : Type} [DecidableEq C] {t u v : Op C}
    {i : Nat} (h : plug t u i = some v) : v.wing = t.wing :=
  (plug_fields h).2.2.1

/-- Non-positive residuals close under plugging (additive,
single-counted at signature level). -/
theorem residual_closure {dt du : Int} (ht : dt ≤ 0) (hu : du ≤ 0) :
    dt + du ≤ 0 := by omega

theorem residual_positive_detected {dt du : Int}
    (h : 0 < dt + du) : 0 < dt ∨ 0 < du := by omega

/-! ## 7. Colour matching versus fidelity

Matching colours license composition; they do not prove the
composite preserves a protected query.  Preservation is piece
1's `run_preserves`, cited not reproved. -/

/-- A colour-matched step can still flip the protected query:
matching does not imply fidelity. -/
theorem match_not_fidelity :
    ¬ StepPreserves (fun b : Bool => b) (fun b => some (!b)) := by
  intro h
  exact Bool.noConfusion (h true false rfl)

/-- Fidelity of every step does imply pipeline fidelity, by
piece 1's theorem; colour data plays no role in that proof. -/
theorem fidelity_pipeline {X Y : Type} (Q : X → Y)
    (steps : List (X → Option X)) (x y : X)
    (hsteps : ∀ f ∈ steps, StepPreserves Q f)
    (hrun : run steps x = some y) : Q y = Q x :=
  run_preserves Q steps x y hsteps hrun

/-! ## 8. Discovery, compilation, admission (018 ownership split)

Discovery and successful compilation do not admit execution;
a registered-but-unexecuted channel is refused.  Admission
requires executed, bound evidence. -/

structure Evidence where
  discovered : Bool
  compiled : Bool
  executed : Bool
  bound : Bool
  deriving DecidableEq

def admissionCheck (e : Evidence) : Except Refusal Unit :=
  if e.executed && e.bound then .ok () else .error .notAdmitted

theorem admission_requires_executed {e : Evidence}
    (h : admissionCheck e = .ok ()) : e.executed = true ∧ e.bound = true := by
  unfold admissionCheck at h
  by_cases hc : e.executed && e.bound
  · rw [if_pos hc] at h
    exact ⟨by cases hx : e.executed <;> simp_all, by cases hb : e.bound <;> simp_all⟩
  · rw [if_neg hc] at h; cases h

/-- Discovered and compiled, but unexecuted: refused. -/
theorem discovered_compiled_not_admitted :
    admissionCheck ⟨true, true, false, true⟩ = .error .notAdmitted := rfl

/-- Executed but unbound (provenance-only): refused. -/
theorem executed_unbound_not_admitted :
    admissionCheck ⟨true, true, true, false⟩ = .error .notAdmitted := rfl

theorem admission_ok_iff (e : Evidence) :
    admissionCheck e = .ok () ↔ e.executed = true ∧ e.bound = true := by
  constructor
  · exact admission_requires_executed
  · rintro ⟨h1, h2⟩
    unfold admissionCheck
    rw [if_pos (by rw [h1, h2]; rfl)]

/-! ## 9. The 018 six-step trace and disposition -/

inductive DdcStep
  | capture | observe | evaluate | incorporate | disposition | terminal
  deriving DecidableEq, Repr

/-- The declared trace C, R, E, I, M, T.  No descent law is
inferred from the six letters (018 §3). -/
def declaredTrace : List DdcStep :=
  [.capture, .observe, .evaluate, .incorporate, .disposition, .terminal]

def traceCheck (steps : List DdcStep) : Bool :=
  steps == declaredTrace

theorem traceCheck_sound_complete (steps : List DdcStep) :
    traceCheck steps = true ↔ steps = declaredTrace := by
  unfold traceCheck
  exact beq_iff_eq

theorem trace_missing_step_refused :
    traceCheck [.capture, .observe, .evaluate, .incorporate,
      .terminal] = false := by decide

theorem trace_reordered_refused :
    traceCheck [.observe, .capture, .evaluate, .incorporate,
      .disposition, .terminal] = false := by decide

inductive Disposition
  | repaired | partialImprovement | ineffective | regression | refused
  | noRepairNeeded
  deriving DecidableEq, Repr

/-- One check outcome, bound to the identity of the check that
produced it.  Identity binding is the design choice here
(review remediation, PR #1276): equal-length `Bool` vectors
cannot detect a changed, dropped, duplicated, or reordered
check set, and a missing verification result must refuse
rather than pass vacuously. -/
structure CheckOutcome where
  id : Nat
  pass : Bool
deriving DecidableEq, Repr

/-- No duplicate check identities (core-only; `List.dedup`
is not in Lean core). -/
def idsUnique : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && idsUnique xs

/-- Disposition from baseline and post-patch check outcomes,
018 §3 step M shape, fail-closed: empty check set, duplicate
check identities, or any identity mismatch (missing, extra,
or reordered checks) is `refused`; regression (a previously
passing check now failing) takes precedence over every
success disposition; a baseline already passing with no
regression needs no repair; a passing post-state after a
failing baseline with no regression is a repair. -/
def disposition (before after : List CheckOutcome) : Disposition :=
  if before.isEmpty then .refused
  else if idsUnique (before.map CheckOutcome.id) = false then .refused
  else if before.map CheckOutcome.id ≠ after.map CheckOutcome.id then .refused
  else if (before.zip after).any
      (fun p => p.1.pass && Bool.not p.2.pass) then .regression
  else if before.all (fun o => o.pass) then .noRepairNeeded
  else if after.all (fun o => o.pass) then .repaired
  else if (before.zip after).any
      (fun p => Bool.not p.1.pass && p.2.pass) then .partialImprovement
  else .ineffective

/-- The 018 worked example shape: exits `[1,0]` then `[0,0]`
on checks 0,1, repairs while preserving the negative
control. -/
theorem worked_example_repaired :
    disposition [⟨0, false⟩, ⟨1, true⟩] [⟨0, true⟩, ⟨1, true⟩]
      = .repaired := by decide

theorem control_regression_detected :
    disposition [⟨0, false⟩, ⟨1, true⟩] [⟨0, true⟩, ⟨1, false⟩]
      = .regression := by decide

theorem baseline_passing_no_repair :
    disposition [⟨0, true⟩, ⟨1, true⟩] [⟨0, true⟩, ⟨1, true⟩]
      = .noRepairNeeded := by decide

theorem ineffective_detected :
    disposition [⟨0, false⟩, ⟨1, true⟩] [⟨0, false⟩, ⟨1, true⟩]
      = .ineffective := by decide

/-- Review counterexample 1: missing post-patch results refuse;
vacuous truth over an empty after-vector is not a repair. -/
theorem disposition_missing_after_refused :
    disposition [⟨0, false⟩, ⟨1, true⟩] [] = .refused := by decide

/-- Review counterexample 2: a dropped check refuses even when
the surviving result passes. -/
theorem disposition_dropped_check_refused :
    disposition [⟨0, false⟩, ⟨1, true⟩] [⟨0, true⟩]
      = .refused := by decide

/-- Review counterexample 3: regression takes precedence over
a passing baseline. -/
theorem disposition_baseline_regression :
    disposition [⟨0, true⟩, ⟨1, true⟩] [⟨0, true⟩, ⟨1, false⟩]
      = .regression := by decide

theorem disposition_empty_refused :
    disposition [] [] = .refused := by decide

theorem disposition_extra_check_refused :
    disposition [⟨0, false⟩] [⟨0, true⟩, ⟨1, true⟩]
      = .refused := by decide

theorem disposition_reordered_checks_refused :
    disposition [⟨0, false⟩, ⟨1, true⟩] [⟨1, true⟩, ⟨0, true⟩]
      = .refused := by decide

theorem disposition_duplicate_id_refused :
    disposition [⟨0, false⟩, ⟨0, true⟩] [⟨0, true⟩, ⟨0, true⟩]
      = .refused := by decide

/-- General mismatch refusal: any identity-list mismatch
refuses, whatever the pass values. -/
theorem disposition_id_mismatch_refused
    {before after : List CheckOutcome}
    (hne : before ≠ [])
    (hdedup : idsUnique (before.map CheckOutcome.id) = true)
    (hmis : before.map CheckOutcome.id
      ≠ after.map CheckOutcome.id) :
    disposition before after = .refused := by
  unfold disposition
  rw [if_neg (by simp [List.isEmpty_iff, hne]),
    if_neg (by simp [hdedup]), if_pos hmis]

/-- General regression precedence: on a well-formed matched
check set, any previously passing check now failing yields
`regression`, ahead of `noRepairNeeded` and `repaired`. -/
theorem disposition_regression_precedence
    {before after : List CheckOutcome}
    (hne : before ≠ [])
    (hdedup : idsUnique (before.map CheckOutcome.id) = true)
    (hmatch : before.map CheckOutcome.id
      = after.map CheckOutcome.id)
    (hreg : (before.zip after).any
      (fun p => p.1.pass && Bool.not p.2.pass) = true) :
    disposition before after = .regression := by
  unfold disposition
  rw [if_neg (by simp [List.isEmpty_iff, hne]),
    if_neg (by simp [hdedup]), if_neg (by simp [hmatch]),
    if_pos hreg]

/-- A `repaired` disposition does not construct source
application or production admission: those are separate fields
the disposition function cannot see (018 §3 step T). -/
theorem repaired_not_admission :
    disposition [⟨0, false⟩, ⟨1, true⟩] [⟨0, true⟩, ⟨1, true⟩]
      = .repaired ∧
    admissionCheck ⟨true, true, false, false⟩ = .error .notAdmitted :=
  ⟨worked_example_repaired, rfl⟩

/-- Candidate identity versus request digest: same patch under
different checks is a different request (018 §2).  Abstractly,
pairing is injective in each coordinate separately. -/
theorem request_identity_separates {P R : Type} {p : P} {r₁ r₂ : R}
    (h : r₁ ≠ r₂) : (p, r₁) ≠ (p, r₂) :=
  fun hcon => h (Prod.ext_iff.mp hcon).2

end Aleph.Discovery.Pfp

-- Axiom audit (piece 9): reported in RECEIPT.md.
#print axioms Aleph.Discovery.Pfp.base_refines_self
#print axioms Aleph.Discovery.Pfp.sub_refines_its_base
#print axioms Aleph.Discovery.Pfp.sub_not_refines_other_base
#print axioms Aleph.Discovery.Pfp.erasure_not_injective
#print axioms Aleph.Discovery.Pfp.refinesPort_refl
#print axioms Aleph.Discovery.Pfp.sub_refinesPort_base
#print axioms Aleph.Discovery.Pfp.base_not_refinesPort_sub
#print axioms Aleph.Discovery.Pfp.refinesPort_trans
#print axioms Aleph.Discovery.Pfp.refinesPort_antisymm
#print axioms Aleph.Discovery.Pfp.checkBase_accepts_base
#print axioms Aleph.Discovery.Pfp.checkExactSub_refuses_base
#print axioms Aleph.Discovery.Pfp.checkers_disagree_on_base
#print axioms Aleph.Discovery.Pfp.swap_passes_base_fails_exact
#print axioms Aleph.Discovery.Pfp.checkExactSub_accepts_exact
#print axioms Aleph.Discovery.Pfp.checkExactSub_ok_iff
#print axioms Aleph.Discovery.Pfp.checkBase_ok_iff
#print axioms Aleph.Discovery.Pfp.settled_conventions_disagree_on_unlisted
#print axioms Aleph.Discovery.Pfp.settled_both_refuse_unlisted
#print axioms Aleph.Discovery.Pfp.facet_order_disagrees
#print axioms Aleph.Discovery.Pfp.facet_exact_accepted
#print axioms Aleph.Discovery.Pfp.id_prefix_not_identity
#print axioms Aleph.Discovery.Pfp.identity_name_irrelevant
#print axioms Aleph.Discovery.Pfp.plug_eq_of_match
#print axioms Aleph.Discovery.Pfp.plug_fields
#print axioms Aleph.Discovery.Pfp.plug_some_iff
#print axioms Aleph.Discovery.Pfp.plug_none_of_out_of_range
#print axioms Aleph.Discovery.Pfp.plug_output
#print axioms Aleph.Discovery.Pfp.plug_cost_add
#print axioms Aleph.Discovery.Pfp.plug_inputs_length
#print axioms Aleph.Discovery.Pfp.plug_nullary_length
#print axioms Aleph.Discovery.Pfp.plug_identity_inputs
#print axioms Aleph.Discovery.Pfp.graftCheck_out_of_range
#print axioms Aleph.Discovery.Pfp.graftCheck_mismatch
#print axioms Aleph.Discovery.Pfp.graftCheck_ok_iff
#print axioms Aleph.Discovery.Pfp.single_colour_always_matches
#print axioms Aleph.Discovery.Pfp.empty_interface_refuses
#print axioms Aleph.Discovery.Pfp.unary_match_trans
#print axioms Aleph.Discovery.Pfp.idempotent_quotient_not_strict
#print axioms Aleph.Discovery.Pfp.sliceCheck_escape_refused
#print axioms Aleph.Discovery.Pfp.plug_wing
#print axioms Aleph.Discovery.Pfp.residual_closure
#print axioms Aleph.Discovery.Pfp.residual_positive_detected
#print axioms Aleph.Discovery.Pfp.match_not_fidelity
#print axioms Aleph.Discovery.Pfp.fidelity_pipeline
#print axioms Aleph.Discovery.Pfp.admission_requires_executed
#print axioms Aleph.Discovery.Pfp.discovered_compiled_not_admitted
#print axioms Aleph.Discovery.Pfp.executed_unbound_not_admitted
#print axioms Aleph.Discovery.Pfp.admission_ok_iff
#print axioms Aleph.Discovery.Pfp.traceCheck_sound_complete
#print axioms Aleph.Discovery.Pfp.trace_missing_step_refused
#print axioms Aleph.Discovery.Pfp.trace_reordered_refused
#print axioms Aleph.Discovery.Pfp.worked_example_repaired
#print axioms Aleph.Discovery.Pfp.control_regression_detected
#print axioms Aleph.Discovery.Pfp.baseline_passing_no_repair
#print axioms Aleph.Discovery.Pfp.ineffective_detected
#print axioms Aleph.Discovery.Pfp.repaired_not_admission
#print axioms Aleph.Discovery.Pfp.request_identity_separates
#print axioms Aleph.Discovery.Pfp.disposition_missing_after_refused
#print axioms Aleph.Discovery.Pfp.disposition_dropped_check_refused
#print axioms Aleph.Discovery.Pfp.disposition_baseline_regression
#print axioms Aleph.Discovery.Pfp.disposition_empty_refused
#print axioms Aleph.Discovery.Pfp.disposition_extra_check_refused
#print axioms Aleph.Discovery.Pfp.disposition_reordered_checks_refused
#print axioms Aleph.Discovery.Pfp.disposition_duplicate_id_refused
#print axioms Aleph.Discovery.Pfp.disposition_id_mismatch_refused
#print axioms Aleph.Discovery.Pfp.disposition_regression_precedence
