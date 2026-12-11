/-!
# Aleph.«0.2.5.0.8.FourStartingPoints»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/FourStartingPoints.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/
/-!
# Eschaton: working proof of concept

Four candidate starting presentations share small proofs and explicit adapters.
Their numbers are research identifiers, not a necessary order of emergence.
R1: structural relation; R2: partial observation; R3: unary register;
R4: evidence whose selected readout may not survive existence erasure.

All statements are hosted in Lean. Sorts, variables, propositions, functions,
equality/substitution, and (for R4) proof irrelevance are supplied framework.
No declaration identifies this framework, a finite model, or an interface with
the uniquely correct U₀. Positive examples and failed overclaims coexist here.
-/

universe u v w

namespace Eschaton.Kernel

/-- Shared proof machinery; no ontology is selected by this predicate. -/
theorem ne_of_status {S : Sort u} {P : S → Prop} {a b : S}
    (ha : P a) (hb : ¬ P b) : a ≠ b := by
  intro same
  cases same
  exact hb ha

def Preserves {S : Sort u} {T : Sort v}
    (A : S → Prop) (B : T → Prop) (f : S → T) : Prop :=
  ∀ {s}, A s → B (f s)

def Compatible {S : Sort u} (A N : S → Prop) : Prop :=
  ∀ s, A s → N s → False

theorem refused_image_blocks_preservation
    {S : Sort u} {T : Sort v} {A : S → Prop} {B N : T → Prop}
    {f : S → T} {s : S}
    (compatible : Compatible B N) (ha : A s) (hn : N (f s)) :
    ¬ Preserves A B f :=
  fun preserves => compatible (f s) (preserves ha) hn

end Eschaton.Kernel

/-! ## R1: relation support and a local diagonal refusal -/

namespace Eschaton.Relation

def Irreflexive {X : Sort u} (R : X → X → Prop) : Prop :=
  ∀ x, ¬ R x x

def Symmetric {X : Sort u} (R : X → X → Prop) : Prop :=
  ∀ x y, R x y → R y x

def Cotransitive {X : Sort u} (R : X → X → Prop) : Prop :=
  ∀ x z, R x z → ∀ y, R x y ∨ R y z

theorem ne_of_local_refusal {X : Sort u} {R : X → X → Prop} {a b : X}
    (h : R a b) (hn : ¬ R a a) : a ≠ b :=
  fun same => Kernel.ne_of_status h hn same.symm

theorem ne_of_irreflexive {X : Sort u} {R : X → X → Prop} {a b : X}
    (hi : Irreflexive R) (h : R a b) : a ≠ b :=
  ne_of_local_refusal h (hi a)

theorem image_ne_of_preservation
    {X : Sort u} {Y : Sort v} {R : X → X → Prop} {S : Y → Y → Prop}
    {f : X → Y} {a b : X} (h : R a b)
    (preserves : ∀ x y, R x y → S (f x) (f y))
    (refuses : ¬ S (f a) (f a)) : f a ≠ f b :=
  ne_of_local_refusal (preserves a b h) refuses

/-- Existential image retains support, not the original incidence data. -/
def Push {X : Sort u} {Y : Sort v} (R : X → X → Prop) (f : X → Y)
    (y z : Y) : Prop :=
  ∃ a b, R a b ∧ f a = y ∧ f b = z

theorem pushed_witness {X : Sort u} {Y : Sort v} {R : X → X → Prop}
    (f : X → Y) {a b : X} (h : R a b) : Push R f (f a) (f b) :=
  ⟨a, b, h, rfl, rfl⟩

theorem merger_retains_loop {X : Sort u} {Y : Sort v} {R : X → X → Prop}
    (f : X → Y) {a b : X} (h : R a b) (same : f a = f b) :
    Push R f (f a) (f a) :=
  ⟨a, b, h, rfl, same.symm⟩

/-- Certified logical nonrelation is stronger than a missing receipt. -/
def Nonrelated {X : Sort u} (R : X → X → Prop) (x y : X) : Prop := ¬ R x y

theorem nonrelated_refl {X : Sort u} {R : X → X → Prop}
    (h : Irreflexive R) (x : X) : Nonrelated R x x := h x

theorem nonrelated_symm {X : Sort u} {R : X → X → Prop}
    (h : Symmetric R) {x y : X} (hxy : Nonrelated R x y) : Nonrelated R y x :=
  fun hyx => hxy (h y x hyx)

theorem nonrelated_trans {X : Sort u} {R : X → X → Prop}
    (h : Cotransitive R) {x y z : X}
    (hxy : Nonrelated R x y) (hyz : Nonrelated R y z) : Nonrelated R x z :=
  fun hxz => (h x z hxz y).elim hxy hyz

end Eschaton.Relation

/-! ## R2: partial observation and a specified recovery task -/

namespace Eschaton.Observation

variable {X : Sort u} {V : Sort v} {P : Sort w}

def SingleValued (Observe : X → V → Prop) : Prop :=
  ∀ {x v₁ v₂}, Observe x v₁ → Observe x v₂ → v₁ = v₂

def Total (Observe : X → V → Prop) : Prop := ∀ x, ∃ v, Observe x v

/-- One-way retention of supplied observations, not exact reconstruction.
Formal evidence is not a claim that a physical probe was executed. -/
def Recovers (Observe : X → V → Prop) (encode : X → P)
    (Decode : P → V → Prop) : Prop :=
  ∀ {x v}, Observe x v → Decode (encode x) v

theorem no_recovery_of_collision
    {Observe : X → V → Prop} {encode : X → P} {Decode : P → V → Prop}
    (single : SingleValued Decode) {x y : X} {v₁ v₂ : V}
    (same : encode x = encode y)
    (hx : Observe x v₁) (hy : Observe y v₂) (different : v₁ ≠ v₂) :
    ¬ Recovers Observe encode Decode := by
  intro recover
  have second : Decode (encode x) v₂ := by
    rw [same]
    exact recover hy
  exact different (single (recover hx) second)

/-- Source single-valuedness suffices to turn output contrast into input separation. -/
theorem inputs_ne_of_observed_difference
    {Observe : X → V → Prop} (single : SingleValued Observe)
    {x y : X} {v₁ v₂ : V}
    (hx : Observe x v₁) (hy : Observe y v₂) (different : v₁ ≠ v₂) : x ≠ y :=
  Kernel.ne_of_status (P := fun z => Observe z v₁) hx
    (fun h => different (single h hy))

/-- Existential separation forgets which output claims supplied the contrast. -/
def Separates (Observe : X → V → Prop) (x y : X) : Prop :=
  ∃ v₁ v₂, Observe x v₁ ∧ Observe y v₂ ∧ v₁ ≠ v₂

theorem separates_symmetric (Observe : X → V → Prop) :
    Relation.Symmetric (Separates Observe) := by
  intro x y h
  rcases h with ⟨v₁, v₂, hx, hy, different⟩
  exact ⟨v₂, v₁, hy, hx, fun same => different same.symm⟩

theorem separates_irreflexive {Observe : X → V → Prop}
    (single : SingleValued Observe) : Relation.Irreflexive (Separates Observe) := by
  intro x h
  rcases h with ⟨v₁, v₂, hx, hy, different⟩
  exact different (single hx hy)

def Graph (f : X → V) : X → V → Prop := fun x v => f x = v

theorem graph_singleValued (f : X → V) : SingleValued (Graph f) :=
  fun h₁ h₂ => h₁.symm.trans h₂

theorem graph_total (f : X → V) : Total (Graph f) := fun x => ⟨f x, rfl⟩

theorem graph_recovers_iff (encode : X → P) (readout : X → V) (decode : P → V) :
    Recovers (Graph readout) encode (Graph decode) ↔
      ∀ x, decode (encode x) = readout x := by
  constructor
  · intro h x
    exact h (x := x) (v := readout x) rfl
  · intro h x v hv
    exact (h x).trans hv

/-- Checked specialization: reuse partial recovery through function graphs. -/
theorem no_decoder_of_collision (encode : X → P) (readout : X → V)
    {x y : X} (same : encode x = encode y) (different : readout x ≠ readout y) :
    ¬ ∃ decode : P → V, ∀ z, decode (encode z) = readout z := by
  intro h
  rcases h with ⟨decode, recovery⟩
  exact no_recovery_of_collision
    (Observe := Graph readout) (encode := encode) (Decode := Graph decode)
    (graph_singleValued decode) same
    (show Graph readout x (readout x) from rfl)
    (show Graph readout y (readout y) from rfl) different
    ((graph_recovers_iff encode readout decode).mpr recovery)

end Eschaton.Observation

namespace Eschaton.Kernel

/-- Shared functional collision API, implemented by the checked graph adapter. -/
theorem no_decoder {X : Sort u} {P : Sort v} {V : Sort w}
    (encode : X → P) (readout : X → V) {x y : X}
    (same : encode x = encode y) (different : readout x ≠ readout y) :
    ¬ ∃ decode : P → V, ∀ z, decode (encode z) = readout z :=
  Observation.no_decoder_of_collision encode readout same different

end Eschaton.Kernel


/-! R3: a unary register experiment. The register, generator, operation and
status predicates are supplied. Neither iteration laws nor relata are derived. -/

namespace Eschaton.Register

universe uRegister

theorem moved_of_refusal {R : Sort uRegister} {Live : R → Prop}
    {kappa : R → R} {start : R}
    (live : Live start) (refused : ¬ Live (kappa start)) :
    start ≠ kappa start :=
  Kernel.ne_of_status live refused

/-- Positive nullity is a stronger supplied premise, not a name for silence. -/
theorem moved_of_null {R : Sort uRegister} {Live Null : R → Prop}
    {kappa : R → R} {start : R}
    (live : Live start) (null : Null (kappa start))
    (incompatible : ∀ r, Live r → Null r → False) :
    start ≠ kappa start :=
  moved_of_refusal live (fun h => incompatible _ h null)

end Eschaton.Register

/-! R4: proof-relevant evidence and its existence projection. `E` is supplied
as a Type; the query names the information required by this particular task.
The projection below erases evidence distinctions by Lean's proof irrelevance.
This does not assert that arbitrary evidence labels are primitive differences. -/

namespace Eschaton.Evidence

universe uEvidence vEvidence

theorem support {E : Type uEvidence} (e : E) : Nonempty E := ⟨e⟩

theorem support_equal {E : Type uEvidence} (a b : E) :
    support a = support b :=
  Subsingleton.elim _ _

/-- A varying requested answer cannot factor through evidence existence. -/
theorem no_query_decoder {E : Type uEvidence} {V : Sort vEvidence}
    (query : E → V) {a b : E} (different : query a ≠ query b) :
    ¬ ∃ decode : Nonempty E → V, ∀ e, decode (support e) = query e :=
  Kernel.no_decoder support query (support_equal a b) different

/-- With a supplied reference witness, exactly constant queries survive this
projection. No choice or reconstruction of all evidence is claimed. -/
theorem factors_iff_constant {E : Type uEvidence} {V : Sort vEvidence}
    (query : E → V) (reference : E) :
    (∃ decode : Nonempty E → V, ∀ e, decode (support e) = query e) ↔
      (∀ e, query e = query reference) := by
  constructor
  · intro h
    cases h with
    | intro decode recovery =>
      intro e
      calc
        query e = decode (support e) := (recovery e).symm
        _ = decode (support reference) := congrArg decode (support_equal e reference)
        _ = query reference := recovery reference
  · intro constant
    exact ⟨fun _ => query reference, fun e => (constant e).symm⟩

/-! A row lists one available probe's fixed-sign answers at the two positions.
The family supplies all allowed rows. Membership ignores probe order and multiplicity. -/
namespace ProbeExchange

abbrev Row := Bool × Bool
abbrev Panel := List Row

def one : Panel := [(true, false)]
def two : Panel := [(true, false), (false, true)]

def answer (r : Row) (pos : Bool) : Bool := if pos then r.2 else r.1

def separates (family : Panel) (x y : Bool) : Bool :=
  family.any fun r => answer r x != answer r y

/-- The four entries follow the order 00, 01, 10, 11. -/
def edgeReport (family : Panel) : Bool × Bool × Bool × Bool :=
  (separates family false false, separates family false true,
   separates family true false, separates family true true)

/-- Position exchange sends (a,b) to (b,a), an involution with signs fixed. -/
def permitsExchange (family : Panel) : Bool :=
  family.all fun r => family.contains (r.2, r.1)

theorem permitsExchange_iff (family : Panel) :
    permitsExchange family = true ↔ ∀ r ∈ family, (r.2, r.1) ∈ family := by
  simp [permitsExchange]

theorem common_edge :
    edgeReport one = (false, true, true, false) ∧ edgeReport one = edgeReport two :=
  ⟨rfl, rfl⟩

theorem exchange_answers : permitsExchange one = false ∧ permitsExchange two = true :=
  ⟨rfl, rfl⟩

theorem no_exchange_decoder :
    ¬ ∃ d : (Bool × Bool × Bool × Bool) → Bool, ∀ family,
      d (edgeReport family) = permitsExchange family :=
  Kernel.no_decoder edgeReport permitsExchange common_edge.2 (by decide : permitsExchange one ≠ permitsExchange two)

def reverseSigns (r : Row) : Row := (!r.1, !r.2)

/-- Availability of the sign-reversed row for each available probe. -/
def SignClosed (family : Panel) : Prop :=
  ∀ r ∈ family, reverseSigns r ∈ family

/-- Adding each available row with both output signs reversed is an extra permission. -/
def withSignReversal (family : Panel) : Panel :=
  family ++ family.map reverseSigns

theorem sign_reversal_repairs_one : withSignReversal one = two := rfl

/-- Equal answers are fixed by position exchange. Unequal Boolean answers
exchange by reversing both signs. -/
theorem permitsExchange_of_signClosed (family : Panel) (closed : SignClosed family) :
    permitsExchange family = true := by
  apply (permitsExchange_iff family).2
  intro (a, b) available
  cases a <;> cases b
  · exact available
  · exact closed _ available
  · exact closed _ available
  · exact available

theorem withSignReversal_closed (family : Panel) : SignClosed (withSignReversal family) := by
  intro r hr
  rcases List.mem_append.mp hr with original | reversed
  · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨r, original, rfl⟩))
  · obtain ⟨⟨a, b⟩, original, rfl⟩ := List.mem_map.mp reversed
    apply List.mem_append.mpr
    exact Or.inl (by simpa [reverseSigns] using original)

theorem completedPanel_permitsExchange (family : Panel) :
    permitsExchange (withSignReversal family) = true :=
  permitsExchange_of_signClosed _ (withSignReversal_closed family)

/-- The constant positive probe is fixed by exchange and lacks its negative. -/
theorem exchange_without_signClosure :
    permitsExchange [(true, true)] = true ∧ ¬ SignClosed [(true, true)] := by
  refine ⟨rfl, ?_⟩
  intro closed
  have impossible := closed (true, true) (by decide)
  exact (by decide : reverseSigns (true, true) ∉ [(true, true)]) impossible

namespace ThreePositions

abbrev Triple := Bool × Bool × Bool

def flipSigns (r : Triple) : Triple := (!r.1, !r.2.1, !r.2.2)
def swapFirstTwo (r : Triple) : Triple := (r.2.1, r.1, r.2.2)

def ClosedUnder (transform : Triple → Triple) (family : List Triple) : Prop :=
  ∀ r ∈ family, transform r ∈ family

/-- Each row gives its answers at the three fixed positions in order. -/
def panel : List Triple := [(true, false, true), (false, true, false)]

theorem signClosed_but_not_exchange :
    ClosedUnder flipSigns panel ∧ ¬ ClosedUnder swapFirstTwo panel := by
  constructor
  · intro r hr
    simp [panel] at hr
    rcases hr with h | h <;> subst r <;> decide
  · intro closed
    have required := closed (true, false, true) (by decide)
    exact (by decide : (false, true, true) ∉ panel) required

theorem signClosure_does_not_force_exchange :
    ¬ ∀ family : List Triple, ClosedUnder flipSigns family → ClosedUnder swapFirstTwo family := by
  intro forces
  exact signClosed_but_not_exchange.2 (forces panel signClosed_but_not_exchange.1)

end ThreePositions

end ProbeExchange

end Eschaton.Evidence

namespace Eschaton.Controls

/-! These Boolean values are finite external controls, not recovered cosmic poles. -/

def registerLive (b : Bool) : Prop := b = false
def registerNull (b : Bool) : Prop := b = true
def registerReset : Bool → Bool := fun _ => true
def registerSwap : Bool → Bool := Bool.not

theorem register_statuses_incompatible (b : Bool)
    (live : registerLive b) (null : registerNull b) : False := by
  have impossible : false = true := live.symm.trans null
  cases impossible

/-- Both operations satisfy the same live-to-null first-step experiment. -/
theorem register_same_first_experiment :
    registerLive false ∧ registerNull (registerReset false) ∧
    registerNull (registerSwap false) ∧
    registerReset false = registerSwap false :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem register_second_steps_differ :
    registerReset (registerReset false) ≠ registerSwap (registerSwap false) := by
  intro impossible
  cases impossible

theorem register_reset_idempotent (b : Bool) :
    registerReset (registerReset b) = registerReset b := rfl

theorem register_reset_not_involutive :
    ¬ (∀ b, registerReset (registerReset b) = b) := by
  intro involutive
  have impossible : true = false := involutive false
  cases impossible

theorem register_swap_involutive (b : Bool) :
    registerSwap (registerSwap b) = b := by
  cases b <;> rfl

theorem register_swap_not_idempotent :
    ¬ (∀ b, registerSwap (registerSwap b) = registerSwap b) := by
  intro idempotent
  have impossible : false = true := idempotent false
  cases impossible

def registerNoNull (_ : Bool) : Prop := False

/-- Even a compatible null predicate may be empty when live status is refused. -/
theorem register_refusal_without_nullity :
    registerLive false ∧ ¬ registerLive (registerSwap false) ∧
    ¬ registerNoNull (registerSwap false) ∧
    (∀ b, registerLive b → registerNoNull b → False) := by
  refine ⟨rfl, ?_, fun h => h, fun _ _ h => h⟩
  intro impossible
  cases impossible

/-- An explicit witness-sensitive query is lost by existence erasure. -/
theorem evidence_bool_query_not_recovered :
    ¬ ∃ decode : Nonempty Bool → Bool,
      ∀ b, decode (Evidence.support b) = b := by
  exact Evidence.no_query_decoder (fun b : Bool => b)
    (a := false) (b := true) (by intro impossible; cases impossible)

/-- A constant query survives the same erasure. -/
theorem evidence_constant_query_recovered :
    ∃ decode : Nonempty Bool → Bool,
      ∀ b : Bool, decode (Evidence.support b) = false :=
  (Evidence.factors_iff_constant (fun _ : Bool => false) false).mpr (fun _ => rfl)

end Eschaton.Controls


/-! Downstream packaging equivalence; no primitive meaning for `U₀` is supplied. -/
namespace Eschaton.Difference

variable {X R V : Type}

structure RawDiff (X R : Type) where
  delta : X → X → R

def ZeroRel (D : RawDiff X R) (Zero : R → Prop) (x y : X) : Prop :=
  Zero (D.delta x y)

structure ZeroLaws (D : RawDiff X R) (Zero : R → Prop) : Prop where
  refl : ∀ x, ZeroRel D Zero x x
  symm : ∀ {x y}, ZeroRel D Zero x y → ZeroRel D Zero y x
  trans : ∀ {x y z}, ZeroRel D Zero x y → ZeroRel D Zero y z → ZeroRel D Zero x z

theorem zeroRel_equivalence (D : RawDiff X R) (Zero : R → Prop)
    (laws : ZeroLaws D Zero) : Equivalence (ZeroRel D Zero) :=
  ⟨laws.refl, laws.symm, laws.trans⟩

/-- The uploaded observer signature, retained here for the packaging comparison. -/
structure LegacyDiffObs (X R : Type) where
  delta : X → X → R
  Zero : R → Prop
  zero_refl : ∀ x, Zero (delta x x)
  zero_symm : ∀ {x y}, Zero (delta x y) → Zero (delta y x)
  zero_trans : ∀ {x y z}, Zero (delta x y) → Zero (delta y z) → Zero (delta x z)

structure SplitDiffObs (X R : Type) where
  raw : RawDiff X R
  Zero : R → Prop
  laws : ZeroLaws raw Zero

def toRaw (O : LegacyDiffObs X R) : RawDiff X R := ⟨O.delta⟩

theorem toLaws (O : LegacyDiffObs X R) : ZeroLaws (toRaw O) O.Zero :=
  ⟨O.zero_refl, O.zero_symm, O.zero_trans⟩

def unpack (O : LegacyDiffObs X R) : SplitDiffObs X R :=
  ⟨toRaw O, O.Zero, toLaws O⟩

def pack (S : SplitDiffObs X R) : LegacyDiffObs X R :=
  ⟨S.raw.delta, S.Zero, S.laws.refl, S.laws.symm, S.laws.trans⟩

/-- Exact equality of the hosted records, including proof fields in `Prop`. -/
theorem pack_unpack (O : LegacyDiffObs X R) : pack (unpack O) = O := by
  cases O
  rfl

theorem unpack_pack (S : SplitDiffObs X R) : unpack (pack S) = S := by
  cases S
  rfl

theorem unpack_zeroRel (O : LegacyDiffObs X R) (x y : X) :
    ZeroRel (unpack O).raw (unpack O).Zero x y ↔ O.Zero (O.delta x y) := Iff.rfl

def kernel (view : X → V) : RawDiff X (V × V) :=
  ⟨fun x y => (view x, view y)⟩

theorem kernelLaws (view : X → V) :
    ZeroLaws (kernel view) (fun p => p.1 = p.2) :=
  ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩

/-- Descent of the full register value is an additional compatibility condition. -/
def DeltaConstant (D : RawDiff X R) (Zero : R → Prop) : Prop :=
  ∀ x x' y y', ZeroRel D Zero x x' → ZeroRel D Zero y y' →
    D.delta x y = D.delta x' y'

end Eschaton.Difference

namespace Eschaton.Controls

def varyingDiff : Difference.RawDiff Bool Bool := ⟨fun x _ => x⟩

def universalZero : Bool → Prop := fun _ => True

theorem varyingDiffZeroLaws : Difference.ZeroLaws varyingDiff universalZero :=
  ⟨fun _ => True.intro, fun _ => True.intro, fun _ _ => True.intro⟩

/-- Every pair is zero-related, yet the full difference value does not descend. -/
theorem zero_equivalence_does_not_force_delta_constant :
    Difference.ZeroLaws varyingDiff universalZero ∧
    ¬ Difference.DeltaConstant varyingDiff universalZero := by
  refine ⟨varyingDiffZeroLaws, ?_⟩
  intro compatible
  have impossible : false = true :=
    compatible false true false false True.intro True.intro
  cases impossible

end Eschaton.Controls



/-!
# Finite calibration models

These are ordinary Lean models for rejecting specific overclaims about the
interfaces. Their carriers, constructors, equality, and propositions are supplied
by the host. None is proposed as a primitive cosmos or a universal independence
result. The finite constructor counts are features of the checks, not foundations.
-/

namespace Eschaton.Controls

/-- Activity alone permits a loop on a singleton. -/
def singletonActive : Unit → Unit → Prop := fun _ _ => True

theorem singleton_active_without_distinct_ends :
    (∃ a b, singletonActive a b) ∧
    ¬ (∃ a b : Unit, a ≠ b) := by
  constructor
  · exact ⟨(), (), True.intro⟩
  · intro h
    cases h with
    | intro a h =>
      cases h with
      | intro b different =>
        cases a
        cases b
        exact different rfl

/-- Excluding every loop does not supply an active pair. -/
def emptyRelation : Unit → Unit → Prop := fun _ _ => False

theorem empty_irreflexive_without_activity :
    Relation.Irreflexive emptyRelation ∧
    ¬ (∃ a b, emptyRelation a b) := by
  constructor
  · intro x impossible
    exact impossible
  · intro h
    cases h with
    | intro a h =>
      cases h with
      | intro b impossible => exact impossible

/-- A finite external control with two linked points and a bystander. -/
inductive Slot where
  | p | q | b

/-- A selected relation. Calling it `recorded` models a record's contents;
this definition supplies no execution history or receipt mechanism. -/
def recorded : Slot → Slot → Prop
  | .p, .p => False
  | .p, .q => True
  | .p, .b => False
  | .q, .p => True
  | .q, .q => False
  | .q, .b => False
  | .b, .p => False
  | .b, .q => False
  | .b, .b => False

theorem recorded_irreflexive : Relation.Irreflexive recorded := by
  intro x impossible
  cases x <;> exact impossible

theorem recorded_symmetric : Relation.Symmetric recorded := by
  intro x y h
  cases x <;> cases y <;> exact h

theorem recorded_active : recorded .p .q := True.intro

/-- Symmetry and irreflexivity do not make this relation cotransitive. -/
theorem recorded_not_cotransitive : ¬ Relation.Cotransitive recorded := by
  intro cotransitive
  cases cotransitive .p .q recorded_active .b with
  | inl impossible => exact impossible
  | inr impossible => exact impossible

/-! Compatible acceptance and refusal need not cover the carrier. -/

def accepted : Slot → Prop
  | .p => True
  | .q => False
  | .b => False

def refused : Slot → Prop
  | .p => False
  | .q => True
  | .b => False

theorem status_compatible : Kernel.Compatible accepted refused := by
  intro x yes no
  cases x with
  | p => exact no
  | q => exact yes
  | b => exact yes

theorem bystander_neither : (¬ accepted .b) ∧ (¬ refused .b) :=
  ⟨fun h => h, fun h => h⟩

/-- Refutes the indicated closed-world rule in this concrete model. -/
theorem nonacceptance_does_not_force_refusal :
    ¬ (∀ x, ¬ accepted x → refused x) :=
  fun complete => complete .b bystander_neither.1

/-- A concrete use of the earlier, judgment-level obstruction theorem. -/
theorem sending_acceptance_to_refusal_blocks_preservation :
    ¬ Kernel.Preserves accepted accepted (fun _ : Slot => Slot.q) :=
  Kernel.refused_image_blocks_preservation
    (s := Slot.p) status_compatible True.intro True.intro

/-! A sound selected subrelation need not inherit semantic cotransitivity. -/

def view : Slot → Bool
  | .p => false
  | .q => true
  | .b => false

def semantic (x y : Slot) : Prop := view x ≠ view y

theorem semantic_cotransitive : Relation.Cotransitive semantic := by
  intro x z different y
  by_cases same : view x = view y
  · exact Or.inr (fun hyz => different (same.trans hyz))
  · exact Or.inl same

theorem recorded_sound : ∀ x y, recorded x y → semantic x y := by
  intro x y h
  cases x <;> cases y <;>
    first
    | exact False.elim h
    | exact (by decide : false ≠ true)
    | exact (by decide : true ≠ false)

theorem semantic_pair_missing_from_record :
    semantic .b .q ∧ ¬ recorded .b .q := by
  constructor
  · exact (by decide : false ≠ true)
  · exact fun h => h

theorem sound_record_need_not_be_cotransitive :
    (∀ x y, recorded x y → semantic x y) ∧
    Relation.Cotransitive semantic ∧
    ¬ Relation.Cotransitive recorded :=
  ⟨recorded_sound, semantic_cotransitive, recorded_not_cotransitive⟩

/-! A partial observation can already obstruct a single-valued decoder. -/

def observed : Slot → Bool → Prop
  | .p, false => True
  | .p, true => False
  | .q, false => False
  | .q, true => True
  | .b, false => False
  | .b, true => False

theorem observed_singleValued : Observation.SingleValued observed := by
  intro x v w hv hw
  cases x <;> cases v <;> cases w <;>
    first | rfl | exact False.elim hv | exact False.elim hw

theorem observed_not_total : ¬ Observation.Total observed := by
  intro total
  cases total .b with
  | intro v impossible =>
    cases v <;> exact impossible

def merge : Slot → Unit := fun _ => ()

/-- Preserving a relation does not prevent a merger when the target allows loops. -/
theorem relation_preservation_can_merge :
    (∀ x y, recorded x y → singletonActive (merge x) (merge y)) ∧
    merge .p = merge .q ∧ (Slot.p ≠ Slot.q) := by
  refine ⟨fun _ _ _ => True.intro, rfl, ?_⟩
  intro impossible
  cases impossible

theorem partial_observations_block_decoder
    (decode : Unit → Bool → Prop)
    (single : Observation.SingleValued decode) :
    ¬ Observation.Recovers observed merge decode := by
  exact Observation.no_recovery_of_collision
    (Observe := observed) (encode := merge) (Decode := decode)
    single (x := Slot.p) (y := Slot.q) (v₁ := false) (v₂ := true)
    rfl True.intro True.intro (by decide : false ≠ true)

/-- If a decoder may report both values, preservation permits the collision. -/
def permissiveDecoder : Unit → Bool → Prop := fun _ _ => True

theorem permissive_decoder_recovers :
    Observation.Recovers observed merge permissiveDecoder :=
  fun _ => True.intro

theorem permissive_decoder_not_singleValued :
    ¬ Observation.SingleValued permissiveDecoder := by
  intro single
  have impossible : false = true :=
    single (x := ()) (v₁ := false) (v₂ := true) True.intro True.intro
  cases impossible

end Eschaton.Controls


namespace Eschaton.Controls

/-- One input may have incompatible outputs when source uniqueness is absent. -/
def multipleOutputs : Unit → Bool → Prop := fun _ _ => True

theorem one_input_two_outputs :
    Observation.Separates multipleOutputs () () ∧
    ¬ Observation.SingleValued multipleOutputs := by
  constructor
  · exact ⟨false, true, True.intro, True.intro, by intro h; cases h⟩
  · intro single
    have impossible : false = true :=
      single (x := ()) (v₁ := false) (v₂ := true) True.intro True.intro
    cases impossible

theorem one_input_still_blocks_decoder (decode : Unit → Bool → Prop)
    (single : Observation.SingleValued decode) :
    ¬ Observation.Recovers multipleOutputs (fun x => x) decode :=
  Observation.no_recovery_of_collision (Observe := multipleOutputs)
    (encode := fun x => x) (Decode := decode) single
    (x := ()) (y := ()) (v₁ := false) (v₂ := true)
    rfl True.intro True.intro (by intro h; cases h)

end Eschaton.Controls

/-! Selected old entry names remain available as small wrappers. This is not
a promise of full API coverage of the historical file or upstream repository. -/
namespace Eschaton.PrototypeAliases

abbrev Irrefl {X : Sort u} (R : X → X → Prop) : Prop := Relation.Irreflexive R

theorem irrefl_witness_ne {X : Sort u} {R : X → X → Prop} {a b : X}
    (h : Irrefl R) (hab : R a b) : a ≠ b := Relation.ne_of_irreflexive h hab

abbrev DiffObs := Difference.LegacyDiffObs

def ZeroRel {X R : Type} (O : DiffObs X R) (x y : X) : Prop :=
  O.Zero (O.delta x y)

theorem zeroRel_equivalence {X R : Type} (O : DiffObs X R) :
    Equivalence (ZeroRel O) :=
  Difference.zeroRel_equivalence (Difference.toRaw O) O.Zero (Difference.toLaws O)

def kernelObs {X V : Type} (view : X → V) : DiffObs X (V × V) :=
  Difference.pack ⟨Difference.kernel view, (fun p => p.1 = p.2), Difference.kernelLaws view⟩

theorem kernel_zeroRel {X V : Type} (view : X → V) (x y : X) :
    ZeroRel (kernelObs view) x y ↔ view x = view y := Iff.rfl

end Eschaton.PrototypeAliases

/-! The audit includes every named theorem in this file. -/
#print axioms Eschaton.Kernel.ne_of_status
#print axioms Eschaton.Kernel.refused_image_blocks_preservation
#print axioms Eschaton.Relation.ne_of_local_refusal
#print axioms Eschaton.Relation.ne_of_irreflexive
#print axioms Eschaton.Relation.image_ne_of_preservation
#print axioms Eschaton.Relation.pushed_witness
#print axioms Eschaton.Relation.merger_retains_loop
#print axioms Eschaton.Relation.nonrelated_refl
#print axioms Eschaton.Relation.nonrelated_symm
#print axioms Eschaton.Relation.nonrelated_trans
#print axioms Eschaton.Observation.no_recovery_of_collision
#print axioms Eschaton.Observation.inputs_ne_of_observed_difference
#print axioms Eschaton.Observation.separates_symmetric
#print axioms Eschaton.Observation.separates_irreflexive
#print axioms Eschaton.Observation.graph_singleValued
#print axioms Eschaton.Observation.graph_total
#print axioms Eschaton.Observation.graph_recovers_iff
#print axioms Eschaton.Observation.no_decoder_of_collision
#print axioms Eschaton.Kernel.no_decoder
#print axioms Eschaton.Register.moved_of_refusal
#print axioms Eschaton.Register.moved_of_null
#print axioms Eschaton.Evidence.support
#print axioms Eschaton.Evidence.support_equal
#print axioms Eschaton.Evidence.no_query_decoder
#print axioms Eschaton.Evidence.factors_iff_constant
#print axioms Eschaton.Controls.register_statuses_incompatible
#print axioms Eschaton.Controls.register_same_first_experiment
#print axioms Eschaton.Controls.register_second_steps_differ
#print axioms Eschaton.Controls.register_reset_idempotent
#print axioms Eschaton.Controls.register_reset_not_involutive
#print axioms Eschaton.Controls.register_swap_involutive
#print axioms Eschaton.Controls.register_swap_not_idempotent
#print axioms Eschaton.Controls.register_refusal_without_nullity
#print axioms Eschaton.Controls.evidence_bool_query_not_recovered
#print axioms Eschaton.Controls.evidence_constant_query_recovered
#print axioms Eschaton.Difference.zeroRel_equivalence
#print axioms Eschaton.Difference.toLaws
#print axioms Eschaton.Difference.pack_unpack
#print axioms Eschaton.Difference.unpack_pack
#print axioms Eschaton.Difference.unpack_zeroRel
#print axioms Eschaton.Difference.kernelLaws
#print axioms Eschaton.Controls.varyingDiffZeroLaws
#print axioms Eschaton.Controls.zero_equivalence_does_not_force_delta_constant
#print axioms Eschaton.Controls.singleton_active_without_distinct_ends
#print axioms Eschaton.Controls.empty_irreflexive_without_activity
#print axioms Eschaton.Controls.recorded_irreflexive
#print axioms Eschaton.Controls.recorded_symmetric
#print axioms Eschaton.Controls.recorded_active
#print axioms Eschaton.Controls.recorded_not_cotransitive
#print axioms Eschaton.Controls.status_compatible
#print axioms Eschaton.Controls.bystander_neither
#print axioms Eschaton.Controls.nonacceptance_does_not_force_refusal
#print axioms Eschaton.Controls.sending_acceptance_to_refusal_blocks_preservation
#print axioms Eschaton.Controls.semantic_cotransitive
#print axioms Eschaton.Controls.recorded_sound
#print axioms Eschaton.Controls.semantic_pair_missing_from_record
#print axioms Eschaton.Controls.sound_record_need_not_be_cotransitive
#print axioms Eschaton.Controls.observed_singleValued
#print axioms Eschaton.Controls.observed_not_total
#print axioms Eschaton.Controls.relation_preservation_can_merge
#print axioms Eschaton.Controls.partial_observations_block_decoder
#print axioms Eschaton.Controls.permissive_decoder_recovers
#print axioms Eschaton.Controls.permissive_decoder_not_singleValued
#print axioms Eschaton.Controls.one_input_two_outputs
#print axioms Eschaton.Controls.one_input_still_blocks_decoder
#print axioms Eschaton.PrototypeAliases.irrefl_witness_ne
#print axioms Eschaton.PrototypeAliases.zeroRel_equivalence
#print axioms Eschaton.PrototypeAliases.kernel_zeroRel
#print axioms Eschaton.Evidence.ProbeExchange.permitsExchange_iff
#print axioms Eschaton.Evidence.ProbeExchange.common_edge
#print axioms Eschaton.Evidence.ProbeExchange.exchange_answers
#print axioms Eschaton.Evidence.ProbeExchange.no_exchange_decoder
#print axioms Eschaton.Evidence.ProbeExchange.sign_reversal_repairs_one
#print axioms Eschaton.Evidence.ProbeExchange.permitsExchange_of_signClosed
#print axioms Eschaton.Evidence.ProbeExchange.withSignReversal_closed
#print axioms Eschaton.Evidence.ProbeExchange.completedPanel_permitsExchange
#print axioms Eschaton.Evidence.ProbeExchange.exchange_without_signClosure
#print axioms Eschaton.Evidence.ProbeExchange.ThreePositions.signClosed_but_not_exchange
#print axioms Eschaton.Evidence.ProbeExchange.ThreePositions.signClosure_does_not_force_exchange
