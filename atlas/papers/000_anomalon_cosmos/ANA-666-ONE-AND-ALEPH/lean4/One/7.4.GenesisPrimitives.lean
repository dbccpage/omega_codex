import Init

namespace Aleph.Models.GenesisPrimitives

namespace Apartness
/-!
# Genesis Primitives Category 8: Constructive Positive Apartness (Lean 4)

Extracted with full fidelity from 19L57G1:
- lean4/Derivation/Apartness.lean

Classification: Genesis Foundation Substrate.
AuthorityEffect: None.
-/


/-- Positive apartness: irreflexive, symmetric, cotransitive. -/
structure IsApart {X : Type} (r : X → X → Prop) : Prop where
  irrefl : ∀ x, ¬ r x x
  symm : ∀ x y, r x y → r y x
  cotrans : ∀ x y, r x y → ∀ z, r x z ∨ r z y

/-- Indistinguishability: the negation of apartness. -/
def Indist {X : Type} (r : X → X → Prop) (x y : X) : Prop := ¬ r x y

/-- Reflexivity of indistinguishability from irreflexivity of apartness. -/
theorem indist_refl {X : Type} {r : X → X → Prop} (h : IsApart r) :
    ∀ x, Indist r x x := h.irrefl

/-- Symmetry of indistinguishability from symmetry of apartness. -/
theorem indist_symm {X : Type} {r : X → X → Prop} (h : IsApart r)
    {x y : X} (hxy : Indist r x y) : Indist r y x :=
  fun hyx => hxy (h.symm y x hyx)

/-- Transitivity of indistinguishability: spent from cotransitivity. -/
theorem indist_trans {X : Type} {r : X → X → Prop} (h : IsApart r)
    {x y z : X} (hxy : Indist r x y) (hyz : Indist r y z) :
    Indist r x z :=
  fun hxz =>
    match h.cotrans x z hxz y with
    | Or.inl hxy' => hxy hxy'
    | Or.inr hyz' => hyz hyz'

/-- Indistinguishability under positive apartness is an equivalence relation. -/
theorem indist_equivalence {X : Type} {r : X → X → Prop}
    (h : IsApart r) :
    (∀ x, Indist r x x) ∧
    (∀ x y, Indist r x y → Indist r y x) ∧
    (∀ x y z, Indist r x y → Indist r y z → Indist r x z) :=
  ⟨indist_refl h,
   fun _ _ => indist_symm h,
   fun _ _ _ => indist_trans h⟩

/-- Tight apartness: non-apartness implies propositional equality. -/
def IsTightApart {X : Type} (r : X → X → Prop) : Prop :=
  IsApart r ∧ ∀ x y, Indist r x y → x = y
end Apartness

namespace AttachmentLadder
/-!
# Genesis Primitives Category 10: Attachment Ladder & Skeletal Filtration (Lean 4)

Extracted with full fidelity from 19L57G1:
- lean4/Derivation/Attachment.lean
- lean4/Derivation/LadderGeneral.lean

Classification: Genesis Foundation Substrate.
AuthorityEffect: None.
-/


/-- A policy is lawful over `rounds` if every parent selection points to an already-represented parent. -/
def LawfulPolicy (pi : Nat → Nat) (rounds : Nat) : Prop :=
  ∀ k, k ≤ rounds → pi (k + 1) ≤ k

/-- Attachment outcome: either a successfully extended state or a typed refusal. -/
inductive AttachOutcome (α : Type) where
  | attached (next : α) : AttachOutcome α
  | refusedParent (p : Nat) (bound : Nat) : AttachOutcome α

/-- Occurrence order token vs position index. -/
structure AttachmentNode where
  token : Nat
  position : Nat
  parent_position : Nat
  parent_valid : parent_position < position

/-- One-edge Up-block: attaching a single node to parent `p`. -/
structure UpBlock (α : Type) where
  parent : Nat
  child : Nat
  lawful : parent < child
  apply : α → α
end AttachmentLadder

namespace ControllerCategory
/-!
# Genesis Primitives Category 14: Controller Category & Event Grammars (Lean 4)

Extracted with full fidelity from 19L57G1:
- lean4/Derivation/ControllerCategory.lean

Classification: Genesis Foundation Substrate.
AuthorityEffect: None.
-/


/-- 10-bit descriptor vector for variable event grammars (1024 configurations). -/
structure KindDesc where
  admitOcc : Bool
  admitWit : Bool
  protect : Bool
  declareObs : Bool
  refineCol : Bool
  addCol : Bool
  refuse : Bool
  setBudget : Bool
  setLicense : Bool
  halt : Bool

/-- The fully enabled master controller. -/
def fullK : KindDesc := {
  admitOcc := true, admitWit := true, protect := true,
  declareObs := true, refineCol := true, addCol := true,
  refuse := true, setBudget := true, setLicense := true,
  halt := true
}

/-- Two-rule live responsiveness predicate. -/
def ResponseLive (d : KindDesc) : Prop :=
  d.refineCol = true ∧ d.addCol = true ∧ d.setBudget = true

/-- Controller morphism between two event controllers. -/
structure ControllerMorphism (A B : KindDesc) where
  subsumes : ∀ (fld : KindDesc → Bool), fld A = true → fld B = true
end ControllerCategory

namespace SeedAndRegime
/-!
# Genesis Seed, Admission Events, Regimes, and Candidate Items (Lean 4)

Extracted with full fidelity from 19L57G1:
- lean4/Derivation/Basic.lean
- lean4/Derivation/Constitution.lean

Classification: Object-language core and metatheoretic apparatus.
AuthorityEffect: None.
-/


/-- Presentation Token. Inscriptions visible to metatheory. -/
abbrev Token := String

/-- Argument indices referring to admitted data. -/
abbrev Args := List Nat

/-- Judgment instance: form index and argument indices. -/
abbrev Inst := Nat × Args

/-- Separation requirement on data indices (i, j) with i < j. -/
abbrev ReqPair := Nat × Nat

/-- Admitted state (Regime).
    `data`: list of presentation tokens in admission order.
    `forms`: list of arities (each >= 1) for admitted judgment forms.
    `insts`: list of admitted judgment instances (form, args).
    `rules`: list of form indices carrying the uniform all-tuples rule.
    `reqs`: list of externally imposed persistent separation requirements. -/
structure Regime where
  data : List Token
  forms : List Nat
  insts : List Inst
  rules : List Nat
  reqs : List ReqPair
deriving Repr, DecidableEq

/-- The empty base regime (genesis void). -/
def emptyRegime : Regime :=
  { data := [], forms := [], insts := [], rules := [], reqs := [] }

/-- External and internal admission events. -/
inductive Event where
  | supply (tok : Token)
  | admitDatum (tok : Token)
  | admitForm (arity : Nat)
  | admitInst (form : Nat) (args : Args)
  | admitRuleAll (form : Nat)
  | impose (i j : Nat)
deriving Repr, DecidableEq

/-- Candidate response items to separation requirements. -/
inductive Item where
  | newDatum
  | newForm (arity : Nat)
  | newInst (form : Nat) (args : Args)
  | newRuleAll (form : Nat)
deriving Repr, DecidableEq

/-- A candidate delta is a sequence of items. -/
abbrev Delta := List Item

/-- Context structure for internal observation:
    form index, slot index, argument prefix, argument suffix. -/
structure Ctx where
  form : Nat
  slot : Nat
  «prefix» : Args
  suffix : Args
deriving Repr, DecidableEq

/-- Finite search bounds for candidate responses. -/
structure Bounds where
  max_items : Nat := 2
  max_arity : Nat := 2
deriving Repr, DecidableEq

/-- Step transition relation on regimes under an event.
    Deterministic; ill-formed admissions leave the state unchanged. -/
def step (r : Regime) (e : Event) : Regime :=
  match e with
  | Event.supply _ => r
  | Event.admitDatum tok =>
    if tok ∈ r.data then r
    else { r with data := r.data ++ [tok] }
  | Event.admitForm arity =>
    if arity < 1 then r
    else { r with forms := r.forms ++ [arity] }
  | Event.admitInst form args =>
    match r.forms[form]? with
    | some a =>
      if args.length = a ∧ args.all (· < r.data.length) then
        if (form, args) ∈ r.insts then r
        else { r with insts := (form, args) :: r.insts }
      else r
    | none => r
  | Event.admitRuleAll form =>
    if form < r.forms.length then
      if form ∈ r.rules then r
      else { r with rules := form :: r.rules }
    else r
  | Event.impose i j =>
    if i < j ∧ j < r.data.length then
      if (i, j) ∈ r.reqs then r
      else { r with reqs := (i, j) :: r.reqs }
    else r

/-- Replay of a recorded history from a base regime. -/
def replay (history : List Event) (base : Regime := emptyRegime) : Regime :=
  history.foldl step base
end SeedAndRegime

namespace DerivationEngine
/-!
# Genesis Derivation Engine, Tree, Nodes & Records (Lean 4)

Extracted with full fidelity from 19L57G1:
- lean4/Derivation/Rounds.lean
- lean4/Derivation/Completion.lean

Classification: Autonomous tree exploration, branch quotienting, and evidence ledgers.
AuthorityEffect: None.
-/


open Aleph.Models.GenesisPrimitives.SeedAndRegime

abbrev Pair := Nat × Nat

/-- Surviving reading specification (Reading L vs Reading F). -/
structure Reading where
  name : String
  description : String
  genesis : List Event
  target : Pair
deriving Repr, DecidableEq

/-- Node in the derivation branch tree. -/
structure Node where
  nodeId : Nat
  history : List Event
  regime : Regime
  depth : Nat
  status : String
  mergedCount : Nat
  certified : Bool
deriving Repr, DecidableEq

/-- Directed edge in the derivation branch tree. -/
structure Edge where
  parent : Nat
  child : Nat
  roundNo : Nat
  challenge : String
  responseLabel : String
  response : Delta
  tieClasses : Nat
  classSize : Nat
  cost : Nat × Nat
  orbits : Nat
deriving Repr, DecidableEq

/-- Generator round record. -/
structure RoundRecord where
  roundNo : Nat
  obstructionsBefore : Nat
  firstPair : Option Pair
  repairs : Nat
  importsThisRound : Nat
  obstructionsAfter : Nat
deriving Repr, DecidableEq
end DerivationEngine

namespace EndogenousFidelity
/-!
# Genesis Primitives Category 19: Endogenous Fidelity & No-Outside Invariants (Lean 4)

Extracted with full fidelity from 19L57G1:
- lean4/Derivation/NoOutside.lean
- lean4/Derivation/FidelityClosure.lean
- lean4/Derivation/Breaking.lean

Classification: Genesis Foundation Substrate.
AuthorityEffect: None.
-/


/-- The operational support of a relational configuration. -/
structure OperationalSupport (Data View Req Refusal : Type) where
  data : List Data
  views : List (List Data)
  reqs : List (Data × Data)
  refusals : List (Data × Data)

/-- The Effectual-Outside Dichotomy: any distinction that alters an operational
    evaluation must already reside within the represented support. -/
def EffectualOutsideDichotomy (World : Type) (supp : World → OperationalSupport Nat Nat Nat Nat)
    (eval : World → Bool) : Prop :=
  ∀ w1 w2 : World, supp w1 = supp w2 → eval w1 = eval w2

/-- Explicit witness certifying the breaking of a relational symmetry. -/
structure SymmetryBreakingWitness (X : Type) (r : X → X → Prop) where
  x : X
  y : X
  symmetry_broken : r x y ∧ ¬ r y x
end EndogenousFidelity

namespace ObserverInventory
/-!
# Genesis Primitives Category 12: Observer Inventory & Context Profiles (Lean 4)

Extracted with full fidelity from 19L57G1:
- lean4/Derivation/ObserverInventory.lean
- lean4/Derivation/ObsDescent.lean

Classification: Genesis Foundation Substrate.
AuthorityEffect: None.
-/


/-- The nine structural slots of an observer. -/
inductive ObserverSlot where
  | carrier
  | local_state
  | support
  | defect
  | reversal
  | closure
  | residual
  | maps
  | terminal

/-- Probing context: a judgment form with argument slots, where at least one is a hole. -/
structure Context (Form Data : Type) where
  form : Form
  slots : List (Option Data)
  has_hole : ∃ s, s ∈ slots ∧ s = none

/-- Observation profile: set of contexts satisfied by datum `d`. -/
def Profile (Data Ctx : Type) (satisfies : Data → Ctx → Prop) (d : Data) : Ctx → Prop :=
  fun c => satisfies d c

/-- Observational collapse: two data points have indistinguishable profiles. -/
def ObsCollapse {Data Ctx : Type} (satisfies : Data → Ctx → Prop) (d1 d2 : Data) : Prop :=
  ∀ c, satisfies d1 c ↔ satisfies d2 c

/-- Intersubjective agreement across an observer inventory. -/
structure ObserverAgreement (Data Obs : Type) where
  observe : Obs → Data → Data → Bool
  unanimous_apart : Data → Data → Prop :=
    fun d1 d2 => ∀ o, observe o d1 d2 = true
end ObserverInventory

namespace PresentationRelativity
/-!
# Genesis Primitives Category 13: Presentation Relativity & Gauge Frames (Lean 4)

Extracted with full fidelity from 19L57G1:
- lean4/Derivation/PresentationRelativity.lean
- lean4/Derivation/PresentationNaturality.lean

Classification: Genesis Foundation Substrate.
AuthorityEffect: None.
-/


/-- Local presentation frame of a relational observer. -/
structure PresentationFrame (X : Type) where
  frameId : Nat
  rel : X → X → Prop

/-- Transformation between two presentation frames. -/
structure FrameTransformation (X Y : Type) where
  f : X → Y
  inv : Y → X
  left_inv : ∀ x, inv (f x) = x
  right_inv : ∀ y, f (inv y) = y

/-- Gauge invariance of an observable predicate across frame transformations. -/
def IsGaugeInvariant {X : Type} (O : (X → X → Prop) → Prop)
    (T : FrameTransformation X X) (r : X → X → Prop) : Prop :=
  O r ↔ O (fun x1 x2 => r (T.inv x1) (T.inv x2))

/-- Naturality condition: observational descent squares commute. -/
structure NaturalitySquare (A B C D : Type) where
  top : A → B
  bottom : C → D
  left : A → C
  right : B → D
  commutes : ∀ a, bottom (left a) = right (top a)
end PresentationRelativity

namespace PrimitiveContact
/-!
# Genesis Primitives Category 9: Pre-Topological Contact Spaces & Replacement Kernels (Lean 4)

Extracted with full fidelity from 19L57G1:
- lean4/Derivation/PrimitiveContact.lean
- lean4/Derivation/ContactKernel.lean

Classification: Genesis Foundation Substrate.
AuthorityEffect: None.
-/


/-- Common replacement kernel: a valued difference presentation with designated
    endpoints, a diagonal-zero law, and a refutation-grade non-zero witness. -/
structure WitnessedDiff (X R : Type) where
  delta : X → X → R
  Zero : R → Prop
  a : X
  b : X
  diag_zero : ∀ x, Zero (delta x x)
  apart_ab : ¬ Zero (delta a b)

/-- The apartness a kernel induces: non-zero difference value. -/
def kernelApart {X R : Type} (K : WitnessedDiff X R) : X → X → Prop :=
  fun x y => ¬ K.Zero (K.delta x y)

/-- Irreflexivity of the induced apartness is immediate from the diagonal-zero law. -/
theorem kernelApart_irrefl {X R : Type} (K : WitnessedDiff X R) :
    ∀ x, ¬ kernelApart K x x :=
  fun x h => h (K.diag_zero x)

/-- The designated endpoints are metatheoretically distinct. -/
theorem kernel_endpoints_ne {X R : Type} (K : WitnessedDiff X R) : K.a ≠ K.b :=
  fun he => K.apart_ab (by rw [he]; exact K.diag_zero K.b)

/-- Canonical realization: the oriented two-element kernel on Bool. -/
def boolKernel : WitnessedDiff Bool Bool where
  delta := fun x y => (!x) && y
  Zero := fun v => v = false
  a := false
  b := true
  diag_zero := by intro x; cases x <;> rfl
  apart_ab := by decide

/-- Quasi-topological proximity/contact relation on power set. -/
structure ProximitySpace (X : Type) where
  Contact : (X → Prop) → (X → Prop) → Prop
  null_empty : ∀ A B, Contact A B → (∃ x, A x) ∧ (∃ y, B y)
  union_split : ∀ A B D, Contact (fun x => A x ∨ B x) D ↔ (Contact A D ∨ Contact B D)
  overlap_touch : ∀ A B, (∃ x, A x ∧ B x) → Contact A B
  symm : ∀ A B, Contact A B ↔ Contact B A
end PrimitiveContact

namespace PrimitiveDifference
/-!
# Primitive Difference Candidates, Pointed Relations & Category (Lean 4)

Extracted with full fidelity from 19L57G1:
- lean4/Derivation/PrimDiff.lean
- lean4/Derivation/PrimitiveCore.lean
- lean4/Derivation/PrimitiveCats.lean

Classification: Metatheory apparatus & formal mathematical spine.
AuthorityEffect: None.
-/


/-- Irreflexivity: weakest object-level fidelity commitment studied here. -/
def Irrefl {α : Type} (r : α → α → Prop) : Prop := ∀ x, ¬ r x x

/-- Symmetrization of a relation. -/
def Sym {α : Type} (r : α → α → Prop) : α → α → Prop :=
  fun x y => r x y ∨ r y x

/-- Transpose of a relation. -/
def Transpose {α : Type} (r : α → α → Prop) : α → α → Prop :=
  fun x y => r y x

/-- The oriented two-element difference: carrier Bool, one directed edge. -/
def D2 : Bool → Bool → Prop := fun x y => x = false ∧ y = true

/-- The reversed orientation. -/
def D2rev : Bool → Bool → Prop := fun x y => x = true ∧ y = false

/-- The symmetric two-element difference: symmetrization of D2. -/
def S2 : Bool → Bool → Prop := Sym D2

/-- The common signature for the nine candidate readings.
    Fields: carrier `X`, asserted relation `r`, endpoints `a` and `b`,
    retention store `ret`, protection store `prot`, and operation family `Ops`. -/
structure Setting where
  X : Type
  r : X → X → Prop
  a : X
  b : X
  ret : X → X → Prop
  prot : X → X → Prop
  Ops : (X → X) → Prop

/-- Cotransitivity: an asserted difference splits against every third point. -/
def Cotrans {X : Type} (r : X → X → Prop) : Prop :=
  ∀ x y, r x y → ∀ z, r x z ∨ r z y

/-- Locatedness: the relation is realized by a boolean-valued function. -/
def Located {X : Type} (r : X → X → Prop) : Prop :=
  ∃ f : X → X → Bool, ∀ x y, r x y ↔ f x y = true

/-- W: bare witnessed pair. -/
def W (S : Setting) : Prop := S.r S.a S.b

/-- A: pointed witnessed irreflexive relation (PD-A). -/
def A (S : Setting) : Prop := S.r S.a S.b ∧ Irrefl S.r

/-- Bs: symmetric PD-B axis: A plus symmetry. -/
def Bs (S : Setting) : Prop := A S ∧ (∀ x y, S.r x y → S.r y x)

/-- Bc: cotransitive PD-B axis: A plus cotransitivity. -/
def Bc (S : Setting) : Prop := A S ∧ Cotrans S.r

/-- Bl: located PD-B axis: A plus locatedness. -/
def Bl (S : Setting) : Prop := A S ∧ Located S.r

/-- C: witnessed non-identification (PD-C): asserted pair plus protected demand. -/
def C (S : Setting) : Prop := S.r S.a S.b ∧ S.prot S.a S.b

/-- D: non-factorization through the point (PD-D): metatheoretic endpoint inequality. -/
def D (S : Setting) : Prop := ¬ ∃ p : Unit → S.X, p () = S.a ∧ p () = S.b

/-- F: protected retained primitive difference (PD-F): A plus retention plus protection. -/
def F (S : Setting) : Prop := A S ∧ S.ret S.a S.b ∧ S.prot S.a S.b

/-- Pointed witnessed relation category object: carrier X, relation r,
    designated endpoints a and b, and the witness proof `w : r a b`. -/
structure PtdRel where
  X : Type
  r : X → X → Prop
  a : X
  b : X
  w : r a b

/-- Morphism in PtdRel preserving designated endpoints and arrows. -/
structure Hom (A B : PtdRel) where
  f : A.X → B.X
  ha : f A.a = B.a
  hb : f A.b = B.b
  hr : ∀ x y, A.r x y → B.r (f x) (f y)
end PrimitiveDifference

namespace PrimitivePassage
/-!
# Primitive Passage Dynamics, Four Gates & Active Obstruction (Lean 4)

Extracted with full fidelity from 19L57G1:
- lean4/Derivation/PrimitivePassage.lean
- lean4/Derivation/DiffInterface.lean

Classification: Dynamic passage apparatus & active obstruction calculus.
AuthorityEffect: None.
-/


/-- Occurrence index and pair abbreviations. -/
abbrev Occ := Nat
abbrev Pair := Nat × Nat
abbrev Col := List Nat

/-- Passage State (PState) carrying separated stores:
    `occ`: occurrences (0-cells)
    `asserted`: positive difference assertions (1-cells)
    `wit`: retained positive difference witnesses
    `prot`: protected-demand store (deontic constraints)
    `obs`: declared observation partition columns (none is pre-observational)
    `budget`: fuel budget
    `licensed`: operational authorization gate
    `refusals`: certificate-bearing refusal records
    `halted`: absorbing terminal flag -/
structure PState where
  occ : List Occ
  asserted : List Pair
  wit : List Pair
  prot : List Pair
  obs : Option (List Col)
  budget : Nat
  licensed : Bool
  refusals : List Pair
  halted : Bool
deriving Repr, DecidableEq

/-- The genesis passage state. -/
def genesisP : PState :=
  { occ := [], asserted := [], wit := [], prot := [], obs := none,
    budget := 0, licensed := true, refusals := [], halted := false }

/-- Passage events (PEvent). -/
inductive PEvent where
  | admitOcc (t : Occ)
  | assertWit (i j : Occ)
  | admitWit (i j : Occ)
  | protect (i j : Occ)
  | declareObs
  | refineCol (v : Col) (p : Occ)
  | addCol (c : Col)
  | refuse (i j : Occ)
  | setBudget (n : Nat)
  | setLicense (b : Bool)
  | halt
deriving Repr, DecidableEq

/-- One column separates two occurrence positions. -/
def sepCol (c : Col) (i j : Occ) : Bool :=
  (decide (i ∈ c)) != (decide (j ∈ c))

/-- Observer separation across declared columns. -/
def sepP (cols : List Col) (i j : Occ) : Bool :=
  cols.any (fun c => sepCol c i j)

/-- The zero relation of a declared observation: no declared column separates. -/
def zeroP (cols : List Col) (i j : Occ) : Bool :=
  !sepP cols i j

/-- Active obstruction: retained, protected, observation declared, and observer-zero. -/
def obstP (s : PState) (i j : Occ) : Bool :=
  (decide ((i, j) ∈ s.wit)) && (decide ((i, j) ∈ s.prot))
    && (match s.obs with
        | none => false
        | some cols => zeroP cols i j)

/-- Gate 1: Retained witness. -/
def retainedP (s : PState) (i j : Occ) : Bool :=
  decide ((i, j) ∈ s.wit)

/-- Gate 2: Protected demand. -/
def protectedP (s : PState) (i j : Occ) : Bool :=
  decide ((i, j) ∈ s.prot)

/-- Gate 3: Observation declared. -/
def declaredP (s : PState) : Bool :=
  s.obs.isSome

/-- Gate 4: Zero relation holds on declared observation. -/
def zeroPGate (s : PState) (i j : Occ) : Bool :=
  match s.obs with
  | none => false
  | some cols => zeroP cols i j

/-- Active obstruction factor theorem: obstP is the exact product of four total gates. -/
theorem obstP_factors (s : PState) (i j : Occ) :
    obstP s i j = (retainedP s i j && protectedP s i j && declaredP s && zeroPGate s i j) := by
  unfold obstP retainedP protectedP declaredP zeroPGate
  cases s.obs with
  | none => simp
  | some cols => simp
end PrimitivePassage

namespace TransitionAndTrace
/-!
# Transition Alphabet, Trace Monoid & Records (Lean 4)

Extracted with full fidelity from 19L57G1:
- lean4/Derivation/TransitionAlphabet.lean
- lean4/Derivation/TraceAlgebra.lean

Classification: Transition monoid, trace calculus, and DDC operational alphabet.
AuthorityEffect: None.
-/


open Aleph.Models.GenesisPrimitives.PrimitivePassage

/-- Obstruction Effect: qualitative change in the active-obstruction set. -/
inductive ObstEffect where
  | removed
  | created
  | preserved
  | untouched
deriving Repr, DecidableEq

/-- Guard Kind for transitions. -/
inductive GuardKind where
  | freshOcc
  | wfAssert
  | assertedWit
  | witnessedProt
  | preObservational
  | refineOk
  | colOk
  | obstRefuse
  | budgetMove
  | licenseMove
  | activeHalt
deriving Repr, DecidableEq

/-- Budget Delta Classification. -/
inductive BudgetDelta where
  | unchanged
  | spentOne
  | rewritten
deriving Repr, DecidableEq

/-- Continuity Classification: absorbing terminal vs continuation. -/
inductive Continuity where
  | absorption
  | continuation
deriving Repr, DecidableEq

/-- Origin: environment-driven vs internal response. -/
inductive Origin where
  | env
  | int
deriving Repr, DecidableEq

/-- Profile structure carrying effect data. -/
structure Profile where
  fieldDelta : List Bool
  guard : GuardKind
  obst : ObstEffect
  budget : BudgetDelta
  cont : Continuity
  orig : Origin
  accepted : Bool
deriving Repr, DecidableEq

/-- Typed Transition Record (TRecord). -/
structure TRecord where
  pre : PState
  ev : PEvent
  guard : GuardKind
  post : PState
  spend : BudgetDelta
  profile : Profile
deriving Repr, DecidableEq
end TransitionAndTrace

namespace RefusalAndBoundary
/-!
# Refusal Disciplines, Represented Worlds & Constitution (Lean 4)

Extracted with full fidelity from 19L57G1:
- lean4/Derivation/Refusal.lean
- lean4/Derivation/Represented.lean
- lean4/Derivation/Constitution.lean

Classification: Refusal semantics, world models, and metatheoretic boundaries.
AuthorityEffect: None.
-/


abbrev Token := String
abbrev Pair := Nat × Nat
abbrev View := List Nat

/-- Refusal comparison events. -/
inductive REvent where
  | sup (tok : Token)
  | adm (tok : Token)
  | form
  | inst (idx : Nat)
deriving Repr, DecidableEq

/-- Refusal comparison state (RState). -/
structure RState where
  data : List Token
  tags : List Nat
  refusals : Nat
  hasForm : Bool
  insts : List Nat
deriving Repr, DecidableEq

/-- The represented-progress world state. -/
structure World where
  data : List Nat
  views : List View
  reqs : List Pair
  refusals : List Pair
  budget : Nat
  augLicensed : Bool
  notes : List Nat
deriving Repr, DecidableEq

/-- Constitution Description: six independent toggles of the sealed kernel. -/
structure ConstitutionDesc where
  dedupAdmit : Bool
  guardRequire : Bool
  guardAccept : Bool
  gateBudget : Bool
  gateLicense : Bool
  certRefusal : Bool
deriving Repr, DecidableEq

/-- Controller Category Description. -/
structure KindDesc where
  name : String
  hasObstruction : Bool
  hasDeclaredObs : Bool
  isHalted : Bool
deriving Repr, DecidableEq
end RefusalAndBoundary

namespace RenamingStructure
/-!
# Genesis Primitives Category 11: Renaming Structures & Permutation Gauge (Lean 4)

Extracted with full fidelity from 19L57G1:
- lean4/Derivation/RenamingStructure.lean
- lean4/Derivation/FormRenaming.lean
- lean4/Derivation/IsoCanon.lean

Classification: Genesis Foundation Substrate.
AuthorityEffect: None.
-/


/-- Bijection on a finite carrier type. -/
structure Permutation (X : Type) where
  toFun : X → X
  invFun : X → X
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x

/-- Action of a permutation on a binary relation. -/
def actRel {X : Type} (p : Permutation X) (r : X → X → Prop) : X → X → Prop :=
  fun x y => r (p.invFun x) (p.invFun y)

/-- Automorphism condition: permutation stabilizes the relation. -/
def IsAutomorphism {X : Type} (p : Permutation X) (r : X → X → Prop) : Prop :=
  ∀ x y, actRel p r x y ↔ r x y

/-- Isomorphism between two relational carriers. -/
structure RelIso {X Y : Type} (rX : X → X → Prop) (rY : Y → Y → Prop) where
  toFun : X → Y
  invFun : Y → X
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  preserves : ∀ x1 x2, rX x1 x2 ↔ rY (toFun x1) (toFun x2)
end RenamingStructure

namespace RepresentedProgress
/-!
# Genesis Primitives Category 18: Represented Progress & Retractions (Lean 4)

Extracted with full fidelity from 19L57G1:
- lean4/Derivation/Represented.lean
- lean4/Derivation/Completion.lean

Classification: Genesis Foundation Substrate.
AuthorityEffect: None.
-/


/-- Represented-progress kernel world state. -/
structure World where
  data : List Nat
  views : List (List Nat)
  reqs : List (Nat × Nat)
  refusals : List (Nat × Nat)
  budget : Nat
  aug_licensed : Bool
  notes : List Nat

/-- Separation: element `i` is in view `c` XOR element `j` is in view `c`. -/
def sep (c : List Nat) (i j : Nat) : Prop :=
  (i ∈ c ∧ j ∉ c) ∨ (i ∉ c ∧ j ∈ c)

/-- Satisfaction: at least one view in the world separates pair `(i, j)`. -/
def sat (w : World) (r : Nat × Nat) : Prop :=
  ∃ c ∈ w.views, sep c r.1 r.2

/-- Quiescence: all imposed requirements are satisfied. -/
def quiescent (w : World) : Prop :=
  ∀ r ∈ w.reqs, sat w r

/-- Retraction down-map certifying conservative extension: r ∘ i = id on base. -/
structure Retraction (Base Ext : Type) where
  inclusion : Base → Ext
  downMap : Ext → Base
  retracts : ∀ b, downMap (inclusion b) = b
end RepresentedProgress

namespace SimplicialComplex
/-!
# Simplicial Complexes & Boundary Cancellation (Lean 4)

Extracted with full fidelity from 19L57G1:
- lean4/Derivation/HigherStructure.lean
- lean4/Derivation/BoundaryCancellation.lean

Classification: Simplicial calculus and homological boundary algebra.
AuthorityEffect: None.
-/


abbrev Vertex := Nat
abbrev Edge := Nat × Nat
abbrev Tri := Nat × Nat × Nat
abbrev Tet := Nat × Nat × Nat × Nat
abbrev Cell := List Nat

/-- 4-graded Simplicial Complex: vertices, edges, triangles, tetrahedra. -/
structure Complex where
  c0 : List Vertex
  c1 : List Edge
  c2 : List Tri
  c3 : List Tet
deriving Repr, DecidableEq

/-- Simplicial cell attachment events. -/
inductive CEvent where
  | addV (v : Vertex)
  | addE (i j : Vertex)
  | addT (i j k : Vertex)
  | addQ (i j k l : Vertex)
deriving Repr, DecidableEq

/-- Simplicial Chain: list of signed cells (sign, cell). -/
abbrev Chain := List (Int × Cell)

/-- Alternating sign (-1)^i. -/
def sgn (i : Nat) : Int :=
  if i % 2 == 0 then 1 else -1

/-- Erase index from cell list. -/
def eraseIdx (sigma : Cell) (i : Nat) : Cell :=
  sigma.eraseIdx i

/-- Strict ascent predicate: cell vertices strictly ascending. -/
def asc : Cell → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => (x < y) && asc (y :: rest)
end SimplicialComplex

namespace StableContent
/-!
# Genesis Primitives Category 16: Stable Content & Relational Inertia (Lean 4)

Extracted with full fidelity from 19L57G1:
- lean4/Derivation/StableContent.lean
- lean4/Derivation/Inertia.lean

Classification: Genesis Foundation Substrate.
AuthorityEffect: None.
-/


/-- Protected separation: pair is both in protection store and separated by observation. -/
def ProtectedSeparation (prot : Nat → Nat → Prop) (sep : Nat → Nat → Prop) (x y : Nat) : Prop :=
  prot x y ∧ sep x y

/-- Quiescence: absence of any active obstruction across the bounded domain. -/
def Quiescent (obst : Nat → Nat → Prop) (bound : Nat) : Prop :=
  ∀ x y, x < bound → y < bound → ¬ obst x y

/-- Relational inertia: an established separation persists across an operational trace. -/
structure RelationalInertia (State Event : Type) (step : State → Event → State)
    (isSeparated : State → Nat → Nat → Prop) where
  x : Nat
  y : Nat
  inert : ∀ (s : State) (e : Event), isSeparated s x y → isSeparated (step s e) x y
end StableContent

namespace TraceAlgebra
/-!
# Genesis Primitives Category 15: Trace Algebra & Causal Concurrency (Lean 4)

Extracted with full fidelity from 19L57G1:
- lean4/Derivation/TraceAlgebra.lean

Classification: Genesis Foundation Substrate.
AuthorityEffect: None.
-/


/-- Independence relation: symmetric, irreflexive relation between commuting events. -/
structure IndependenceRelation (Event : Type) where
  indep : Event → Event → Prop
  irrefl : ∀ e, ¬ indep e e
  symm : ∀ e1 e2, indep e1 e2 → indep e2 e1

/-- Commutative transition record: executing independent steps in either order yields identical results. -/
structure CommutingPair (State Event : Type) (step : State → Event → State) where
  e1 : Event
  e2 : Event
  commutes : ∀ s, step (step s e1) e2 = step (step s e2) e1

/-- Mazurkiewicz trace monoid equivalence step. -/
inductive TraceEquiv (Event : Type) (I : IndependenceRelation Event) : List Event → List Event → Prop where
  | refl (l : List Event) : TraceEquiv Event I l l
  | swap (u v : List Event) (a b : Event) (h : I.indep a b) :
      TraceEquiv Event I (u ++ [a, b] ++ v) (u ++ [b, a] ++ v)
  | trans (l1 l2 l3 : List Event) :
      TraceEquiv Event I l1 l2 → TraceEquiv Event I l2 l3 → TraceEquiv Event I l1 l3
end TraceAlgebra

namespace WeightProfile
/-!
# Genesis Primitives Category 17: Weight Profiles & Ray Equivalence (Lean 4)

Extracted with full fidelity from 19L57G1:
- lean4/Derivation/WeightProfile.lean
- lean4/Derivation/CountTransport.lean

Classification: Genesis Foundation Substrate.
AuthorityEffect: None.
-/


/-- Discrete weight profile: mapping from finite points to non-negative integers. -/
def WeightFn (X : Type) := X → Nat

/-- Total mass of a weight function over a finite list carrier. -/
def totalMass {X : Type} (carrier : List X) (w : WeightFn X) : Nat :=
  (carrier.map w).foldl (· + ·) 0

/-- Ray equivalence in discrete projective space: two weight functions lie on the same ray
    if their cross-multiplied products agree on all elements (no division). -/
def SameRay {X : Type} (carrier : List X) (w v : WeightFn X) : Prop :=
  let tw := totalMass carrier w
  let tv := totalMass carrier v
  tw > 0 ∧ tv > 0 ∧ ∀ x, x ∈ carrier → w x * tv = v x * tw

/-- Reflexivity of discrete ray equivalence on positive mass profiles. -/
theorem sameRay_refl {X : Type} (carrier : List X) (w : WeightFn X)
    (h : totalMass carrier w > 0) : SameRay carrier w w :=
  ⟨h, h, fun _ _ => rfl⟩

/-- Symmetry of discrete ray equivalence via integer equality symmetry. -/
theorem sameRay_symm {X : Type} (carrier : List X) (w v : WeightFn X)
    (h : SameRay carrier w v) : SameRay carrier v w :=
  ⟨h.2.1, h.1, fun x hx => (h.2.2 x hx).symm⟩
end WeightProfile

end Aleph.Models.GenesisPrimitives

#print axioms Aleph.Models.GenesisPrimitives.Apartness.indist_refl
#print axioms Aleph.Models.GenesisPrimitives.Apartness.indist_symm
#print axioms Aleph.Models.GenesisPrimitives.Apartness.indist_trans
#print axioms Aleph.Models.GenesisPrimitives.Apartness.indist_equivalence
#print axioms Aleph.Models.GenesisPrimitives.PrimitiveContact.kernelApart_irrefl
#print axioms Aleph.Models.GenesisPrimitives.PrimitiveContact.kernel_endpoints_ne
#print axioms Aleph.Models.GenesisPrimitives.PrimitivePassage.obstP_factors
#print axioms Aleph.Models.GenesisPrimitives.WeightProfile.sameRay_refl
#print axioms Aleph.Models.GenesisPrimitives.WeightProfile.sameRay_symm
