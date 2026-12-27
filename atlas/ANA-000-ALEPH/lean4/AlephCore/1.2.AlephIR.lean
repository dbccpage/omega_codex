import Init
import AlephCore.«1.0.Core»
import AlephCore.«1.1.Aleph»

set_option autoImplicit false

/-! ============================================================================
    LAYER III : `AlephIR` — ABSORBING ALL HUMAN LEAN INTO `Aleph` & `One`
============================================================================

Terms: downstream of `AlephCore.«1.0.Core»` and `AlephCore.«1.1.Aleph»` inside Lean;
this module is a Lean-internal model of the IR facets, not the pre-Lean
system itself and not a bottom. The pre-Lean occurrence/confrontation
calculus and corpus absorption live in `omega_engine/alephir/`
(reference only here; see paper Part XI).
-/

namespace AlephIR

open AlephCore.Kernel AlephCore.Dual

universe u v w

/-! ## 1. The Four Canonical IR Facets -/

/-- IR-1: Demand-side compression unit (normalized by kernel pattern). -/
structure IR1Packet (X : Type u) (R : Type v) (Q : Type w) where
  report : Report X R
  demand : Demand X Q

def IR1Packet.Obstructed {X : Type u} {R : Type v} {Q : Type w}
    (p : IR1Packet X R Q) (a b : X) : Prop := O p.report p.demand a b

def IR1Packet.Decodable {X : Type u} {R : Type v} {Q : Type w}
    (p : IR1Packet X R Q) : Prop := Factors p.report p.demand

def IR1Packet.repair {X : Type u} {R : Type v} {Q : Type w}
    (p : IR1Packet X R Q) : IR1Packet X (R × Q) Q :=
  ⟨Joint p.report p.demand, p.demand⟩

theorem IR1Packet.repair_decodes {X : Type u} {R : Type v} {Q : Type w}
    (p : IR1Packet X R Q) : p.repair.Decodable :=
  (joint_adequate p.report p.demand).2

theorem IR1Packet.pattern_determines_decodability
    {X : Type u} {R : Type v} {Q : Type w} [DecidableEq R] [Nonempty Q]
    (p p' : IR1Packet X R Q) (hd : p.demand = p'.demand)
    (hp : kernelPattern p.report = kernelPattern p'.report) :
    p.Decodable ↔ p'.Decodable := by
  rw [IR1Packet.Decodable, IR1Packet.Decodable, hd]
  exact factors_congr_kernel p'.demand ((kernelPattern_eq_iff p.report p'.report).mp hp)

/-- IR-2: Additive/differential compression unit with forgetful projection to IR-1. -/
structure IR2Packet (X : Type u) (A : Type v) (Q : Type w) where
  observer : Observer X A
  demand   : Demand X Q

def IR2Packet.forgetToIR1 {X : Type u} {A : Type v} {Q : Type w}
    (p : IR2Packet X A Q) : IR1Packet X (Quotient p.observer.zeroSetoid) Q :=
  ⟨p.observer.classReport, p.demand⟩

/-- Theorem certifying that AlephIR must retain IR-2 separately from IR-1. -/
theorem ir1_strictly_weaker_than_ir2 :
    (∀ need : Cycle.C0 → Int, Factors Cycle.d0 need ↔ Factors Cycle.d0twice need) ∧
    (∃ g : Cycle.C1, (∃ f, Cycle.d0 f = g) ∧ ¬ ∃ f, Cycle.d0twice f = g) :=
  Cycle.ir1_does_not_determine_ir2

/-- IR-3: Behavioral / Myhill-Nerode transition unit for operational Lean probing. -/
structure IR3Automaton (X A O : Type) where
  step : X → A → X
  obs  : X → O

def IR3Automaton.Equiv {X A O : Type} (M : IR3Automaton X A O) : X → X → Prop :=
  Aleph.Dynamics.Future M.step M.obs

theorem IR3Automaton.sound_merge_iff_future {X A O : Type}
    (M : IR3Automaton X A O) (R : X → X → Prop) :
    (∃ E : X → X → Prop, Equivalence E ∧ (∀ x y, R x y → E x y) ∧
      (∀ x y, E x y → M.obs x = M.obs y) ∧
      (∀ x y, E x y → ∀ a, E (M.step x a) (M.step y a))) ↔
    ∀ x y, R x y → M.Equiv x y :=
  Aleph.Dynamics.mergeFeasible M.step M.obs R

/-- IR-4: Deductive rule-closure / dependency unit for Lean theorem graphs. -/
structure IR4Closure (X R : Type) where
  rules : Aleph.Erasure.Rules X R
  stock : Sum X R → Prop
  keep  : X → Prop
  forbid : X → Prop

theorem IR4Closure.trim_preserves_safety {X R : Type} (C : IR4Closure X R)
    (D : Sum X R → Prop) (hD : Aleph.Erasure.Sub D C.stock)
    (hSafe : Aleph.Erasure.Safe (Aleph.Erasure.Cl C.rules C.stock) C.forbid)
    (hKeep : Aleph.Erasure.Sub C.keep (Aleph.Erasure.Cl C.rules C.stock)) :
    Aleph.Erasure.Sub (Aleph.Erasure.trim C.rules C.stock D C.keep) C.stock ∧
    Aleph.Erasure.Safe (Aleph.Erasure.Cl C.rules (Aleph.Erasure.trim C.rules C.stock D C.keep)) C.forbid ∧
    Aleph.Erasure.Sub C.keep (Aleph.Erasure.Cl C.rules (Aleph.Erasure.trim C.rules C.stock D C.keep)) :=
  Aleph.Erasure.trimSafe D C.forbid C.keep hD hSafe hKeep

/-! ## 2. Pure-Init Lean Expression Absorption Kernel -/

/-- De Bruijn-normalized AST for harvesting external Lean declarations into `AlephIR`. -/
inductive AbsorbedExpr where
  | bvar  (idx : Nat)
  | sort  (lvl : Nat)
  | const (name : String)
  | app   (fn arg : AbsorbedExpr)
  | lam   (ty body : AbsorbedExpr)
  | pi    (ty body : AbsorbedExpr)
  deriving DecidableEq, Repr

/-- Any operational probe suite over absorbed Lean terms forms an `IR3Automaton`. -/
def probeAutomaton {Act Val : Type}
    (reduce : AbsorbedExpr → Act → AbsorbedExpr)
    (probe : AbsorbedExpr → Val) : IR3Automaton AbsorbedExpr Act Val :=
  ⟨reduce, probe⟩

/-- No sound IR compression pass may merge two Lean terms separated by a probe. -/
theorem probe_obstruction_blocks_merge {Act Val : Type}
    (reduce : AbsorbedExpr → Act → AbsorbedExpr) (probe : AbsorbedExpr → Val)
    {e₁ e₂ : AbsorbedExpr} (h : probe e₁ ≠ probe e₂) :
    ¬ (probeAutomaton reduce probe).Equiv e₁ e₂ :=
  fun hf => h (hf [])

/-- Terms merged by `Future` congruence agree on every probe-factored demand at every step. -/
theorem future_congruence_preserves_demands {Act Val Q : Type}
    (reduce : AbsorbedExpr → Act → AbsorbedExpr) (probe : AbsorbedExpr → Val)
    (need : AbsorbedExpr → Q) (hFac : Factors probe need)
    {e₁ e₂ : AbsorbedExpr} (hEq : (probeAutomaton reduce probe).Equiv e₁ e₂)
    (w : List Act) :
    need (Aleph.Dynamics.run reduce e₁ w) = need (Aleph.Dynamics.run reduce e₂ w) :=
  fiberConstant_of_factors hFac _ _ (hEq w)

/-! ## 3. Verified Absorption Bridges Across All Ten Source Families -/

namespace Bridges

theorem auth_absorbed {P R : Type} (report : P → R) (valid : P → Bool) :
    (∃ auth, Aleph.Models.Auth.FactorsThrough report valid auth) ↔
    (IR1Packet.mk report valid).Decodable := Iff.rfl

theorem capacity_absorbed {X Y : Type} (S : Aleph.Capacity.Stage.{0, 0} X) (need : X → Y) :
    Aleph.Capacity.Resolves need S ↔ FiberConstant (IR1Packet.mk S.rep need).report need := Iff.rfl

theorem cosmos_scope_absorbed :
    ¬ (IR1Packet.mk Aleph.Models.Cosmos.contentOnly Aleph.Models.Cosmos.scopeOf).Decodable :=
  O_blocks_factors Aleph.Models.Cosmos.scope_obstruction

theorem cosmos_memory_absorbed :
    ¬ (IR1Packet.mk Aleph.Models.Cosmos.memoryReport Prod.fst).Decodable :=
  O_blocks_factors Aleph.Models.Cosmos.memory_obstruction

theorem cosmos_silent_absorbed :
    ¬ (IR1Packet.mk Aleph.Models.Cosmos.silentReport (id : Bool → Bool)).Decodable :=
  O_blocks_factors Aleph.Models.Cosmos.silent_obstruction

theorem wordmodel_length_absorbed :
    ¬ (IR1Packet.mk Aleph.Models.WordModel.lengthView Aleph.Models.WordModel.containsB).Decodable :=
  O_blocks_factors Aleph.Models.WordModel.lengthView_obstructs_containsB

theorem woland_depth_absorbed {X R Q : Type} (c : Aleph.Models.Woland.DepthCert X R Q) :
    ¬ (IR1Packet.mk c.base.report c.need).Decodable :=
  O_blocks_factors c.obstructs

theorem later_demand_absorbed {C : Type} [DecidableEq C] {n : Nat} (c : Fin n → C) :
    (∀ d : Fin n → Bool, (IR1Packet.mk c d).Decodable) ↔ Function.Injective c :=
  every_binary_demand_factors_iff_injective c

theorem cycle_exactness_absorbed (g : Cycle.C1) :
    Cycle.IsExact g ↔ (Cycle.certifyGluing g).globallyGreen = true :=
  (Cycle.globallyGreen_iff_exact g).symm

end Bridges
end AlephIR

/-! ## 4. Symbol Game bridge: typed partial rewrites and observed refusal
The Symbol Game's grammar only admits syntax. Its section down-map may
refuse outside its image; representing refusal as an ordinary output
would conflate distinct futures. Here the existing IR-3 criterion applies
to a partial action by adjoining an explicit absorbing failure state.
-/
namespace AlephIR.SymbolGame

variable {X Act Obs : Type}

def partialAutomaton (step : X → Act → Option X) (q : X → Obs) :
    IR3Automaton (Option X) Act (Option Obs) :=
  ⟨fun x a => x.bind (fun t => step t a), Option.map q⟩

theorem refusal_absorbing (step : X → Act → Option X) (q : X → Obs)
    (a : Act) : (partialAutomaton step q).step none a = none := rfl

theorem refusal_blocks_merge (step : X → Act → Option X) (q : X → Obs)
    (x y z : X) (a : Act)
    (hx : step x a = none) (hy : step y a = some z) :
    ¬ (partialAutomaton step q).Equiv (some x) (some y) := by
  intro h
  have e := h [a]
  change (step x a).map q = (step y a).map q at e
  rw [hx, hy] at e
  cases e

/-- IR-1 exposition of the same one-step IR-3 obstruction: identical
current reports but distinct demands (success vs. refusal). -/
def continuationPacket (step : X → Act → Option X) (q : X → Obs)
    (a : Act) : IR1Packet X Obs (Option Obs) :=
  ⟨q, fun x => (step x a).map q⟩

theorem refusal_obstruction (step : X → Act → Option X) (q : X → Obs)
    (x y z : X) (a : Act) (same : q x = q y)
    (hx : step x a = none) (hy : step y a = some z) :
    (continuationPacket step q a).Obstructed x y := by
  refine ⟨same, ?_⟩
  change (step x a).map q ≠ (step y a).map q
  rw [hx, hy]
  intro e
  cases e

theorem refusal_blocks_decoder (step : X → Act → Option X) (q : X → Obs)
    (x y z : X) (a : Act) (same : q x = q y)
    (hx : step x a = none) (hy : step y a = some z) :
    ¬ (continuationPacket step q a).Decodable :=
  AlephCore.Kernel.O_blocks_factors (refusal_obstruction step q x y z a same hx hy)

/-- Explicit typed section; neither an arbitrary total forget nor a
license to descend through malformed syntax. -/
structure PartialSection (A B : Type) where
  up : A → B
  down : B → Option A
  image : ∀ a b, down b = some a ↔ up a = b

theorem PartialSection.cancel {A B : Type} (s : PartialSection A B) (a : A) :
    s.down (s.up a) = some a := (s.image _ _).mpr rfl

theorem PartialSection.refuses_iff {A B : Type} (s : PartialSection A B) (b : B) :
    s.down b = none ↔ ∀ a, s.up a ≠ b := by
  constructor
  · intro h a e
    have k := (s.image a b).mpr e
    rw [h] at k
    cases k
  · intro h
    cases e : s.down b with
    | none => rfl
    | some a => exact False.elim (h a ((s.image a b).mp e))

end AlephIR.SymbolGame
