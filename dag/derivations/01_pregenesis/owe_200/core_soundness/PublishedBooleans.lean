import EnvironmentSemantics
import FivePrinciples
import Owe200.AssemblyLogic
import Owe200.ForkDependentProduct

namespace Owe200.CoreModel.PublishedBooleans

open Lean Lean4Lean Owe200.DeclarationBridge Owe200.PublishedPrinciples

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

/-- A typed application spine can only refer to a declared constant. -/
theorem declared_head {E : VEnv} (ord : E.Ordered) {U Γ A n ls} (wf : OnCtx Γ (E.IsType U))
    (args : List VExpr) (typed : E.HasType U Γ (args.foldl .app (.const n ls)) A) : E.contains n := by
  have head (f : VExpr) (terms : List VExpr) (s : Supported E (terms.foldl .app f)) : Supported E f := by
    induction terms generalizing f with
    | nil => exact s
    | cons _ _ ih => exact (ih _ s).1
  exact head _ args (supported_typed ord wf typed)

/-- The original, ordered five-formula environment cannot type the
    corrected recursor under its native name, at any type and any spine. -/
theorem original_has_no_recursor {U Γ A ls} (wf : OnCtx Γ (formulaEnv.IsType U)) (args : List VExpr) :
    ¬ formulaEnv.HasType U Γ (args.foldl .app (.const ``Bool.rec ls)) A := by
  intro h
  have ⟨ci, found⟩ := declared_head environment_ordered wf args h
  have absent : formulaEnv.constants ``Bool.rec = none := by rfl
  rw [absent] at found
  cases found

private def bit (b : Bool) : VExpr := .const (if b then ``Bool.true else ``Bool.false) []
private def boolType : VExpr := .const ``Bool []
private def motive : VExpr := .forallE boolType (.sort (.param 0))

private def bindBranches (bind : VExpr → VExpr → VExpr) (body : VExpr) : VExpr :=
  bind motive (bind (.app (.bvar 0) (bit false)) (bind (.app (.bvar 1) (bit true)) body))

def header : VConstVal :=
  ⟨⟨1, bindBranches .forallE (.forallE boolType (.app (.bvar 3) (.bvar 0)))⟩, ``Bool.rec⟩

def computation (b : Bool) : VDefEq :=
  let partialApp := VExpr.app (.app (.app (.const ``Bool.rec [.param 0]) (.bvar 2)) (.bvar 1)) (.bvar 0)
  ⟨1, bindBranches .lam (.app partialApp (bit b)),
    bindBranches .lam (.bvar (if b then 0 else 1)), bindBranches .forallE (.app (.bvar 2) (bit b))⟩

def withHeader : VEnv := (addHeader formulaEnv header).getD .empty
def repaired : VEnv := (withHeader.addDefEq (computation false)).addDefEq (computation true)

theorem repaired_ordered : repaired.Ordered := by
  have ord := addHeader_ordered (ci := header) (F := withHeader) environment_ordered rfl
  have first : (computation false).WF withHeader := ⟨inferred_hasType rfl, inferred_hasType rfl⟩
  have second : (computation true).WF withHeader := ⟨inferred_hasType rfl, inferred_hasType rfl⟩
  exact .defeq (.defeq ord first) ⟨second.1.mono VEnv.addDefEq_le, second.2.mono VEnv.addDefEq_le⟩

/-- Both constructor conversions hold in arbitrary contexts and at any
    scoped motive universe, with their dependent result types. -/
theorem constructor_conversion (b : Bool) (U : Nat) (Γ : List VExpr) (l : VLevel) (scope : l.WF U) :
    repaired.IsDefEq U Γ ((computation b).lhs.instL [l]) ((computation b).rhs.instL [l])
      ((computation b).type.instL [l]) := by
  have member : repaired.defeqs (computation b) := by
    cases b
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  exact .extra member (by simpa using scope) rfl

/-- These three closed obligations suffice for the repaired presentation:
    the full polymorphic header and the two native constructor equations.
    The old constant valuation already supplies the Boolean type and tags. -/
theorem repaired_meaning {D : Type v} {M : Operations D} {C : Symbols D}
    (old : Satisfies M C formulaEnv)
    (recursor : ∀ vs : List Nat, vs.length = 1 →
      M.mem (C ``Bool.rec vs) (eval M C vs (fun _ => M.sort 0) header.type))
    (casesAgree : ∀ b (vs : List Nat), vs.length = 1 →
      eval M C vs (fun _ => M.sort 0) (computation b).lhs =
        eval M C vs (fun _ => M.sort 0) (computation b).rhs) :
    Satisfies M C repaired := by
  have added : formulaEnv.addConst ``Bool.rec header.toVConstant = some withHeader := by rfl
  have model := old.add_header added recursor
  refine ⟨model.header, ?_⟩
  intro eqn present vs size
  rcases present with rfl | rfl | prior
  · exact casesAgree true vs size
  · exact casesAgree false vs size
  · exact model.equation prior vs size

namespace Diagrams
open Owe200.ForkPi

/-- Constant tags give a dependent eliminator compatible with both arrows.
    This applies to any type of tags supplied with branches, including Bool. -/
def discrete (Γ : Ctx.{u}) (S : Type v) : Ty Γ :=
  ⟨fun _ => S, fun _ _ => S, fun _ _ x => x⟩

def fibre {Γ : Ctx.{u}} {S : Type v} (B : Fam.{w,u,v+1} (discrete Γ S)) (s : S) : Ty Γ :=
  ⟨fun γ => B.root γ s, fun i γ => B.leaf i γ s, fun i γ => B.go i γ s⟩

def eliminate {Γ : Ctx.{u}} {S : Type v} {B : Fam.{w,u,v+1} (discrete Γ S)}
    (branches : ∀ s, Tm (fibre B s)) : Body B :=
  ⟨fun γ s => (branches s).root γ, fun i γ s => (branches s).leaf i γ, fun i γ s => (branches s).comm i γ⟩

theorem compute {Γ : Ctx.{u}} {S : Type v} {B : Fam.{w,u,v+1} (discrete Γ S)}
    (branches : ∀ s, Tm (fibre B s)) (s : S) (γ : Γ.root) (i : Bool) (d : Γ.leaf i) :
    (eliminate branches).root γ s = (branches s).root γ ∧
      (eliminate branches).leaf i d s = (branches s).leaf i d := ⟨rfl, rfl⟩

end Diagrams

namespace Tracked
open Owe200.Assembly

theorem compute {Γ : Obj.{u}} (B : Γ.El → Bool → Obj.{v})
    (f : Section Γ (fun γ => B γ false)) (t : Section Γ (fun γ => B γ true)) (γ : Γ.El) :
    (bitCase B f t).value ⟨γ, false⟩ = f.value γ ∧
      (bitCase B f t).value ⟨γ, true⟩ = t.value γ := ⟨rfl, rfl⟩

end Tracked

universe u

private noncomputable def onFalse (P : Bool → Sort u) (f : P false) (t : P true) : P false := @Bool.rec P f t false
private noncomputable def onTrue (P : Bool → Sort u) (f : P false) (t : P true) : P true := @Bool.rec P f t true

run_cmd do
  let seed := (← mkEmptyEnvironment 0).toKernelEnv
  let some kernel := Owe200.TargetEnvironment.replay seed (formers ++ bodies) | throwError "Replay failed"
  let env := Environment.ofKernelEnv kernel
  let some (.recInfo recursor) := kernel.find? ``Bool.rec | throwError "Missing Bool.rec"
  let [p] := recursor.levelParams | throwError "Expected the motive universe"
  let term := mkConst ``Bool.rec [.param p]
  unless recursor.all == [``Bool] && recursor.numParams == 0 && recursor.numIndices == 0 &&
      recursor.numMotives == 1 && recursor.numMinors == 2 && recursor.rules.length == 2 &&
      decide (lower [p] recursor.type = some header.type) &&
      Owe200.CorrectedHost.observes env [p] [] term term recursor.type do
    throwError "The native signature or judgment differs"
  logInfo "The corrected five-formula environment types Bool.rec at its full dependent signature"
  for (b, name, ctor) in [(false, ``onFalse, ``Bool.false), (true, ``onTrue, ``Bool.true)] do
    let redex ← getConstInfoDefn name
    let some rule := recursor.rules.find? (·.ctor == ctor) | throwError "Missing rule for {ctor}"
    unless rule.nfields == 0 && decide (lower [p] rule.rhs = some (computation b).rhs) &&
        decide (lower redex.levelParams redex.value = some (computation b).lhs) &&
        decide (lower redex.levelParams redex.type = some (computation b).type) do
      throwError "The stored rule or closed dependent redex differs for {ctor}"
    let rhs := rule.rhs.instantiateLevelParams [p] (redex.levelParams.map Level.param)
    unless Owe200.CorrectedHost.observes env redex.levelParams [] redex.value rhs redex.type do
      throwError "The corrected kernel rejected the dependent computation for {ctor}"
    logInfo m!"{ctor}: native typed conversion and stored branch match the virtual equation"

#print axioms declared_head
#print axioms original_has_no_recursor
#print axioms repaired_ordered
#print axioms repaired_meaning
#print axioms constructor_conversion
#print axioms Diagrams.compute
#print axioms Tracked.compute

end Owe200.CoreModel.PublishedBooleans
