import AlephCore.«2.0.LocalCuts»
import AlephCore.«2.1.ContextualBounds»
import AlephCore.«2.2.Transport»

/-! Rounds 8–10. Finite tests on supplied presentations.
AuthorityEffect: None. No step converts a successful test into authority. -/
namespace AlephCore.DefectCoupling
set_option autoImplicit false

-- Three independent inputs to a chosen coupling. This coupling is extra data.
structure Defect where
  elapsed : Int
  excess : Int
  oddLoop : Bool

def defects (a b : Int) (e : Bool → Bool → Int) (x y z : Bool) : Defect :=
  ⟨a-b, ContextualBounds.score e - 50, x ^^ y ^^ z⟩

abbrev V := Int × Int
abbrev Op := V → V
def seqOp (d : Defect) : Op := fun p => (p.1 + d.elapsed*p.2,p.2)
def ctxOp (d : Defect) : Op := fun p => (p.1,p.2 + d.excess*p.1)
def comm (f g : Op) (p : V) : V :=
  ((f (g p)).1 - (g (f p)).1, (f (g p)).2 - (g (f p)).2)
def mixed (d : Defect) (p : V) :=
  let r := comm (seqOp d) (ctxOp d) p
  if d.oddLoop then Transport.neg r else r

def sample := defects 10 6 ContextualBounds.corr true false false

theorem controls :
    mixed sample (1,0) = (-80,0) ∧
    mixed {sample with elapsed := 0} (1,0) = (0,0) ∧
    mixed {sample with excess := 0} (1,0) = (0,0) ∧
    mixed {sample with oddLoop := false} (1,0) = (80,0) := by decide

-- A fixed-order circuit already distinguishes XZ from ZX on vectors.
-- An interference test additionally requires coherent control of order.
def xGate : Op := fun p => (p.2,p.1)
def zGate : Op := fun p => (p.1,-p.2)
theorem order_control :
    comm xGate zGate (1,0) = (0,2) ∧
    comm xGate xGate (1,0) = (0,0) ∧
    xGate (zGate (1,0)) = Transport.neg (zGate (xGate (1,0))) := by decide

-- A finite trace adapter requires all readouts and both traces explicitly.
structure Readings (s : LocalCuts.Signature) where
  ticks : LocalCuts.Fragment s → Int
  table : LocalCuts.Fragment s → Bool → Bool → Int
  signs : LocalCuts.Fragment s → Bool × Bool × Bool

def compareCuts {s : LocalCuts.Signature} (r : Readings s)
    (u v : LocalCuts.Fragment s) : Defect :=
  let (x,y,z) := r.signs u
  defects (r.ticks u) (r.ticks v) (r.table u) x y z

-- To assert a bridge, supply a map and a proof on a separately specified
-- domain. There is deliberately no default interpretation or instance.
inductive Target where
  | gr | qm | gravityDynamics | continuum | cosmology | consciousness

structure Obligation (t : Target) (X Y : Type) (law : X → Y → Prop) where
  interpret : X → Y
  adequate : ∀ x, law x (interpret x)

inductive Loss where
  | collision | unavailableDecoder | erasedRecord | phase | hiddenSuffix

def obstruction (k : Loss) : Prop :=
  match k with
  | .collision => ¬ Kernel.Factors (fun _ : Bool => ()) (id : Bool → Bool)
  | .unavailableDecoder => ¬ Kernel.Factors Kernel.emptyReport Kernel.emptyAnswer
  | .erasedRecord => ∀ s (xs : LocalCuts.Fragment s) (log : List (LocalCuts.Fragment s)),
      LocalCuts.forget (s := s) (xs :: log) = log
  | .phase => ∀ u : Int, Transport.ordinary u (-u) = 0
  | .hiddenSuffix => ¬ Kernel.Factors Transport.exterior (fun m => m.1)

theorem audit (k : Loss) : obstruction k := by
  cases k with
  | collision => exact LocalCuts.lost_token
  | unavailableDecoder => exact Kernel.empty_source_no_O_and_no_factors.2
  | erasedRecord => exact fun s => LocalCuts.erase_after_write (s := s)
  | phase => exact fun u => (Transport.projections u).1
  | hiddenSuffix => exact Transport.early_loss

end AlephCore.DefectCoupling

#print axioms AlephCore.LocalCuts.hold_iff
#print axioms AlephCore.LocalCuts.bind_quiet
#print axioms AlephCore.LocalCuts.growth
#print axioms AlephCore.LocalCuts.pending_forever
#print axioms AlephCore.LocalCuts.future_split
#print axioms AlephCore.LocalCuts.reunion
#print axioms AlephCore.ContextualBounds.noPositiveJoint
#print axioms AlephCore.ContextualBounds.tsirelson
#print axioms AlephCore.ContextualBounds.Process.positive
#print axioms AlephCore.ContextualBounds.Process.normalize
#print axioms AlephCore.ContextualBounds.Process.forbidden
#print axioms AlephCore.ContextualBounds.Process.orderBound
#print axioms AlephCore.ContextualBounds.Process.game
#print axioms AlephCore.Transport.odd
#print axioms AlephCore.Transport.relational
#print axioms AlephCore.Transport.lifted
#print axioms AlephCore.Transport.fiber
#print axioms AlephCore.Transport.reversible
#print axioms AlephCore.DefectCoupling.controls
#print axioms AlephCore.DefectCoupling.audit
