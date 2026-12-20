import One.«8.0.WitnessedDifference»
import One.«1.6.DemandRelativeElimination»
import One.«2.2.Transport»
import One.«5.3.GaussianRationals»
import One.«7.2.GenesisGluingAndBell»

set_option autoImplicit false

/-! First bridge to masters. Carriers and operations are local presentation
parameters, not an ambient physical universe. No physical necessity claim. -/
namespace One.PhysicsAscent

open Aleph.Models.WitnessedDifference

theorem mark_obstruction {X : Type} [DecidableEq X]
    (d : PrimitiveDifference X) :
    One.Kernel.O (fun _ : X => ()) d.parity d.left d.right :=
  ⟨rfl, d.parity_separates_marks⟩

/-- The joint report is sufficient exactly when its fibers preserve the demand.
No separate sufficiency of either component is required. -/
theorem joint_descent {X P Q Y : Type}
    (p : X → P) (q : X → Q) (f : X → Y)
    (hs : Function.Surjective (fun x => (p x, q x))) :
    One.Kernel.Factors (fun x => (p x, q x)) f ↔
      ∀ x y, p x = p y → q x = q y → f x = f y := by
  rw [Descent.function_descends_iff_fiber_constant _ _ hs]
  constructor
  · intro h x y hp hq
    exact h (Prod.ext hp hq)
  · intro h x y he
    exact h x y (congrArg Prod.fst he) (congrArg Prod.snd he)

/-- Future indistinguishability is stable under an admitted update.
This is a reuse of DRE, not a new physical time coordinate. -/
theorem future_update {X C O : Type} (step : C → X → X)
    (obs : X → O) (x y : X) (k : C)
    (h : DRE.obsEq step obs x y) :
    DRE.obsEq step obs (step k x) (step k y) := by
  intro w
  exact h (k :: w)

/-- Same coarse clock endpoint, distinct internal quadratic cost.
An explicit Lift witness; no assertion of physical action selection. -/
def clockCost (u v : Int) : Int := u*u + v*v
theorem clock_collision :
    One.Kernel.O (fun p : Int × Int => p.1+p.2)
      (fun p => clockCost p.1 p.2) (1,1) (0,2) := by
  exact ⟨by decide, by decide⟩

/-- Signed transport has a nontrivial cycle obstruction. -/
theorem odd_transport :
    ¬ ∃ a b c : Bool, (a ^^ b) = true ∧
      (b ^^ c) = true ∧ (c ^^ a) = true := by
  apply One.Transport.odd true true true
  decide

end One.PhysicsAscent
