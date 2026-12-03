import Continuation
import Derivation.ThreePointMapInvalidation

namespace ComputationReview.LiveQuotientContinuation

open DiffInterface

variable {X R : Type} {S : Stage X R} {G : StageMaps S}

abbrev Live (S : Stage X R) := {x : X // S.live x}
abbrev Declared (G : StageMaps S) := {f : X → X // f ∈ G.maps}

/-- Restrict the refined observer's zero equivalence to live representatives. -/
def liveSetoid (C : ClosureStep S G) : Setoid (Live S) where
  r x y := ZeroRel C.obs' x.val y.val
  iseqv := ⟨fun x => C.obs'.zero_refl x.val, fun h => C.obs'.zero_symm h,
    fun h k => C.obs'.zero_trans h k⟩

def report (C : ClosureStep S G) (x : Live S) : Quotient (liveSetoid C) :=
  Quotient.mk (liveSetoid C) x

theorem report_eq_iff (C : ClosureStep S G) (x y : Live S) :
    report C x = report C y ↔ ZeroRel C.obs' x.val y.val :=
  ⟨Quotient.exact, @Quotient.sound _ (liveSetoid C) x y⟩

def successor (G : StageMaps S) (x : Live S) (a : Declared G) : Live S :=
  ⟨a.val x.val, G.live_pres a.val a.property x.val x.property⟩

/-- Every declared map is enabled at every live state. -/
def step (G : StageMaps S) (x : Live S) (a : Declared G) : Option (Live S) :=
  some (successor G x a)

theorem preservesMaps_iff_equal_futures (C : ClosureStep S G) :
    C.PreservesMaps ↔
      ∀ x y : Live S, report C x = report C y →
        Continuation.FutureEq (step G) (report C) x y := by
  rw [Continuation.record_suffices_iff]
  constructor
  · intro preserves x y same
    refine ⟨same, fun a => ?_⟩
    exact (report_eq_iff C (successor G x a) (successor G y a)).2
      (preserves a.val a.property x.val y.val x.property y.property ((report_eq_iff C x y).1 same))
  · intro stable f hf x y hx hy hz
    let u : Live S := ⟨x, hx⟩
    let v : Live S := ⟨y, hy⟩
    let a : Declared G := ⟨f, hf⟩
    exact (report_eq_iff C (successor G u a) (successor G v a)).1
      ((stable u v ((report_eq_iff C u v).2 hz)).2 a)

namespace ThreePointControl
open DiffInterface.ThreePoint

/-- The same initial report at 0 and 1 splits after the one-letter word [g]. -/
theorem singleton_distinguishes :
    let x : Live ThreePoint.S := ⟨0, True.intro⟩
    let y : Live ThreePoint.S := ⟨1, True.intro⟩
    let a : Declared ThreePoint.G := ⟨g, g_mem⟩
    report C x = report C y ∧
      Continuation.observe (step ThreePoint.G) (report C) x [a] ≠
      Continuation.observe (step ThreePoint.G) (report C) y [a] := by
  dsimp only
  obtain ⟨_, hx, hy, same, split⟩ := g_zero_pres_counterexample
  let x : Live ThreePoint.S := ⟨0, hx⟩
  let y : Live ThreePoint.S := ⟨1, hy⟩
  let a : Declared ThreePoint.G := ⟨g, g_mem⟩
  refine ⟨(report_eq_iff C x y).2 same, fun equal => ?_⟩
  exact split ((report_eq_iff C (successor ThreePoint.G x a) (successor ThreePoint.G y a)).1
    (Option.some.inj equal))

theorem equal_reports_do_not_suffice :
    ¬ ∀ x y : Live ThreePoint.S, report C x = report C y →
      Continuation.FutureEq (step ThreePoint.G) (report C) x y :=
  fun h => not_preservesMaps ((preservesMaps_iff_equal_futures C).2 h)

end ThreePointControl
end ComputationReview.LiveQuotientContinuation
