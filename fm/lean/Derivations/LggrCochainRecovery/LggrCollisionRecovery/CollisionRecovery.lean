import LggrVII
import Aleph.«1.1.0.0.201.LggrVIII»
import WitnessedDifference.FiberMinimaxAcceptor
namespace LggrCollisionRecovery

theorem recover_collision {X A B : Type} (p : X → A) (q : X → B)
    (x y : X) (h : LggrVII.IsCollision p q x y) : ¬ LggrVII.FactorsThrough p q := by
  intro ⟨d, hd⟩
  exact WitnessedDifference.FiberMinimaxAcceptor.no_exact_evaluator_of_collision p q (fun z => d (p z))
    (fun _ _ same => congrArg d same) ⟨x, y, h.1, h.2⟩ hd

theorem recover_postprocessing {X A A' B : Type} (p : X → A) (f : A → A') (q : X → B)
    (x y : X) (h : LggrVII.IsCollision p q x y) : LggrVII.IsCollision (fun z => f (p z)) q x y :=
  ⟨congrArg f h.1, h.2⟩

theorem recover_ceiling {X A B : Type} [DecidableEq B] (p : X → A) (q : X → B) (e : A → B)
    (x y : X) (h : LggrVII.IsCollision p q x y) : e (p x) ≠ q x ∨ e (p y) ≠ q y :=
  WitnessedDifference.FiberMinimaxAcceptor.verdict_ceiling_comp p q e x y h.1 h.2

theorem recover_extension {X A B : Type} (p : X → A) (q : X → B) (ts us : List X)
    (h : LggrVIII.HasCollision p q ts) (sub : ∀ z, z ∈ ts → z ∈ us) : LggrVIII.HasCollision p q us :=
  WitnessedDifference.FiberMinimaxAcceptor.trace_collision_mono p q ts us sub h

theorem recover_stream_postprocessing {X A A' B : Type} (p : X → A) (f : A → A') (q : X → B)
    (ts : List X) (h : LggrVIII.HasCollision p q ts) : LggrVIII.HasCollision (fun z => f (p z)) q ts := by
  obtain ⟨x, hx, y, hy, same, different⟩ := h
  exact ⟨x, hx, y, hy, congrArg f same, different⟩

theorem recover_stream_ceiling {X A B : Type} [DecidableEq B] (p : X → A) (q : X → B) (e : A → B)
    (ts : List X) (h : LggrVIII.HasCollision p q ts) : ∃ x ∈ ts, e (p x) ≠ q x :=
  WitnessedDifference.FiberMinimaxAcceptor.streaming_verdict_ceiling p q (fun z => e (p z))
    (fun _ _ same => congrArg e same) ts h

#print axioms recover_collision
#print axioms recover_postprocessing
#print axioms recover_ceiling
#print axioms recover_extension
#print axioms recover_stream_postprocessing
#print axioms recover_stream_ceiling
 theorem recover_single_error_bound {X A B : Type} [DecidableEq B]
    (p : X → A) (q : X → B) (E : A → B) (x y : X)
    (hcol : LggrVII.IsCollision p q x y) :
    LggrVIII.statePredictionError p q E x + LggrVIII.statePredictionError p q E y ≥ 1 := by
  have h := WitnessedDifference.FiberMinimaxAcceptor.verdict_ceiling_comp p q E x y hcol.1 hcol.2
  rcases h with hx | hy
  · unfold LggrVIII.statePredictionError
    rw [if_neg hx]
    split <;> decide
  · unfold LggrVIII.statePredictionError
    rw [if_neg hy]
    split <;> decide

#print axioms recover_single_error_bound
end LggrCollisionRecovery
