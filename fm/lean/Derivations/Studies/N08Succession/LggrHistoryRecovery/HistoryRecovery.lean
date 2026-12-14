import WitnessedDifference.PrefixEndpointAdmissibility
import LggrVII
import Aleph.«1.1.0.0.201.LggrVIII»

/-! Exact source correspondence for C06-C10. Finite-history mathematics is
recovered by applying DER-208; the published source modules are unchanged. -/
namespace LggrHistoryRecovery
open WitnessedDifference
open ComponentReports (qabs)

theorem abs7 (x : Int) : LggrVII.absInt x = qabs x := by
  unfold LggrVII.absInt qabs
  split <;> split <;> omega
theorem abs8 (x : Int) : LggrVIII.absInt x = qabs x := by
  unfold LggrVIII.absInt qabs
  split <;> split <;> omega

theorem endpoint_eq : ∀ H : List Int, LggrVIII.historyEndpoint H = PrefixEndpointAdmissibility.endpoint H
  | [] => rfl
  | [_] => rfl
  | _::y::ys => endpoint_eq (y::ys)

theorem endpointState_eq (x : Int) (xs : List Int) :
    LggrVIII.endpointState x xs = PrefixEndpointAdmissibility.endpoint (x::xs) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => exact ih y

theorem steps_eq (x : Int) (xs : List Int) : LggrVIII.stepDiffs x xs = PrefixEndpointAdmissibility.signedSteps x xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp only [LggrVIII.stepDiffs,PrefixEndpointAdmissibility.signedSteps,ih]

theorem sum_eq (xs : List Int) : LggrVIII.sumInt xs = PrefixEndpointAdmissibility.sumInt xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [LggrVIII.sumInt,PrefixEndpointAdmissibility.sumInt,ih]

theorem endpoint_iff (B : Int) (H : List Int) :
    LggrVIII.EndpointBounded B H ↔ PrefixEndpointAdmissibility.EndpointBounded B H := by
  cases H with
  | nil => rfl
  | cons x xs => simp only [LggrVIII.EndpointBounded,PrefixEndpointAdmissibility.EndpointBounded,endpoint_eq,abs8]

theorem prefix_iff (B : Int) (H : List Int) :
    LggrVIII.PrefixBounded B H ↔ PrefixEndpointAdmissibility.PrefixBounded B H := by
  cases H with
  | nil => rfl
  | cons x xs => simp only [LggrVIII.PrefixBounded,PrefixEndpointAdmissibility.PrefixBounded,abs8]

theorem unsigned_steps_eq (x : Int) (xs : List Int) :
    LggrVIII.unsignedStepMagnitudes x xs = PrefixEndpointAdmissibility.unsignedSteps x xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp only [LggrVIII.unsignedStepMagnitudes,PrefixEndpointAdmissibility.unsignedSteps,abs8,ih]

theorem unsigned_report_eq (H : List Int) : LggrVIII.unsignedHistoryReport H = PrefixEndpointAdmissibility.unsignedReport H := by
  cases H with
  | nil => rfl
  | cons x xs => exact unsigned_steps_eq x xs

theorem query_eq (H : List Int) : LggrVIII.endpointHistoryQuery H = PrefixEndpointAdmissibility.endpointQuery 1 H := by
  cases H with
  | nil => rfl
  | cons x xs =>
    unfold LggrVIII.endpointHistoryQuery PrefixEndpointAdmissibility.endpointQuery
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, decide_eq_true_eq]
    simp only [PrefixEndpointAdmissibility.EndpointBounded, endpoint_eq, abs8]

theorem tuple_steps_iff (B x0 x1 x2 : Int) :
    LggrVII.LocalStepsBounded B x0 x1 x2 ↔ PrefixEndpointAdmissibility.StepsBounded B [x0,x1,x2] := by
  simp only [LggrVII.LocalStepsBounded,PrefixEndpointAdmissibility.StepsBounded,abs7,and_true]

theorem tuple_endpoint_iff (B x0 x1 x2 : Int) :
    LggrVII.EndpointBounded B x0 x2 ↔ PrefixEndpointAdmissibility.EndpointBounded B [x0,x1,x2] := by
  simp only [LggrVII.EndpointBounded,PrefixEndpointAdmissibility.EndpointBounded,PrefixEndpointAdmissibility.endpoint,abs7]

/-- The source tuple predicate omits the baseline; its nonempty conjunction
already forces a nonnegative budget, so the general equivalence needs no guard. -/
theorem tuple_prefix_iff (B x0 x1 x2 x3 : Int) :
    LggrVII.EveryPrefixBounded3 B x0 x1 x2 x3 ↔ PrefixEndpointAdmissibility.PrefixBounded B [x0,x1,x2,x3] := by
  simp only [LggrVII.EveryPrefixBounded3,LggrVII.EndpointBounded,abs7]
  constructor
  · intro h x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := h.1
      unfold qabs at *
      split <;> split at h1 <;> omega
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  · intro h
    exact ⟨h x1 (by simp),h x2 (by simp),h x3 (by simp)⟩

/-- C06 arbitrary history, applied to the actual source definitions. -/
theorem recover_telescoping (x : Int) (xs : List Int) :
    LggrVIII.sumInt (LggrVIII.stepDiffs x xs) = LggrVIII.endpointState x xs-x := by
  rw [sum_eq,steps_eq,endpointState_eq]
  exact PrefixEndpointAdmissibility.sum_signedSteps x xs

theorem recover_two_step (x0 x1 x2 : Int) : (x1-x0)+(x2-x1)=x2-x0 := by
  have h := PrefixEndpointAdmissibility.sum_signedSteps x0 [x1,x2]
  simpa only [PrefixEndpointAdmissibility.sumInt,PrefixEndpointAdmissibility.signedSteps,PrefixEndpointAdmissibility.endpoint,Int.add_zero] using h

theorem recover_three_step (x0 x1 x2 x3 : Int) :
    (x1-x0)+(x2-x1)+(x3-x2)=x3-x0 := by
  have h := PrefixEndpointAdmissibility.sum_signedSteps x0 [x1,x2,x3]
  simpa only [PrefixEndpointAdmissibility.sumInt,PrefixEndpointAdmissibility.signedSteps,PrefixEndpointAdmissibility.endpoint,Int.add_zero,Int.add_assoc] using h

/-- C07 exact original separation, using the canonical instance. -/
theorem recover_local_not_endpoint :
    LggrVII.LocalStepsBounded 1 0 1 2 ∧ ¬ LggrVII.EndpointBounded 1 0 2 := by
  rw [tuple_steps_iff,tuple_endpoint_iff 1 0 1 2]
  exact ⟨PrefixEndpointAdmissibility.steps_not_endpoint.1,PrefixEndpointAdmissibility.steps_not_endpoint.2.1⟩

theorem recover_prefix_implies_endpoint (B : Int) (H : List Int)
    (h : LggrVIII.PrefixBounded B H) : LggrVIII.EndpointBounded B H :=
  (endpoint_iff B H).mpr (PrefixEndpointAdmissibility.prefix_implies_endpoint B H ((prefix_iff B H).mp h))

/-- Both source C08 list conjuncts, not only the separation instance. -/
theorem recover_prefix_strict :
    (∀ B H, LggrVIII.PrefixBounded B H → LggrVIII.EndpointBounded B H) ∧
    (LggrVIII.EndpointBounded 1 [0,1,2,1] ∧ ¬ LggrVIII.PrefixBounded 1 [0,1,2,1]) := by
  refine ⟨recover_prefix_implies_endpoint,?_,?_⟩
  · exact (endpoint_iff _ _).mpr PrefixEndpointAdmissibility.endpoint_not_implies_prefix.1
  · intro h
    exact PrefixEndpointAdmissibility.endpoint_not_implies_prefix.2 ((prefix_iff _ _).mp h)

theorem recover_tuple_prefix_strict :
    (∀ B x0 x1 x2 x3 : Int, LggrVII.EveryPrefixBounded3 B x0 x1 x2 x3 →
      LggrVII.EndpointBounded B x0 x3) ∧
    (LggrVII.EndpointBounded 1 0 1 ∧ ¬ LggrVII.EveryPrefixBounded3 1 0 1 2 1) := by
  constructor
  · intro B x0 x1 x2 x3 h
    have hc := PrefixEndpointAdmissibility.prefix_implies_endpoint B [x0,x1,x2,x3] ((tuple_prefix_iff ..).mp h)
    simpa only [PrefixEndpointAdmissibility.EndpointBounded,PrefixEndpointAdmissibility.endpoint,LggrVII.EndpointBounded,abs7] using hc
  · constructor
    · simpa only [PrefixEndpointAdmissibility.EndpointBounded,PrefixEndpointAdmissibility.endpoint,LggrVII.EndpointBounded,abs7] using PrefixEndpointAdmissibility.endpoint_not_implies_prefix.1
    · intro h
      exact PrefixEndpointAdmissibility.endpoint_not_implies_prefix.2 ((tuple_prefix_iff ..).mp h)

theorem recover_stream_collision :
    LggrVIII.IsCollision LggrVIII.unsignedHistoryReport LggrVIII.endpointHistoryQuery
      [0,1,0] [0,1,2] := by
  unfold LggrVIII.IsCollision
  rw [unsigned_report_eq,unsigned_report_eq,query_eq,query_eq]
  have h := PrefixEndpointAdmissibility.unsigned_report_collision
  exact ⟨h.1.trans h.2.1.symm,by rw [h.2.2.1,h.2.2.2]; decide⟩

theorem recover_tuple_collision :
    LggrVII.IsCollision LggrVII.unsignedTwoStepReport LggrVII.endpointQueryBool
      (0,1,0) (0,1,2) := by
  have h := PrefixEndpointAdmissibility.unsigned_report_collision
  have he : LggrVII.endpointQueryBool (0,1,0) ≠ LggrVII.endpointQueryBool (0,1,2) := by
    change PrefixEndpointAdmissibility.endpointQuery 1 [0,1,0] ≠ PrefixEndpointAdmissibility.endpointQuery 1 [0,1,2]
    rw [h.2.2.1,h.2.2.2]
    decide
  exact ⟨by decide,he⟩

theorem recover_signed_separation :
    PrefixEndpointAdmissibility.signedReport [0,1,0] ≠ PrefixEndpointAdmissibility.signedReport [0,1,2] := by
  intro h
  have hq := PrefixEndpointAdmissibility.signed_report_fiber_constant 1 (by decide) [0,1,0] [0,1,2] h
  have hc := PrefixEndpointAdmissibility.unsigned_report_collision
  rw [hc.2.2.1,hc.2.2.2] at hq
  cases hq

/-- C10 persistence is the existing canonical theorem through prefix_iff. -/
theorem recover_breach_persistence (B : Int) (H H' : List Int)
    (h : ¬ LggrVIII.PrefixBounded B H) : ¬ LggrVIII.PrefixBounded B (H++H') := by
  intro hext
  apply PrefixEndpointAdmissibility.prefix_breach_persists B H H'
  · exact fun hc => h ((prefix_iff B H).mpr hc)
  · exact (prefix_iff B (H++H')).mp hext

#print axioms recover_telescoping
#print axioms recover_two_step
#print axioms recover_three_step
#print axioms recover_local_not_endpoint
#print axioms recover_prefix_implies_endpoint
#print axioms recover_prefix_strict
#print axioms recover_tuple_prefix_strict
#print axioms recover_stream_collision
#print axioms recover_tuple_collision
#print axioms recover_signed_separation
#print axioms recover_breach_persistence
end LggrHistoryRecovery
