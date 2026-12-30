import MinimaxRecovery
import LggrVII
import Aleph.«1.1.0.0.201.LggrVIII»

namespace LggrMinimaxRecovery
open WitnessedDifference ComponentReports

theorem source_abs (x : Int) : LggrVII.absInt x = qabs x := by
  unfold LggrVII.absInt qabs
  split <;> split <;> omega

/-- Reuse all four conjuncts of the byte-preserved source proof. -/
theorem source_two_point (a b z m : Int) (hab : a ≤ b) (hmid : a+b=2*m) :
    qabs (a-z)+qabs (b-z) ≥ b-a ∧
    (2*qabs (a-z) ≥ b-a ∨ 2*qabs (b-z) ≥ b-a) ∧
    2*qabs (a-m)=b-a ∧ 2*qabs (b-m)=b-a := by
  simpa only [source_abs] using LggrVII.observer_fiber_two_point_minimax a b z m hab hmid

theorem even_midpoint_attains (a b m : Int) (hab : a ≤ b) (hmid : a+b=2*m) :
    2*integerError a b m=b-a := by
  have h := source_two_point a b m m hab hmid
  unfold integerError
  omega

theorem source_max (a b : Int) : LggrVIII.maxInt a b = max a b := by
  unfold LggrVIII.maxInt
  split <;> omega

theorem source_min (a b : Int) : LggrVIII.minInt a b = min a b := by
  unfold LggrVIII.minInt
  split <;> omega

/-- Both conjuncts of the second source declaration, by the canonical online
spread theorem plus the source's ordered-endpoint hypothesis. -/
theorem source_streaming (a b t : Int) (hab : a ≤ b) :
    LggrVIII.maxInt b t-LggrVIII.minInt a t ≥ b-a ∧ b-a ≥ 0 := by
  rw [source_max,source_min]
  exact ⟨FiberMinimaxAcceptor.addObs_spread_mono (a,b) t,by omega⟩

#check source_two_point
#check even_midpoint_attains
#check source_streaming
#print axioms source_two_point
#print axioms even_midpoint_attains
#print axioms source_streaming
end LggrMinimaxRecovery
