import WitnessedDifference.CycleL1Minimum
import WitnessedDifference.PrefixEndpointAdmissibility
import LggrVII
import Aleph.«1.1.0.0.201.LggrVIII»

namespace LggrCochainRecovery
open WitnessedDifference Obstruction

def three (a b c : Int) : Nat → Int | 0 => a | 1 => b | _ => c

theorem abs7 (a : Int) : LggrVII.absInt a=qabs a := by
  unfold LggrVII.absInt qabs
  split <;> split <;> omega

theorem abs8 (a : Int) : LggrVIII.absInt a=qabs a := by
  unfold LggrVIII.absInt qabs
  split <;> split <;> omega

theorem recover_triangle_optimality :
    (∀ x0 x1 x2 : Int, 1*(x1-x0)+1*(x2-x1)+(-1)*(x2-x0)=0) ∧
    (∀ x0 x1 x2 : Int, LggrVII.triangleL1Residual 1 1 1 x0 x1 x2≥1) ∧
    LggrVII.triangleL1Residual 1 1 1 0 1 2=1 := by
  refine ⟨?_,?_,by decide⟩
  · intro x0 x1 x2
    simpa [triEdges,triDual,triD0,sumOver,Int.add_assoc] using tri_dual_annihilates (x0,x1,x2)
  · intro x0 x1 x2
    have cert := dual_certificate_lower_bound triEdges triDual triUnitWeight
      (fun _ => 1) triD0 tri_dual_annihilates tri_dual_bounded (x0,x1,x2)
    simpa [triEdges,triDual,triUnitWeight,triD0,sumOver,
      LggrVII.triangleL1Residual,abs7,Int.add_assoc] using cert

theorem recover_filled_triangle :
    (∀ x0 x1 x2 : Int, LggrVII.filledTriangleD1 (LggrVII.triangleD0 x0 x1 x2)=0) ∧
    LggrVII.filledTriangleD1 (1,1,1)=1 ∧
    LggrVII.triangleD0 0 1 2=(1,1,2) ∧
    LggrVII.triangleL1Residual 1 1 2 0 1 2=0 := by
  exact ⟨fun x0 x1 x2 => tri_d1_d0 x0 x1 x2,by decide,by decide,by decide⟩

theorem recover_cycle_obstruction (h1 h2 h3 : Int) (h : h1+h2+h3≠0) :
    LggrVIII.forwardCycleD1 h1 h2 h3≠0 ∧
    (∀ x0 x1 x2 : Int, (x1-x0)+(x2-x1)+(x0-x2)=0) ∧
    (∀ x0 x1 x2 : Int, LggrVIII.cycleL1Residual h1 h2 h3 x0 x1 x2≥1) := by
  refine ⟨h,?_,?_⟩
  · intro x0 x1 x2
    have hz := CycleL1Minimum.cobd_sum_zero 3 (three x0 x1 x2)
    simpa [CycleL1Minimum.cobd,three,List.range_succ,sumOver,Int.add_assoc] using hz
  · intro x0 x1 x2
    have lb := CycleL1Minimum.cycle_lower_bound 3 (fun _ => 1) (three h1 h2 h3) 1
      (by decide) (fun _ _ => by decide) (three x0 x1 x2)
    have positive : 1≤qabs (h1+(h2+h3)) := by unfold qabs; split <;> omega
    have lb' : qabs (h1+(h2+h3))≤LggrVIII.cycleL1Residual h1 h2 h3 x0 x1 x2 := by
      simpa [CycleL1Minimum.hol,CycleL1Minimum.cost,CycleL1Minimum.cobd,three,
        List.range_succ,sumOver,LggrVIII.cycleL1Residual,abs8,Int.add_assoc] using lb
    exact Int.le_trans positive lb'

theorem recover_closed_nonexact :
    (∀ x0 x1 x2 : Int, LggrVIII.cycleD1 (x1-x0) (x2-x1) (x2-x0)=0) ∧
    LggrVIII.cycleD1 0 0 0=0 ∧
    (¬∃ x0 x1 x2 x3 : Int,
      x1-x0=0 ∧ x2-x1=0 ∧ x2-x0=0 ∧ x3-x2=1 ∧ x3-x0=0) := by
  refine ⟨fun x0 x1 x2 => tri_d1_d0 x0 x1 x2,rfl,?_⟩
  rintro ⟨x0,x1,x2,x3,_h01,_h12,h02,h23,h03⟩
  have hole := tri_d1_d0 x0 x2 x3
  change (x2-x0)+(x3-x2)-(x3-x0)=0 at hole
  rw [h02,h23,h03] at hole
  contradiction

theorem recover_unfilled_triangle :
    ¬∃ x0 x1 x2 : Int, LggrVII.triangleD0 x0 x1 x2=(1,1,1) := by
  rintro ⟨x0,x1,x2,h⟩
  apply PrefixEndpointAdmissibility.chord_drop_masks.1
  exact ⟨x0,x1,x2,congrArg Prod.fst h,
    congrArg (fun a : Int × Int × Int => a.2.1) h,
    congrArg (fun a : Int × Int × Int => a.2.2) h⟩

/-- Reuse the existing source proof for its exact three conjuncts and chosen
potential. General rational leaf-peeling exactness is a separate DER-214 lift. -/
theorem recover_open_chain (h1 h2 : Int) :
    LggrVIII.openChainD1 (h1,h2)=0 ∧
    LggrVIII.openChainD0 0 h1 (h1+h2)=(h1,h2) ∧
    LggrVIII.openChainResidual h1 h2 0 h1 (h1+h2)=0 :=
  LggrVIII.open_chain_exactness h1 h2

end LggrCochainRecovery
#print axioms LggrCochainRecovery.recover_triangle_optimality
#print axioms LggrCochainRecovery.recover_filled_triangle
#print axioms LggrCochainRecovery.recover_cycle_obstruction
#print axioms LggrCochainRecovery.recover_closed_nonexact
#print axioms LggrCochainRecovery.recover_unfilled_triangle
#print axioms LggrCochainRecovery.recover_open_chain
