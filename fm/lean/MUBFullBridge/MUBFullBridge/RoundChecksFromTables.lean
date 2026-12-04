import MUBFullBridge.MeasurementRoundFromTable
import MUBFullBridge.SingleRoundQuadrics
import MUBFullBridge.MatrixEvidenceChecks

/-! All three physical coefficient error bounds follow from the signed table
checks of a cell. The dimension fields come from the same checked payload. -/
namespace MUBFullBridge.SingleRoundWitness
open MatrixEvidence CompactCover PhysicalCubicWitness

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private theorem quadNumerator_eq (v : Dense) (f : Quad8) (m : Mon2 12) :
    quadNumerator v f.val.1 f.val.2.1 f.val.2.2.1 f.val.2.2.2 m.val.1 m.val.2 = qRaw v f m := by
  obtain ⟨⟨a,b,c,d⟩,hab,hbc,hcd⟩ := f
  obtain ⟨⟨i,j⟩,hij⟩ := m
  by_cases h : i=j
  · subst j
    simp [qRaw,plRaw,quadNumerator,quadCoeff,pairSlots,gridV,pairIndex,Gauss.sub,Gauss.add]
    rfl
  · have hv : i.val ≠ j.val := fun he => h (Fin.ext he)
    apply Prod.ext <;>
      simp [qRaw,plRaw,quadNumerator,quadCoeff,pairSlots,gridV,pairIndex,h,hv,Ne.symm h,Gauss.times,
        Gauss.sub,Gauss.add] <;> ring

/-- The deposited quadratic table equality already supplies the analytic error
test for all 5460 complex coefficients by the exact nearest-grid error estimate. -/
theorem quadRoundCheck_of_table (p : Payload) (h : p.quadCheck = true)
    (nr : p.q.rows = 70) (nc : p.q.cols = 78) : quadRoundCheck p = true := by
  apply checked_of_rounded _ _ (by decide) (by decide +kernel) _ _
  intro f m
  have he := Payload.quad_entry h (quad_lookup f) (mon_lookup m)
    (by simpa only [nr] using quadIndex_lt f) (by simpa only [nc] using mon_index_lt m)
  exact he.trans (congrArg (fun z => Gauss.rounded z scale) (quadNumerator_eq p.v f m))

theorem roundChecks_of_tables {arc index : Nat} {p : Payload} {r : Row}
    (c : Checked arc index p r) :
    measurementRoundCheck p = true ∧ traceRoundCheck p = true ∧ quadRoundCheck p = true := by
  have hs := c.key
  simp only [Payload.boundTo, Bool.and_eq_true] at hs
  obtain ⟨hw,hh,ht,hq⟩ : p.w.shaped 12 8 = true ∧ p.h20.shaped 20 28 = true ∧
      p.t.shaped 1 12 = true ∧ p.q.shaped 70 78 = true := by tauto
  have dims {a : Dense} {m n : Nat} (h : a.shaped m n = true) : a.rows=m ∧ a.cols=n := by
    simp only [Dense.shaped,Bool.and_eq_true,beq_iff_eq] at h
    exact h.1
  exact ⟨measurementRoundCheck_of_table p c.measurements (dims hw).2 (dims hh).1 (dims hh).2,
    traceRoundCheck_of_table p c.trace (dims ht).1 (dims ht).2,
    quadRoundCheck_of_table p c.quadrics (dims hq).1 (dims hq).2⟩

#print axioms roundChecks_of_tables
end MUBFullBridge.SingleRoundWitness
