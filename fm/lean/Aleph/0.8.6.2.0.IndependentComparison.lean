import Aleph.«0.0.0.0.4.FiberObstruction»
import Aleph.«0.1.5.0.0.ReportCapacity»
import Aleph.TwoShipMemory
import Aleph.IrLedgerCounterexamples

/-!
# Independent comparison in Aleph

AuthorityEffect: None.

ANA-666's contextual equivalence specializes to all joint comparison readouts
when controls are supplied as demand indices. The finite examples produce
native Aleph obstruction certificates.
(Relocated from `0.2.3.1.9.IndependentComparison` to eliminate cross-tree
dependency inside `0.2.3.1.*`; delegates pigeonhole to
`Aleph.ReportCapacity.fin_pigeonhole`.)
-/

set_option autoImplicit false

namespace Aleph.IndependentComparison

open Aleph.TwoShipMemory

/-- The continuation is supplied in the demand index. The unary action is identity. -/
def comparisonDemand {A B K O : Type} (compare : A → B → K → O) :
    One.IrLedger.IR.Demand (A × B) :=
  ⟨K, fun _ => O, fun k p => jointProfile compare p k⟩

private theorem identity_word {X : Type} (w : List Unit) (x : X) :
    One.IrLedger.IR.evalWord (fun (_ : Unit) (y : X) => y) w x = x := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem joint_kernel_eq_one_context {A B K O : Type} (compare : A → B → K → O)
    (p p' : A × B) :
    jointMessage compare p = jointMessage compare p' ↔
      One.IrLedger.IR.equivD (fun (_ : Unit) x => x) (comparisonDemand compare) p p' := by
  rw [joint_message_eq_iff]
  constructor
  · intro profile k w
    simpa only [identity_word, comparisonDemand] using profile k
  · intro context k
    exact context k []

/-- Aleph's realized-report descent applies without requiring an output for unused messages. -/
theorem joint_report_decodes_iff {A B K O R : Type} (compare : A → B → K → O) (q : A × B → R) :
    (∃ decode : Aleph.Obstruction.RealizedReportFiber q → (K → O),
      ∀ p, decode (Quotient.mk (Aleph.Obstruction.ReportKernel q) p) = jointProfile compare p) ↔
    ∀ p p', q p = q p' → jointMessage compare p = jointMessage compare p' := by
  rw [Aleph.Obstruction.realized_fiber_decode_iff]
  constructor
  · intro h p p' collision
    exact Subtype.ext (h p p' collision)
  · intro h p p' collision
    exact congrArg Subtype.val (h p p' collision)

/-- Under an identity continuation, each finite code alphabet must have at least eight
values. The identity encoders attain eight on both sides. -/
theorem q8_minimum_messages {K : Type} (controls : K → Q8.History) (k : K) (hk : controls k = 0)
    {m n : Nat} {qA : Q8.History → Fin m} {qB : Q8.History → Fin n}
    (h : Exact (fun a b c => Q8.contrast a b (controls c)) qA qB) :
    8 ≤ m ∧ 8 ≤ n := by
  have lower {size : Nat} {q : Q8.History → Fin size}
      (injective : ∀ ⦃a b⦄, q a = q b → a = b) : 8 ≤ size := by
    by_cases enough : 8 ≤ size
    · exact enough
    exfalso
    obtain ⟨i, j, different, collide⟩ :=
      Aleph.ReportCapacity.fin_pigeonhole (fun i : Fin (size + 1) => q (Fin.castLE (by omega) i))
    exact different (Fin.ext (congrArg (fun a : Q8.History => a.val) (injective collide)))
  obtain ⟨left, right⟩ := Q8.local_encoders_injective controls k hk h
  exact ⟨lower left, lower right⟩

open One.IrLedgerCounterexamples in
def clockToSpinCollision : Aleph.Obstruction.Cert Hist3 Nat Bool :=
  ⟨T_hist, Q_hist, .Gc, .Gs, rfl, by decide⟩

open One.IrLedgerCounterexamples in
def spinToClockCollision : Aleph.Obstruction.Cert Hist3 Bool Nat :=
  ⟨Q_hist, T_hist, .Gs, .Gr, rfl, by decide⟩

def rotationToContrastCollision : Aleph.Obstruction.Cert Q8.History (Fin 4) Int :=
  ⟨Q8.rotation, fun a => Q8.contrast a 0 0, 0, 4, Q8.sign_loss.1, by decide⟩

theorem rotation_report_cannot_decode :
    ¬ Aleph.Obstruction.Factors Q8.rotation (fun a => Q8.contrast a 0 0) :=
  Aleph.Obstruction.cert_blocks rotationToContrastCollision

end Aleph.IndependentComparison

/-! ## Public theorem axiom census -/

#print axioms Aleph.IndependentComparison.joint_kernel_eq_one_context
#print axioms Aleph.IndependentComparison.joint_report_decodes_iff
#print axioms Aleph.IndependentComparison.q8_minimum_messages
#print axioms Aleph.IndependentComparison.rotation_report_cannot_decode
