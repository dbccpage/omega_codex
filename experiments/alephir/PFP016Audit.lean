import Aleph.«0.2.4.0.20.ThreePointMapInvalidation»
import One.TOEV0
import One.Consolidation
import PFP016Replay
import GrammarRewriting
import normal_forms.AlephIR
import normal_forms.NormalForms
import Aleph.«0.8.1.0.3.LastLiteralReportLaws»
import Aleph.«1.1.0.0.205.GenerativeHistoryCompression»

namespace Replay
open Aleph.Discovery.Pfp OmegaEngine.HostReplay
open SymbolGame.Packets
set_option autoImplicit false

-- Distinct owners and definitions, definitionally identical judgements.
theorem kernel_agreement {X R Q : Type} (p : X → R) (q : X → Q) :
    (One.Kernel.Retains p q ↔ Refines p q) ∧
    (One.Kernel.Retains p q ↔ AlephIR.KernelRefines p q) ∧
    (One.Kernel.Retains p q ↔ SymbolGame.FiberConstant p q) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

theorem refusal_agreement {X A O : Type} (s : X → A → Option X) (q : X → O)
    (x y : Option X) :
    PFP.Rewriting.Future s q x y ↔ (AlephIR.SymbolGame.partialAutomaton s q).Equiv x y :=
  Iff.rfl

-- A fixed output table is stronger than a forbidden pair.
theorem no_largest (R : Fin 3 → Fin 3 → Prop) (tr : ∀ {i j k}, R i j → R j k → R i k)
    (left : ∀ i j, (i = 0 ↔ j = 0) → R i j)
    (right : ∀ i j, (i = 1 ↔ j = 1) → R i j) : R 0 1 :=
  tr (right 0 2 (by decide)) (left 2 1 (by decide))

theorem no_natural_representative (r : Bool → Bool)
    (same : ∀ a b, r a = r b) (symm : ∀ a, r (!a) = !(r a)) : False := by
  have e := (same false (!false)).trans (symm false)
  cases h : r false <;> simp [h] at e

-- Reuse the owner's three-point involution, with one enabled action.
open DiffInterface.ThreePoint in
theorem repair_breaks_step :
    let T : FutureTable (Fin 3) (Fin 1) Unit := ⟨fun _ => (), fun _ x => some (g x), fun _ _ => 1⟩
    Stable T oldView ∧ ¬ Stable T newView ∧ sameFuture T newView 0 1 = false := by
  intro T
  refine ⟨fun _ _ _ => ⟨rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩, ?_, by decide +revert⟩
  intro h
  exact g_zero_pres_counterexample.2.2.2.2
    (Option.some.inj (stable_successor T newView h (x := 0) (y := 1) rfl 0))

#print axioms repair_breaks_step
#print axioms DiffInterface.ThreePoint.no_active_after
#print axioms DiffInterface.ThreePoint.not_preservesMaps
#print axioms DiffInterface.ThreePoint.eq_of_preserves_g_and_separates

def down : FutureTable (Fin 3) Payload Unit :=
  ⟨fun _ => (), fun a i => if a = 0 then PFPReview.F016.countdown.step 0 i else none,
    fun _ _ => 1/3⟩

def replay (p : Fin 3 × Fin 3) (msg : Option String) : Option Bool :=
  let g := futureGate down down.label (fun _ _ h => h)
  (g.decode msg).map (g.check p)

#guard replay (1,2) none == some false
#guard replay (1,2) (some "<>") == some false
#guard replay (1,2) (some "<0>") == some false
#guard replay (1,2) (some "<00>") == some true
#guard replay (1,2) (some "<Z>") == some false
#guard replay (1,2) (some "<<>>") == none
#guard replay (1,1) none == some true

def inert : FutureTable (Fin 2) (Fin 1) Unit :=
  ⟨fun _ => (), fun _ _ => none, fun _ i => if i = 0 then 1/3 else 2/3⟩
#guard sameFuture inert inert.label 0 1
#guard !sameFuture {inert with step := fun _ x => some x} inert.label 0 1
#guard !sameFuture (FutureTable.mk id (fun (_ : Fin 0) (_ : Fin 2) => none)
  (fun _ _ => 0)) (fun _ => ()) 0 1

#print axioms kernel_agreement
#print axioms refusal_agreement
#print axioms no_largest
#print axioms no_natural_representative
#print axioms One.FiniteTests.Process.orderBound
#print axioms One.Kernel.realized_fiber_decode_iff
#print axioms One.Kernel.total_factorization
#print axioms Aleph.Discovery.ObservationalAdequacy.finite_stabilization_bound
#print axioms Aleph.FiniteReport.IR.accepted_unique
#print axioms WitnessedDifference.GenerativeHistoryCompression.greatest_question_preserving_congruence
#print axioms PFP.Rewriting.newman
#print axioms PFP.Rewriting.nonDescent_iff
#print axioms AlephIR.bqnf_update_preserves_quotient
#print axioms AlephIR.decodeFromFinite_correct
#print axioms NormalForms.dhnf_decomposition_unique
#print axioms NormalForms.gbqnf_exact_witness_repairs
end Replay
#print axioms PFPReview.F016.disabled_cost_does_not_refine
#print axioms PFPReview.F016.disabled_costs_can_differ
#print axioms PFPReview.F016.proper_split_ceiling
#print axioms Aleph.Discovery.Pfp.stabilized_refineReport_coarsest
#print axioms Aleph.Discovery.Pfp.stable_word
#print axioms Aleph.Discovery.Pfp.profile_stable
#print axioms Rat.add_left_cancel
#print axioms One.Kernel.joint_least
#print axioms Aleph.Erasure.complete
#print axioms Aleph.Erasure.trimSafe
#print axioms Aleph.Erasure.optimal
#print axioms Aleph.Algebra.finiteUse
#print axioms Aleph.Algebra.saturation
#print axioms One.Dual.Cycle.ir1_does_not_determine_ir2
#print axioms One.Dual.Words.allModels
#print axioms AlephIR.SymbolGame.refusal_blocks_merge
#print axioms Aleph.FiniteReport.canonicalLabels_eq_iff
#print axioms Aleph.FiniteReport.IR.llr_decode_rows
#print axioms OmegaEngine.TwoRules.build_step_exhausted
#print axioms OmegaEngine.HostReplay.no_false_acceptance
