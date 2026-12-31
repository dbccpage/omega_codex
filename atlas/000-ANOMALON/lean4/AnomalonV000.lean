import Core
import Acquisition
import DirectedAdversarialRepair
import GenerativeAndConservative
import ContextualRewritingAndTapes
import CertifiedLearning
import OperadsAndAntibodies
import StructuralRecognition
import CompositionalGeneration
import TreewidthGluing
import SeparatorPruning
import InfiniteFixedPoints
import BeliefSynthesis
import SequentialTreg
import CorpusTailAndChannel
import SemiThueCM28
import GeneralRepairAndGames
import GeneralGlobalization
import ObstructionRealization
import CrossDerivationSynthesis
import AnomalonTransfer
import AnomalonHypothesis
import AnomalonTrees
import SeparatorBoundary
import ReusablePreconditions
import SettledDemands
import TerminationUnderRevision
import CircularContracts
import LearningLawsFromRefutations

/-!
# Anomalon v000: Hermetic Lean 4.35.0 Formalization (v0.2.0)

Zero Mathlib, zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.
Imports SettledDemands and the modules covering the audited and repaired `F305` acquisition core,
the twelve required extension topics, finite countermodels (`CM02`, `CM11`, `CM13`, `CM15`–`CM32`, `CM43`),
bounded treewidth-`k` gluing (`GAP-06`), infinite-carrier fixed points (`GAP-02`),
partial-observation belief-space synthesis (`GAP-03`), sequential Treg & Alpha-Wealth bounds (`GAP-04`),
corpus tail + parametric/stored-pilot channel thresholds (`GAP-07`, `GAP-08`),
and the Fugu `001`–`006` adversarial integration modules (`GeneralRepairAndGames`,
`GeneralGlobalization`, `ObstructionRealization`, `CrossDerivationSynthesis`).
-/

/-! ## ANM-126 and the finite learning bound of ANM-023 -/

namespace SettledDemands

open AnomalonV000.Core AnomalonV000.Core.BitSet AnomalonV000.CertifiedLearning
open Classical

/-- Positive means already redundant. Negative means still a representative
even at the upper endpoint. These flags count progress but cannot recover
the partition (the flags do not identify which earlier case was merged). -/
noncomputable def flags {n : Nat} (I : Interval (Pattern n)) : FinKnowledge n :=
  (fun i => decide (Redundant I.lo i), fun i => decide (¬ Redundant I.hi i))

private theorem redundant_mono {n : Nat} {S T : Pattern n} (h : patLe S T)
    {i : Fin n} : Redundant S i → Redundant T i :=
  fun ⟨j, lt, e⟩ => ⟨j, lt, h _ _ e⟩

theorem known_add_gap {n : Nat} (I : Interval (Pattern n)) (valid : patLe I.lo I.hi) :
    card (finKnown (flags I)) + gap (patterns n) I = n := by
  have count (xs : List (Fin n)) :
      listSum (fun i => if finKnown (flags I) i then 1 else 0) xs +
        xs.countP (fun i => decide (Redundant I.hi i)) =
      xs.length + xs.countP (fun i => decide (Redundant I.lo i)) := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [listSum, List.countP_cons, List.countP_cons, List.length_cons]
      by_cases l : Redundant I.lo i
      · simp [finKnown, flags, union, l, redundant_mono valid l] at *
        omega
      · by_cases h : Redundant I.hi i <;> simp [finKnown, flags, union, l, h] at * <;> omega
  have h : card (finKnown (flags I)) + patRk I.hi = n + patRk I.lo := by
    simpa [card, patRk] using count (List.finRange n)
  have mono : patRk I.lo ≤ patRk I.hi := (patterns n).rk_le valid patLe_antisymm
  change card _ + (patRk I.hi - patRk I.lo) = n
  omega

/-- Apply ANM-023 to a chain of valid nested intervals that strictly lose
gap at each step, for example the subsequence of paid steps of a fixed run. -/
theorem interval_learning_bound {n t : Nat} (c : Fin (t + 1) → Interval (Pattern n))
    (valid : ∀ i, patLe (c i).lo (c i).hi)
    (progress : ∀ i : Fin t, patLe (c i.castSucc).lo (c i.succ).lo ∧
      patLe (c i.succ).hi (c i.castSucc).hi ∧
      gap (patterns n) (c i.succ) < gap (patterns n) (c i.castSucc)) :
    t ≤ gap (patterns n) (c 0) := by
  have step : ∀ i : Fin t, finKLt (flags (c i.castSucc)) (flags (c i.succ)) := by
    intro i
    obtain ⟨lo, hi, lt⟩ := progress i
    refine ⟨⟨fun j h => decide_eq_true (redundant_mono lo (of_decide_eq_true h)),
      fun j h => decide_eq_true (fun e => of_decide_eq_true h (redundant_mono hi e))⟩, ?_⟩
    intro same
    have a := known_add_gap _ (valid i.castSucc)
    have b := known_add_gap _ (valid i.succ)
    rw [same] at a
    omega
  have le : card (finKnown (flags (c 0))) + t ≤ n :=
    finite_learning_bound t (fun i => flags (c i)) step
  have := known_add_gap _ (valid 0)
  omega

end SettledDemands
