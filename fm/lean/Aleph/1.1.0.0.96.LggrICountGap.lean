import Aleph.«1.1.0.0.106.LggrIMetricDefinitions»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/LggrICountGap.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-! E2: the complete source integer count identity, including empty samples.
The source counters are retained exactly and transported to Omega's existing proof.
No normalization, weighting or empirical evaluator inference is introduced. -/
namespace WitnessedDifference.LggrICountGap
open LggrIMetricDefinitions
open LggrIMetricDefinitions.Source

namespace Source
open PaperAE004 hiding EvalTriple isGlobalGreenTriple
def isLocalGreenTriple (t : EvalTriple) : Bool :=
  localProduct t.e1 t.e2 == 1

def isGlobalGreenTriple (t : EvalTriple) : Bool :=
  t.eg

def localPassCount (samples : List EvalTriple) : Nat :=
  classCount isLocalGreenTriple samples

def globalPassCount (samples : List EvalTriple) : Nat :=
  classCount isGlobalGreenTriple samples

def deltaSum (samples : List EvalTriple) : Int :=
  (samples.map fun t => deltaEval t.e1 t.e2 t.eg).sum

end Source
open Source

theorem source_local (t : EvalTriple) :
    isLocalGreenTriple t = EvaluatorGluingDefect.loc (toOmega t) := by
  rcases t with ⟨a,b,c⟩; cases a <;> cases b <;> cases c <;> rfl

theorem source_global (t : EvalTriple) :
    isGlobalGreenTriple t = EvaluatorGluingDefect.gpass (toOmega t) := rfl

theorem source_delta (t : EvalTriple) :
    PaperAE004.deltaEval t.e1 t.e2 t.eg = EvaluatorGluingDefect.delta (toOmega t) := by
  rcases t with ⟨a,b,c⟩; cases a <;> cases b <;> cases c <;> rfl

theorem source_local_count (samples : List EvalTriple) :
    localPassCount samples = EvaluatorGluingDefect.cnt EvaluatorGluingDefect.loc (samples.map toOmega) :=
  source_class_count samples _ _ source_local

theorem source_global_count (samples : List EvalTriple) :
    globalPassCount samples = EvaluatorGluingDefect.cnt EvaluatorGluingDefect.gpass (samples.map toOmega) :=
  source_class_count samples _ _ source_global

theorem source_delta_sum (samples : List EvalTriple) :
    deltaSum samples = EvaluatorGluingDefect.sumDelta (samples.map toOmega) := by
  induction samples with
  | nil => rfl
  | cons t ts ih =>
    change PaperAE004.deltaEval t.e1 t.e2 t.eg + deltaSum ts =
      EvaluatorGluingDefect.delta (toOmega t) + EvaluatorGluingDefect.sumDelta (ts.map toOmega)
    rw [source_delta,ih]

theorem E2_count_gap_eq_delta_sum (samples : List EvalTriple) :
    (globalPassCount samples : Int) - (localPassCount samples : Int) = deltaSum samples := by
  rw [source_global_count,source_local_count,source_delta_sum]
  exact EvaluatorGluingDefect.global_minus_local_eq_sumDelta (samples.map toOmega)

theorem empty_sample_counts :
    localPassCount [] = 0 ∧ globalPassCount [] = 0 ∧ deltaSum [] = 0 := ⟨rfl,rfl,rfl⟩

def twoLocalGreenGlobalRed : List EvalTriple :=
  [⟨true,true,false⟩,⟨true,true,false⟩]

theorem negative_count_gap_retained :
    localPassCount twoLocalGreenGlobalRed = 2 ∧
    globalPassCount twoLocalGreenGlobalRed = 0 ∧
    deltaSum twoLocalGreenGlobalRed = -2 := ⟨rfl,rfl,rfl⟩

end WitnessedDifference.LggrICountGap
