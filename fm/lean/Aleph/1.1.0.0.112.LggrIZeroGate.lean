import Aleph.«1.1.0.0.96.LggrICountGap»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/LggrIZeroGate.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-! E6: preserve the exact source statement and reuse the current Omega constructive list proof.
The archived source induction uses Classical.choice; its original bytes remain in source custody. -/
namespace WitnessedDifference.LggrIZeroGate
open LggrIMetricDefinitions LggrIMetricDefinitions.Source LggrICountGap.Source
open PaperAE004 hiding EvalTriple isGlobalGreenTriple

namespace Source
def isEGDTriple (t : EvalTriple) : Bool :=
  isNGDTriple t || isPGDTriple t

def egdCount (samples : List EvalTriple) : Nat :=
  classCount isEGDTriple samples

def allZDR (samples : List EvalTriple) : Prop :=
  ∀ t, t ∈ samples → isZDRTriple t = true

def cancellationSamples : List EvalTriple :=
  [{ e1 := true, e2 := true, eg := false },
    { e1 := false, e2 := false, eg := true }]

end Source
open Source

/-- Exact source OR-of-classes predicate agrees with Omega nonzero defect. -/
theorem source_nonzero (t : EvalTriple) :
    isEGDTriple t = EvaluatorGluingDefect.nz (toOmega t) := by
  rcases t with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> rfl

theorem source_egd_count (samples : List EvalTriple) :
    egdCount samples = EvaluatorGluingDefect.egd (samples.map toOmega) := by
  change classCount isEGDTriple samples = EvaluatorGluingDefect.cnt EvaluatorGluingDefect.nz (samples.map toOmega)
  exact source_class_count samples _ _ source_nonzero

/-- Membership is transported in both directions; empty lists are included. -/
theorem source_all_zdr (samples : List EvalTriple) :
    allZDR samples ↔ ∀ t, t ∈ samples.map toOmega → EvaluatorGluingDefect.zdr t = true := by
  constructor
  · intro h t ht
    rcases List.mem_map.mp ht with ⟨s,hs,rfl⟩
    rw [← source_zdr s]
    exact h s hs
  · intro h t ht
    rw [source_zdr t]
    exact h (toOmega t) (List.mem_map.mpr ⟨t,ht,rfl⟩)

/-- Reuse the current remote arbitrary-list zero gate without a length bound. -/
theorem source_zero_gate_from_omega (samples : List EvalTriple) :
    egdCount samples = 0 ↔ allZDR samples := by
  rw [source_egd_count,source_all_zdr]
  exact EvaluatorGluingDefect.egd_zero_iff_all_zdr (samples.map toOmega)


namespace Source
theorem egd_false_iff_zdr_true (t : EvalTriple) :
    isEGDTriple t = false ↔ isZDRTriple t = true := by
  rcases t with ⟨e1, e2, eg⟩
  cases e1 <;> cases e2 <;> cases eg <;> decide

theorem egd_true_iff_zdr_false (t : EvalTriple) :
    isEGDTriple t = true ↔ isZDRTriple t = false := by
  rcases t with ⟨e1, e2, eg⟩
  cases e1 <;> cases e2 <;> cases eg <;> decide

/-- Same source statement; replace its classical induction with current Omega proof reuse. -/
theorem egd_count_zero_iff_all_zdr (samples : List EvalTriple) :
    egdCount samples = 0 ↔ allZDR samples :=
  WitnessedDifference.LggrIZeroGate.source_zero_gate_from_omega samples

theorem cancellation_sample_zero_delta_but_positive_egd :
    deltaSum cancellationSamples = 0 ∧
      egdCount cancellationSamples = 2 ∧
      classCount isNGDTriple cancellationSamples = 1 ∧
      classCount isPGDTriple cancellationSamples = 1 ∧
      classCount isZDRTriple cancellationSamples = 0 := by
  decide

theorem zero_mean_delta_does_not_force_zero_egd :
    ∃ samples : List EvalTriple,
      deltaSum samples = 0 ∧ egdCount samples ≠ 0 := by
  exact ⟨cancellationSamples, by decide, by decide⟩

end Source

theorem E6_egd_zero_iff_all_zdr (samples : List EvalTriple) :
    egdCount samples = 0 ↔ allZDR samples :=
  egd_count_zero_iff_all_zdr samples

/-- Bind the executable universal check to the source quantified condition. -/
theorem all_zdr_bool_iff (samples : List EvalTriple) :
    samples.all isZDRTriple = true ↔ allZDR samples := by
  simp only [List.all_eq_true,allZDR]

theorem empty_list_gate :
    egdCount [] = 0 ∧ allZDR [] := by
  exact ⟨rfl,fun _ h => by cases h⟩

/-- The retained cancelling list fails the universal condition despite zero signed sum. -/
theorem cancellation_is_not_all_zdr : ¬ allZDR cancellationSamples := by
  intro h
  have hz := (source_zero_gate_from_omega cancellationSamples).2 h
  have hp := Source.cancellation_sample_zero_delta_but_positive_egd.2.1
  omega

end WitnessedDifference.LggrIZeroGate
