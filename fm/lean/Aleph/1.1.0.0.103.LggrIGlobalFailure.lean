import Aleph.«1.1.0.0.96.LggrICountGap»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/LggrIGlobalFailure.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

namespace WitnessedDifference.LggrIGlobalFailure
open WitnessedDifference LggrIMetricDefinitions LggrIMetricDefinitions.Source LggrICountGap.Source PaperAE004
namespace Source
def isLRGRTriple (t : EvalTriple) : Bool :=
  (!isLocalGreenTriple t) && (!t.eg)

def isGlobalFailureTriple (t : EvalTriple) : Bool :=
  !t.eg

def globalFailureCount (samples : List EvalTriple) : Nat :=
  classCount isGlobalFailureTriple samples

def lrgrCount (samples : List EvalTriple) : Nat :=
  classCount isLRGRTriple samples

theorem sample_count_eq_global_pass_add_global_failure (samples : List EvalTriple) :
    samples.length = globalPassCount samples + globalFailureCount samples := by
  induction samples with
  | nil =>
      rfl
  | cons t ts ih =>
      cases t with
      | mk e1 e2 eg =>
          cases eg <;>
            simp [
              globalPassCount,
              globalFailureCount,
              classCount,
              isGlobalGreenTriple,
              isGlobalFailureTriple,
              ih
            ] <;> omega

theorem global_failure_indicator_eq_ngd_add_lrgr (t : EvalTriple) :
    (if isGlobalFailureTriple t then 1 else 0 : Nat) =
      (if isNGDTriple t then 1 else 0) +
      (if isLRGRTriple t then 1 else 0) := by
  cases t with
  | mk e1 e2 eg =>
      cases e1 <;> cases e2 <;> cases eg <;>
        decide

theorem global_failure_count_eq_ngd_add_lrgr (samples : List EvalTriple) :
    globalFailureCount samples =
      classCount isNGDTriple samples + lrgrCount samples := by
  induction samples with
  | nil =>
      rfl
  | cons t ts ih =>
      change
        (if isGlobalFailureTriple t then 1 else 0) + globalFailureCount ts =
          ((if isNGDTriple t then 1 else 0) + classCount isNGDTriple ts) +
          ((if isLRGRTriple t then 1 else 0) + lrgrCount ts)
      rw [global_failure_indicator_eq_ngd_add_lrgr, ih]
      omega
end Source
open Source

theorem E18_global_failure_decomposition (samples : List EvalTriple) :
    globalFailureCount samples =
      classCount isNGDTriple samples + lrgrCount samples :=
  global_failure_count_eq_ngd_add_lrgr samples

theorem source_lrgr (t : EvalTriple) :
    isLRGRTriple t = EvaluatorGluingDefect.lrgr (toOmega t) := by
  unfold isLRGRTriple EvaluatorGluingDefect.lrgr
  rw [LggrICountGap.source_local]
  rfl

theorem source_failure (t : EvalTriple) :
    isGlobalFailureTriple t = EvaluatorGluingDefect.gfail (toOmega t) := rfl

theorem source_lrgr_count (samples : List EvalTriple) :
    lrgrCount samples = EvaluatorGluingDefect.cnt EvaluatorGluingDefect.lrgr (samples.map toOmega) :=
  source_class_count samples _ _ source_lrgr

theorem source_failure_count (samples : List EvalTriple) :
    globalFailureCount samples = EvaluatorGluingDefect.cnt EvaluatorGluingDefect.gfail (samples.map toOmega) :=
  source_class_count samples _ _ source_failure

theorem source_partition_from_omega (samples : List EvalTriple) :
    globalFailureCount samples = classCount isNGDTriple samples + lrgrCount samples := by
  rw [source_failure_count,source_class_count _ _ _ source_ngd,source_lrgr_count]
  exact EvaluatorGluingDefect.failures_eq_ngd_add_lrgr (samples.map toOmega)

theorem failure_iff_ngd_or_lrgr (t : EvalTriple) :
    isGlobalFailureTriple t = true ↔ isNGDTriple t = true ∨ isLRGRTriple t = true := by
  rcases t with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem failure_classes_disjoint (t : EvalTriple) :
    ¬ (isNGDTriple t = true ∧ isLRGRTriple t = true) := by
  rcases t with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem source_strict_gap (samples : List EvalTriple) :
    classCount isNGDTriple samples < globalFailureCount samples ↔
      ∃ t, t ∈ samples ∧ isLRGRTriple t = true := by
  rw [source_class_count _ _ _ source_ngd,source_failure_count]
  rw [EvaluatorGluingDefect.ngd_lt_failures_iff_lrgr]
  constructor
  · rintro ⟨t,ht,h⟩
    obtain ⟨s,hs,eq⟩ := List.mem_map.mp ht
    subst t
    exact ⟨s,hs,(source_lrgr s).trans h⟩
  · rintro ⟨t,ht,h⟩
    exact ⟨toOmega t,List.mem_map.mpr ⟨t,ht,rfl⟩,(source_lrgr t).symm.trans h⟩

theorem source_guarded_strict_gap (samples : List EvalTriple)
    (hBoth : (∃ t, t ∈ samples ∧ isNGDTriple t = true) ∧
      (∃ t, t ∈ samples ∧ isLRGRTriple t = true)) :
    0 < classCount isNGDTriple samples ∧
      classCount isNGDTriple samples < globalFailureCount samples := by
  constructor
  · rw [source_class_count _ _ _ source_ngd,EvaluatorGluingDefect.cnt_pos_iff]
    obtain ⟨t,ht,h⟩ := hBoth.1
    exact ⟨toOmega t,List.mem_map.mpr ⟨t,ht,rfl⟩,(source_ngd t).symm.trans h⟩
  · exact (source_strict_gap samples).mpr hBoth.2

theorem empty_counts :
    globalFailureCount [] = 0 ∧ classCount isNGDTriple [] = 0 ∧ lrgrCount [] = 0 :=
  ⟨rfl,rfl,rfl⟩

end WitnessedDifference.LggrIGlobalFailure
