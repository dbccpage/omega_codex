import Aleph.«1.1.0.0.96.LggrICountGap»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/LggrILocalDashboard.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-! E3: exact published singleton witnesses and all five source conjuncts.
Retains the original source fixture/proof blocks, and separately identifies the
current Omega common-prefix witness. No empirical evaluator adequacy follows. -/
namespace WitnessedDifference.LggrILocalDashboard
open LggrIMetricDefinitions LggrIMetricDefinitions.Source LggrICountGap.Source

namespace Source
def singletonAllGreen : List EvalTriple :=
  [{ e1 := true, e2 := true, eg := true }]

def singletonLocalGreenGlobalRed : List EvalTriple :=
  [{ e1 := true, e2 := true, eg := false }]

theorem singleton_all_green_dashboard_counts :
    localPassCount singletonAllGreen = 1 ∧
      globalPassCount singletonAllGreen = 1 ∧
      classCount isNGDTriple singletonAllGreen = 0 ∧
      deltaSum singletonAllGreen = 0 := by
  decide

theorem singleton_lggr_dashboard_counts :
    localPassCount singletonLocalGreenGlobalRed = 1 ∧
      globalPassCount singletonLocalGreenGlobalRed = 0 ∧
      classCount isNGDTriple singletonLocalGreenGlobalRed = 1 ∧
      deltaSum singletonLocalGreenGlobalRed = -1 := by
  decide

theorem same_local_pass_count_different_global_ngd_and_delta :
    localPassCount singletonAllGreen =
        localPassCount singletonLocalGreenGlobalRed ∧
      singletonAllGreen.length = singletonLocalGreenGlobalRed.length ∧
      globalPassCount singletonAllGreen ≠
        globalPassCount singletonLocalGreenGlobalRed ∧
      classCount isNGDTriple singletonAllGreen ≠
        classCount isNGDTriple singletonLocalGreenGlobalRed ∧
      deltaSum singletonAllGreen ≠
        deltaSum singletonLocalGreenGlobalRed := by
  decide

end Source
open Source

theorem E3_local_pass_count_does_not_determine_global :
    localPassCount singletonAllGreen = localPassCount singletonLocalGreenGlobalRed ∧
    singletonAllGreen.length = singletonLocalGreenGlobalRed.length ∧
    globalPassCount singletonAllGreen ≠ globalPassCount singletonLocalGreenGlobalRed ∧
    classCount isNGDTriple singletonAllGreen ≠ classCount isNGDTriple singletonLocalGreenGlobalRed ∧
    deltaSum singletonAllGreen ≠ deltaSum singletonLocalGreenGlobalRed :=
  same_local_pass_count_different_global_ngd_and_delta

theorem source_ngd_count (samples : List EvalTriple) :
    classCount isNGDTriple samples =
      EvaluatorGluingDefect.cnt EvaluatorGluingDefect.ngd (samples.map toOmega) :=
  source_class_count samples _ _ source_ngd

theorem common_passing_prefix_correspondence :
    singletonAllGreen.map toOmega ++ singletonLocalGreenGlobalRed.map toOmega = EvaluatorGluingDefect.sampleA ∧
    singletonAllGreen.map toOmega ++ singletonAllGreen.map toOmega = EvaluatorGluingDefect.sampleB := ⟨rfl,rfl⟩

theorem global_count_separation_from_omega :
    globalPassCount singletonAllGreen ≠ globalPassCount singletonLocalGreenGlobalRed := by
  intro h
  apply EvaluatorGluingDefect.dashboard_local_count_countermodel.2.2
  change 1 + globalPassCount singletonLocalGreenGlobalRed = 1 + globalPassCount singletonAllGreen
  rw [h]

theorem omega_complete_source_fixture :
    EvaluatorGluingDefect.cnt EvaluatorGluingDefect.loc (singletonAllGreen.map toOmega) =
      EvaluatorGluingDefect.cnt EvaluatorGluingDefect.loc (singletonLocalGreenGlobalRed.map toOmega) ∧
    (singletonAllGreen.map toOmega).length = (singletonLocalGreenGlobalRed.map toOmega).length ∧
    EvaluatorGluingDefect.cnt EvaluatorGluingDefect.gpass (singletonAllGreen.map toOmega) ≠
      EvaluatorGluingDefect.cnt EvaluatorGluingDefect.gpass (singletonLocalGreenGlobalRed.map toOmega) ∧
    EvaluatorGluingDefect.cnt EvaluatorGluingDefect.ngd (singletonAllGreen.map toOmega) ≠
      EvaluatorGluingDefect.cnt EvaluatorGluingDefect.ngd (singletonLocalGreenGlobalRed.map toOmega) ∧
    EvaluatorGluingDefect.sumDelta (singletonAllGreen.map toOmega) ≠
      EvaluatorGluingDefect.sumDelta (singletonLocalGreenGlobalRed.map toOmega) := by
  have h := E3_local_pass_count_does_not_determine_global
  rw [LggrICountGap.source_local_count,LggrICountGap.source_local_count,
      LggrICountGap.source_global_count,LggrICountGap.source_global_count,
      source_ngd_count,source_ngd_count,LggrICountGap.source_delta_sum,LggrICountGap.source_delta_sum] at h
  simpa only [List.length_map] using h

theorem no_local_count_global_reader (f : Nat → Nat) :
    ¬ (∀ s : List EvalTriple, globalPassCount s = f (localPassCount s)) := by
  intro hf
  apply E3_local_pass_count_does_not_determine_global.2.2.1
  rw [hf _,hf _,E3_local_pass_count_does_not_determine_global.1]

theorem no_local_count_ngd_reader (f : Nat → Nat) :
    ¬ (∀ s : List EvalTriple, classCount isNGDTriple s = f (localPassCount s)) := by
  intro hf
  apply E3_local_pass_count_does_not_determine_global.2.2.2.1
  rw [hf _,hf _,E3_local_pass_count_does_not_determine_global.1]

theorem no_local_count_delta_reader (f : Nat → Int) :
    ¬ (∀ s : List EvalTriple, deltaSum s = f (localPassCount s)) := by
  intro hf
  apply E3_local_pass_count_does_not_determine_global.2.2.2.2
  rw [hf _,hf _,E3_local_pass_count_does_not_determine_global.1]

end WitnessedDifference.LggrILocalDashboard
