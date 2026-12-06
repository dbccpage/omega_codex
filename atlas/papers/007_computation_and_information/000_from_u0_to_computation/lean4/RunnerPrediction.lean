import Computation.TuringRewriting

namespace ComputationReview.RunnerPrediction

open OmegaCodex.Computation.TuringRewriting

theorem same_observed_tape (n : Nat) : CfgEq (runnerCfg 0) (runnerCfg n) := by
  refine ⟨rfl, rfl, ?_, BlankEq.rfl_of _⟩
  have blank : (default : Bool) = false := rfl
  simpa only [runnerCfg, blank, List.replicate_zero, List.nil_append] using
    (blankEq_pad ([] : List Bool) n)

theorem identical_reports_different_lengths :
    CfgEq (runnerCfg 0) (runnerCfg 1) ∧
    (cfgWord (runnerCfg 0)).length ≠ (cfgWord (runnerCfg 1)).length := by
  exact ⟨same_observed_tape 1, by simp only [runnerWord_length]; decide⟩

theorem constant_report_unbounded_words (limit : Nat) :
    ∃ n, CfgEq (runnerCfg 0) (runnerCfg n) ∧
      OmegaCodex.Computation.Rewriting.Reach (Rules runner) (cfgWord (runnerCfg 0)) (cfgWord (runnerCfg n)) ∧
      limit < (cfgWord (runnerCfg n)).length :=
  ⟨limit, same_observed_tape limit, runner_reach limit, by rw [runnerWord_length]; omega⟩

end ComputationReview.RunnerPrediction
