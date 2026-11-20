import CognitiveWarfare.ObserverCompletion
import CognitiveWarfare.BenchmarkWarrant

/-! Historical experiment entry point and its finite benchmark and scoring fixtures. -/

set_option autoImplicit false

namespace Experiment.ObserverCompletionModel

export CognitiveWarfare.ObserverCompletion (
  transcript
  panelCovers
  listLookupDecoder
  panel_decodes_iff_covers_unresolved
  OptVal
  twoReport
  twoTarget
  probePartial
  two_case_strict_vs_signedOff
  threeTarget
  probeInd1
  probeInd2
  pair_covered_locally_yet_jointly_banned
  pair_covered_mutation_probe2_eq_target_solvable
  planUsesOnly
  adaptive_tree_factors_through_union_panel
  Q4
  W4
  obs4
  fourPlan
  four_world_tree_cost_two
  four_world_panel_requires_all_three
  allowedSet0
  allowedSet1
  non_cartesian_joint_disjoint_same_marginals
  pfReport
  pfTarget
  pfStrictProbe
  per_fiber_panel_strictly_beats_global
  usesProbe
  planUsesOnly_weaken
  planUsesOnly_usesProbe
  usesProbe_sound
  four_world_union_vs_path_billing
  non_cartesian_joint_disjoint_same_full_marginals
)

export CognitiveWarfare.BenchmarkWarrant (
  ScopedWarrant
  BenchmarkAdequateFor
  PairSubsumed
  benchmark_adequate_for_all_reports_iff
  AnchoredChainAdmissible
  RefinesOn
  rsi_anchored_chain_preserves_adequacy
  rsi_kernel_refining_step_preserves_adequacy
)

namespace Q4
export CognitiveWarfare.ObserverCompletion.Q4 (group low high)
end Q4

namespace OptVal
export CognitiveWarfare.ObserverCompletion.OptVal (v off)
end OptVal

theorem usesProbe_mono {Q V : Type} [DecidableEq Q] (q0 : Q)
    (p : AdaptiveQueries.Plan Q V) : usesProbe q0 p = true → usesProbe q0 p = true := id

def benchFull (_ : Fin 3) : Prop := True
def benchCherry (i : Fin 3) : Prop := i ≠ ⟨1, by decide⟩

def benchReport : Fin 3 → Bool
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => false
  | ⟨2, _⟩ => false

def benchTarget : Fin 3 → Bool
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => false
  | ⟨2, _⟩ => false

def extCapabilityTarget : Fin 3 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => true
  | ⟨2, _⟩ => false

/-- Precommitment blocks cherry-picking of a constant subset of states:
    the blind constant report is vacuously warranted on `{0, 2}` for `extCapabilityTarget`,
    yet splits `(0, 1)` under the precommitted full carrier `benchFull`. -/
theorem precommitment_blocks_cherry_picking :
    ScopedWarrant benchCherry (fun _ => false) extCapabilityTarget ∧
    ¬ ScopedWarrant benchFull (fun _ => false) extCapabilityTarget := by
  refine ⟨?_, ?_⟩
  · intro ⟨x, hxlt⟩ ⟨y, hylt⟩ hx hy _
    rcases x with _ | _ | _ | x <;> rcases y with _ | _ | _ | y <;>
      simp_all [benchCherry, extCapabilityTarget] <;> omega
  · intro hw
    have h01 := hw ⟨0, by decide⟩ ⟨1, by decide⟩ trivial trivial rfl
    cases h01

/-- Precommitted benchmark soundness does not establish external capability adequacy:
    `benchReport` achieves 100% fiber-constant warrant on `(benchFull, benchTarget)`,
    yet splits `{1, 2}` on `extCapabilityTarget`, refuting benchmark adequacy for all reports. -/
theorem precommitted_benchmark_inadequate_for_external_capability :
    ScopedWarrant benchFull benchReport benchTarget ∧
    ¬ ScopedWarrant benchFull benchReport extCapabilityTarget ∧
    ¬ BenchmarkAdequateFor (fun _ : Fin 3 → Bool => True)
        benchFull benchTarget benchFull extCapabilityTarget := by
  have hW : ScopedWarrant benchFull benchReport benchTarget := by
    intro ⟨x, hxlt⟩ ⟨y, hylt⟩ _ _ hxy
    rcases x with _ | _ | _ | x <;> rcases y with _ | _ | _ | y <;>
      simp_all [benchReport, benchTarget] <;> omega
  refine ⟨hW, ?_, ?_⟩
  · intro hw
    have h12 := hw ⟨1, by decide⟩ ⟨2, by decide⟩ trivial trivial rfl
    cases h12
  · intro hadq
    have hExt := hadq benchReport trivial hW
    have h12 := hExt ⟨1, by decide⟩ ⟨2, by decide⟩ trivial trivial rfl
    cases h12

def rsiRep0 : Fin 3 → Fin 3 := id
def rsiRep1 : Fin 3 → Bool := benchReport
def rsiRep2 : Fin 3 → Unit := fun _ => ()

def selfRubricScore : Fin 3 → Nat
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 3

def internalSelfConflict : Fin 3 → Nat
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0

def selfGeneratedPassTrace (r selfTarget : Fin 3 → Bool) : List Bool :=
  [ decide (r ⟨0, by decide⟩ = selfTarget ⟨0, by decide⟩),
    decide (r ⟨1, by decide⟩ = selfTarget ⟨1, by decide⟩),
    decide (r ⟨2, by decide⟩ = selfTarget ⟨2, by decide⟩) ]

/-- The assigned stage values coexist with recovery counts of two, one and zero. -/
theorem rsi_unanchored_self_score_improves_while_adequacy_degrades :
    (selfRubricScore ⟨0, by decide⟩ = 1 ∧
     selfRubricScore ⟨1, by decide⟩ = 2 ∧
     selfRubricScore ⟨2, by decide⟩ = 3) ∧
    (internalSelfConflict ⟨0, by decide⟩ = 1 ∧
     internalSelfConflict ⟨1, by decide⟩ = 0 ∧
     internalSelfConflict ⟨2, by decide⟩ = 0) ∧
    (ScopedWarrant benchFull rsiRep0 benchTarget ∧
     ScopedWarrant benchFull rsiRep0 extCapabilityTarget) ∧
    (ScopedWarrant benchFull rsiRep1 benchTarget ∧
     ¬ ScopedWarrant benchFull rsiRep1 extCapabilityTarget) ∧
    (¬ ScopedWarrant benchFull rsiRep2 benchTarget ∧
     ¬ ScopedWarrant benchFull rsiRep2 extCapabilityTarget) := by
  refine ⟨by decide, by decide, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro x y _ _ hxy; exact congrArg benchTarget hxy
  · intro x y _ _ hxy; exact congrArg extCapabilityTarget hxy
  · intro ⟨x, hxlt⟩ ⟨y, hylt⟩ _ _ hxy
    rcases x with _ | _ | _ | x <;> rcases y with _ | _ | _ | y <;>
      simp_all [rsiRep1, benchReport, benchTarget] <;> omega
  · intro hw
    have h12 := hw ⟨1, by decide⟩ ⟨2, by decide⟩ trivial trivial rfl
    cases h12
  · intro hw
    have h01 := hw ⟨0, by decide⟩ ⟨1, by decide⟩ trivial trivial rfl
    cases h01
  · intro hw
    have h01 := hw ⟨0, by decide⟩ ⟨1, by decide⟩ trivial trivial rfl
    cases h01

/-- Self-generated trace unidentifiability (`AST-05`):
    both an adequacy-preserving update (`extCapabilityTarget`) and a totally collapsed
    constant evaluator `(fun _ => false)` emit the identical self-generated pass trace
    `[true, true, true]` against their own self-chosen targets, whereas external warrant holds
    for the first and fails for the second. -/
theorem rsi_self_trace_indistinguishable_from_adequate_update :
    selfGeneratedPassTrace extCapabilityTarget extCapabilityTarget = [true, true, true] ∧
    selfGeneratedPassTrace (fun _ => false) (fun _ => false) = [true, true, true] ∧
    ScopedWarrant benchFull extCapabilityTarget extCapabilityTarget ∧
    ¬ ScopedWarrant benchFull (fun _ => false) extCapabilityTarget := by
  refine ⟨rfl, rfl, (fun _ _ _ _ hxy => hxy), ?_⟩
  intro hw
  have h01 := hw ⟨0, by decide⟩ ⟨1, by decide⟩ trivial trivial rfl
  cases h01

#print axioms panel_decodes_iff_covers_unresolved
#print axioms two_case_strict_vs_signedOff
#print axioms pair_covered_locally_yet_jointly_banned
#print axioms pair_covered_mutation_probe2_eq_target_solvable
#print axioms adaptive_tree_factors_through_union_panel
#print axioms four_world_tree_cost_two
#print axioms four_world_panel_requires_all_three
#print axioms non_cartesian_joint_disjoint_same_marginals
#print axioms per_fiber_panel_strictly_beats_global
#print axioms four_world_union_vs_path_billing
#print axioms usesProbe_mono
#print axioms precommitment_blocks_cherry_picking
#print axioms precommitted_benchmark_inadequate_for_external_capability
#print axioms rsi_unanchored_self_score_improves_while_adequacy_degrades
#print axioms rsi_self_trace_indistinguishable_from_adequate_update

end Experiment.ObserverCompletionModel
