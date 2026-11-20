import VarietyGraph
open VarietyGraph
-- Mutant 7 (orchestrator): K_45 on gk2 claimed to be 1 (the check script has K_45 = 2). Must fail.
theorem m7 : KLeast gk2 4 5 1 := by
  refine ⟨not_indiff_of_B (by decide +kernel), fun m hm => ?_⟩
  match m, hm with
  | 0, _ => exact indiff_zero gk2 4 5
