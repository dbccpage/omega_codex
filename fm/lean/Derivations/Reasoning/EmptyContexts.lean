import Derivation.Basic
import Regulate

namespace Reasoning.AgentFour.EmptyContexts
open Derivation

-- OWE-6014
theorem deletion_passes (cap : Rat) (h : 0 < cap) :
    passesGuards 3 0 0 cap = true ∧ ratioAdmits 0 0 cap = true :=
  ⟨deletion_shaped_passes cap h, collapsed_pair_passes cap h⟩

-- OWE-6316
theorem root_collapse (d e : Nat) :
    (∀ c, ¬ wfCtx R2L c ∧ ¬ wfCtx R2F c) ∧ collapsed R2L d e ∧ collapsed R2F d e := by
  have left (c : Ctx) (h : wfCtx R2L c) : False := Nat.not_lt_zero _ h.1
  have right (c : Ctx) (h : wfCtx R2F c) : False := Nat.not_lt_zero _ h.1
  exact ⟨fun c => ⟨left c,right c⟩,fun c h => False.elim (left c h),
    fun c h => False.elim (right c h)⟩

end Reasoning.AgentFour.EmptyContexts
