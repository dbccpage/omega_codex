import AlphaEngine.Kernel

namespace AlphaEngine.Phases
open AlphaEngine.Kernel

structure Proposal where
  text : String

structure License where
  granted : Bool
  granter : String

/-- Identity on the regime. The proposal argument is unused; this is not a
proposal-log. -/
def recordProposal (r : Regime) (_p : Proposal) : Regime := r

theorem proposal_record_leaves_regime (r : Regime) (p : Proposal) :
    recordProposal r p = r := rfl

/-- `granted = false` yields none. `granted = true` applies the supplied
Event via `step?`. There is no uniqueness check; uniqueness is not a
license. One Event, not a Python delta. -/
def applyAuthorized (r : Regime) (e : Event) (lic : License) : Option Regime :=
  if lic.granted then step? r e else none

theorem unauthorized_apply_eq_none (r : Regime) (e : Event) (g : String) :
    applyAuthorized r e ⟨false, g⟩ = none := by
  simp [applyAuthorized]

theorem authorized_supply_still_noop (r : Regime) (t g : String) :
    applyAuthorized r (.supply t) ⟨true, g⟩ = some r := by
  simp [applyAuthorized, Kernel.step?]

/-- Granted `applyAuthorized` is `step?`. One Event, not a Python delta. -/
theorem granted_applyAuthorized_eq_step?
    (r : Regime) (e : Event) (g : String) :
    applyAuthorized r e ⟨true, g⟩ = step? r e := rfl

end AlphaEngine.Phases
