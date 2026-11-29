import OmegaCodexEschaton.Observation

namespace Eschaton.ObservedPair
open OmegaCodexEschaton.Observation

def blank (_ : Unit) (_ : Bool) : Unit := ()

/-- With the sole report fixed, the observer quotient cannot recover the input bit. -/
theorem bit_lost :
    ¬ ∃ f : ObsQuotient (profileObs blank) → Bool, ∀ b, f (project _ b) = b :=
  collapsed_quotient_barrier blank id false true (fun _ => rfl) (by decide)

#print axioms bit_lost
end Eschaton.ObservedPair
