namespace Paper022.GateNotCertificate

inductive TerminalStatus
| Certificate
| Open
| Refused
deriving DecidableEq

structure GateAcceptance where
  score_improved : Bool
  passes_threshold : Bool

def acceptedGate : GateAcceptance :=
  { score_improved := true, passes_threshold := true }

-- Certificate authority is extra structure layered on top of a gate result.
def GateAuthority := GateAcceptance → TerminalStatus

def evaluate_gate (g : GateAcceptance) (authority : GateAuthority) : TerminalStatus :=
  authority g

def certificateAuthority : GateAuthority :=
  fun _ => TerminalStatus.Certificate

def refusalAuthority : GateAuthority :=
  fun _ => TerminalStatus.Refused

-- Theorem C: gate acceptance alone does not determine terminal status.
-- The same accepted gate can be interpreted by different authorities.
theorem same_gate_different_authorities :
    evaluate_gate acceptedGate certificateAuthority ≠
      evaluate_gate acceptedGate refusalAuthority := by
  simp [evaluate_gate, certificateAuthority, refusalAuthority]

theorem accepted_gate_is_not_intrinsic_certificate :
    ∃ auth₁ auth₂ : GateAuthority,
      evaluate_gate acceptedGate auth₁ = TerminalStatus.Certificate ∧
      evaluate_gate acceptedGate auth₂ = TerminalStatus.Refused := by
  exact ⟨certificateAuthority, refusalAuthority, rfl, rfl⟩

end Paper022.GateNotCertificate
