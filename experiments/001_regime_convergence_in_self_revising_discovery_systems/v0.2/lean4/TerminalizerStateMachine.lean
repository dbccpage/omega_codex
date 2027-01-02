import Paper022.TerminalizedPromotion

namespace Paper022.TerminalizerStateMachine

abbrev ResidualPacket := TerminalizedPromotion.ResidualPacket
abbrev TerminalStatus := TerminalizedPromotion.TerminalStatus
abbrev TotalTerminalizer := TerminalizedPromotion.TotalTerminalizer

inductive PacketState
| Pending
| Terminal (status : TerminalStatus)
deriving DecidableEq

def isTerminal : PacketState -> Bool
| PacketState.Pending => false
| PacketState.Terminal _ => true

def step
    (packet : ResidualPacket)
    (terminalizer : TotalTerminalizer) :
    PacketState -> PacketState
| PacketState.Pending => PacketState.Terminal (terminalizer packet)
| PacketState.Terminal status => PacketState.Terminal status

theorem pending_step_assigns_terminalizer_status
    (packet : ResidualPacket)
    (terminalizer : TotalTerminalizer) :
    step packet terminalizer PacketState.Pending =
      PacketState.Terminal (terminalizer packet) := by
  rfl

theorem pending_step_is_terminal
    (packet : ResidualPacket)
    (terminalizer : TotalTerminalizer) :
    isTerminal (step packet terminalizer PacketState.Pending) = true := by
  rfl

theorem terminal_step_absorbs
    (packet : ResidualPacket)
    (terminalizer : TotalTerminalizer)
    (status : TerminalStatus) :
    step packet terminalizer (PacketState.Terminal status) =
      PacketState.Terminal status := by
  rfl

theorem second_step_idempotent
    (packet : ResidualPacket)
    (terminalizer : TotalTerminalizer)
    (state : PacketState) :
    step packet terminalizer (step packet terminalizer state) =
      step packet terminalizer state := by
  cases state with
  | Pending =>
      rfl
  | Terminal status =>
      rfl

theorem terminalizer_state_machine_total
    (packet : ResidualPacket)
    (terminalizer : TotalTerminalizer)
    (state : PacketState) :
    Or (isTerminal (step packet terminalizer state) = true)
      (step packet terminalizer state = PacketState.Pending) := by
  cases state with
  | Pending =>
      left
      rfl
  | Terminal status =>
      left
      rfl

end Paper022.TerminalizerStateMachine
