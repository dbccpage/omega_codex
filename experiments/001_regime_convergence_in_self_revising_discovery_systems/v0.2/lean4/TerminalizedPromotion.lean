namespace Paper022.TerminalizedPromotion

-- A finite packet whose residual must be routed before promotion.
structure ResidualPacket where
  has_residual : Bool

-- The Paper 022 terminal statuses used by the promotion policy.
inductive TerminalStatus
| ExactRepair
| StabilizedSurvivor
| OpenObstruction
| LicensedLift
| BudgetUnknown
| NoRule
| Refused
deriving DecidableEq

-- Certifying statuses authorize promotion; all other terminal statuses block.
def isCertifying : TerminalStatus -> Bool
| TerminalStatus.ExactRepair => true
| TerminalStatus.StabilizedSurvivor => true
| TerminalStatus.LicensedLift => true
| TerminalStatus.OpenObstruction => false
| TerminalStatus.BudgetUnknown => false
| TerminalStatus.NoRule => false
| TerminalStatus.Refused => false

structure GateAcceptance where
  accepted : Bool

inductive PromotionDecision
| Promote
| Block
deriving DecidableEq

-- A gate can only be consumed by promotion after terminal status is supplied.
def promote (gate : GateAcceptance) (status : Option TerminalStatus) : PromotionDecision :=
  match gate.accepted, status with
  | true, some s => if isCertifying s then PromotionDecision.Promote else PromotionDecision.Block
  | _, _ => PromotionDecision.Block

-- The terminalizer supplies total residual routing.
def TotalTerminalizer := ResidualPacket -> TerminalStatus

def promoteResidual
    (gate : GateAcceptance)
    (packet : ResidualPacket)
    (terminalizer : TotalTerminalizer) : PromotionDecision :=
  promote gate (some (terminalizer packet))

-- Theorem D kernel: promotion entails both gate acceptance and a certifying
-- terminal status. Gate acceptance alone is insufficient.
theorem promotion_requires_terminal_status
    (gate : GateAcceptance)
    (status : Option TerminalStatus)
    (h : promote gate status = PromotionDecision.Promote) :
    And (gate.accepted = true)
      (Exists fun s => And (status = some s) (isCertifying s = true)) := by
  cases gate with
  | mk accepted =>
    cases accepted
    case false =>
      simp [promote] at h
    case true =>
      cases status with
      | none =>
          simp [promote] at h
      | some s =>
          cases hs : isCertifying s
          case false =>
            simp [promote, hs] at h
          case true =>
            exact And.intro rfl (Exists.intro s (And.intro rfl hs))

theorem gate_without_terminal_status_blocks (gate : GateAcceptance) :
    promote gate none = PromotionDecision.Block := by
  cases gate with
  | mk accepted =>
    cases accepted <;> simp [promote]

theorem certifying_status_promotes
    (s : TerminalStatus)
    (h : isCertifying s = true) :
    promote { accepted := true } (some s) = PromotionDecision.Promote := by
  simp [promote, h]

theorem noncertifying_status_blocks
    (s : TerminalStatus)
    (h : isCertifying s = false) :
    promote { accepted := true } (some s) = PromotionDecision.Block := by
  simp [promote, h]

theorem residual_promotion_requires_certifying_terminalizer
    (packet : ResidualPacket)
    (terminalizer : TotalTerminalizer)
    (h :
      promoteResidual { accepted := true } packet terminalizer =
        PromotionDecision.Promote) :
    isCertifying (terminalizer packet) = true := by
  cases hs : isCertifying (terminalizer packet)
  case false =>
    simp [promoteResidual, promote, hs] at h
  case true =>
    rfl

theorem terminalized_decision_is_total
    (gate : GateAcceptance)
    (packet : ResidualPacket)
    (terminalizer : TotalTerminalizer) :
    Or (promoteResidual gate packet terminalizer = PromotionDecision.Promote)
      (promoteResidual gate packet terminalizer = PromotionDecision.Block) := by
  cases gate with
  | mk accepted =>
    cases accepted
    case false =>
      right
      simp [promoteResidual, promote]
    case true =>
      cases hs : isCertifying (terminalizer packet)
      case false =>
        right
        simp [promoteResidual, promote, hs]
      case true =>
        left
        simp [promoteResidual, promote, hs]

end Paper022.TerminalizedPromotion
