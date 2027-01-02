import Paper022.RealizationFunctorPayload
import Paper022.TerminalizedPromotion

namespace Paper022.DiscoveryCertificatePacket

abbrev RealizationPayload := RealizationFunctorPayload.RealizationPayload
abbrev realizationReady := RealizationFunctorPayload.ready
abbrev ResidualPacket := TerminalizedPromotion.ResidualPacket
abbrev GateAcceptance := TerminalizedPromotion.GateAcceptance
abbrev TerminalStatus := TerminalizedPromotion.TerminalStatus
abbrev PromotionDecision := TerminalizedPromotion.PromotionDecision

-- Finite certificate packet interface from Paper 022 section 10.7.
structure DiscoveryCertificatePacket where
  gate : GateAcceptance
  residual : ResidualPacket
  realization : RealizationPayload
  terminal_status : Option TerminalStatus
  replay_checked : Bool

def packetDecision (packet : DiscoveryCertificatePacket) : PromotionDecision :=
  if realizationReady packet.realization = true then
    if packet.replay_checked = true then
      TerminalizedPromotion.promote packet.gate packet.terminal_status
    else
      TerminalizedPromotion.PromotionDecision.Block
  else
    TerminalizedPromotion.PromotionDecision.Block

def packetReady (packet : DiscoveryCertificatePacket) : Bool :=
  match packet.terminal_status with
  | some status =>
      packet.gate.accepted &&
        realizationReady packet.realization &&
        packet.replay_checked &&
        TerminalizedPromotion.isCertifying status
  | none => false

theorem missing_realization_blocks_packet
    (packet : DiscoveryCertificatePacket)
    (h : realizationReady packet.realization = false) :
    packetDecision packet = TerminalizedPromotion.PromotionDecision.Block := by
  simp [packetDecision, h]

theorem missing_replay_blocks_packet
    (packet : DiscoveryCertificatePacket)
    (hReady : realizationReady packet.realization = true)
    (hReplay : packet.replay_checked = false) :
    packetDecision packet = TerminalizedPromotion.PromotionDecision.Block := by
  simp [packetDecision, hReady, hReplay]

theorem packet_promotion_requires_ready_realization
    (packet : DiscoveryCertificatePacket)
    (h : packetDecision packet = TerminalizedPromotion.PromotionDecision.Promote) :
    realizationReady packet.realization = true := by
  cases hReady : realizationReady packet.realization
  case false =>
    simp [packetDecision, hReady] at h
  case true =>
    rfl

theorem packet_promotion_requires_replay
    (packet : DiscoveryCertificatePacket)
    (h : packetDecision packet = TerminalizedPromotion.PromotionDecision.Promote) :
    packet.replay_checked = true := by
  cases hReady : realizationReady packet.realization
  case false =>
    simp [packetDecision, hReady] at h
  case true =>
    cases hReplay : packet.replay_checked
    case false =>
      simp [packetDecision, hReady, hReplay] at h
    case true =>
      rfl

theorem packet_promotion_requires_terminal_status
    (packet : DiscoveryCertificatePacket)
    (h : packetDecision packet = TerminalizedPromotion.PromotionDecision.Promote) :
    And (packet.gate.accepted = true)
      (Exists fun status =>
        And (packet.terminal_status = some status)
          (TerminalizedPromotion.isCertifying status = true)) := by
  cases hReady : realizationReady packet.realization
  case false =>
    simp [packetDecision, hReady] at h
  case true =>
    cases hReplay : packet.replay_checked
    case false =>
      simp [packetDecision, hReady, hReplay] at h
    case true =>
      have hPromote :
          TerminalizedPromotion.promote packet.gate packet.terminal_status =
            TerminalizedPromotion.PromotionDecision.Promote := by
        simpa [packetDecision, hReady, hReplay] using h
      exact TerminalizedPromotion.promotion_requires_terminal_status
        packet.gate packet.terminal_status hPromote

theorem ready_packet_promotes
    (packet : DiscoveryCertificatePacket)
    (hReady : realizationReady packet.realization = true)
    (hReplay : packet.replay_checked = true)
    (status : TerminalStatus)
    (hStatus : packet.terminal_status = some status)
    (hCert : TerminalizedPromotion.isCertifying status = true)
    (hGate : packet.gate.accepted = true) :
    packetDecision packet = TerminalizedPromotion.PromotionDecision.Promote := by
  cases packet with
  | mk gate residual realization terminal_status replay_checked =>
      cases gate with
      | mk accepted =>
          simp at hReady hReplay hStatus hGate
          simp [packetDecision, hReady, hReplay, hStatus, hCert, hGate,
            TerminalizedPromotion.promote]

theorem packet_ready_iff_decision_promotes
    (packet : DiscoveryCertificatePacket) :
    packetReady packet = true <->
      packetDecision packet = TerminalizedPromotion.PromotionDecision.Promote := by
  constructor
  case mp =>
    intro hReadyPacket
    cases packet with
    | mk gate residual realization terminal_status replay_checked =>
        cases gate with
        | mk accepted =>
            cases hRealization : realizationReady realization <;>
            cases hReplay : replay_checked <;>
            cases accepted <;>
            cases terminal_status with
            | none =>
                simp [packetReady] at hReadyPacket
            | some status =>
                cases hCert : TerminalizedPromotion.isCertifying status <;>
                  simp [packetReady, hRealization, hReplay, hCert] at hReadyPacket
                  <;> simp [packetDecision, hRealization, hCert,
                    TerminalizedPromotion.promote]
  case mpr =>
    intro hDecision
    cases packet with
    | mk gate residual realization terminal_status replay_checked =>
        cases gate with
        | mk accepted =>
            cases hRealization : realizationReady realization <;>
            cases hReplay : replay_checked <;>
            cases accepted <;>
            cases terminal_status with
            | none =>
                simp [packetDecision, hRealization, hReplay,
                  TerminalizedPromotion.promote] at hDecision
            | some status =>
                cases hCert : TerminalizedPromotion.isCertifying status <;>
                  simp [packetDecision, hRealization, hReplay, hCert,
                    TerminalizedPromotion.promote] at hDecision
                  <;> simp [packetReady, hRealization, hCert]

end Paper022.DiscoveryCertificatePacket
