import Paper022.DiscoveryCertificatePacket
import Paper022.DomainTerminalizerPolicies

namespace Paper022.TerminalAuthorityFirewall

abbrev DiscoveryCertificatePacket :=
  DiscoveryCertificatePacket.DiscoveryCertificatePacket
abbrev TerminalStatus := TerminalizedPromotion.TerminalStatus
abbrev PromotionDecision := TerminalizedPromotion.PromotionDecision

-- A terminal status is authoritative only when it is replayed and known to be
-- the output of the declared domain terminalizer on declared evidence.
structure TerminalAuthorityCertificate where
  authority_hash : String
  domain : DomainTerminalizerPolicies.ArtifactDomain
  evidence : DomainTerminalizerPolicies.DomainEvidence
  status : TerminalStatus
  replay_checked : Bool
  authority_hash_present : Not (authority_hash = "")
  routed_status :
    DomainTerminalizerPolicies.terminalizeDomain domain evidence = status

def certificateStatus
    (cert : TerminalAuthorityCertificate) : Option TerminalStatus :=
  if cert.replay_checked then
    some cert.status
  else
    none

def authorityStatus
    (authority : Option TerminalAuthorityCertificate) :
    Option TerminalStatus :=
  match authority with
  | none => none
  | some cert => certificateStatus cert

def authorityBoundDecision
    (packet : DiscoveryCertificatePacket)
    (authority : Option TerminalAuthorityCertificate) :
    PromotionDecision :=
  if packet.terminal_status = authorityStatus authority then
    DiscoveryCertificatePacket.packetDecision packet
  else
    TerminalizedPromotion.PromotionDecision.Block

theorem certificate_has_authority_hash
    (cert : TerminalAuthorityCertificate) :
    Not (cert.authority_hash = "") :=
  cert.authority_hash_present

theorem certificate_status_requires_replay
    (cert : TerminalAuthorityCertificate)
    (status : TerminalStatus)
    (h : certificateStatus cert = some status) :
    And (cert.replay_checked = true) (cert.status = status) := by
  cases hReplay : cert.replay_checked
  case false =>
    simp [certificateStatus, hReplay] at h
  case true =>
    simp [certificateStatus, hReplay] at h
    exact And.intro rfl h

theorem missing_authority_blocks
    (packet : DiscoveryCertificatePacket) :
    authorityBoundDecision packet none =
      TerminalizedPromotion.PromotionDecision.Block := by
  cases packet with
  | mk gate residual realization terminal_status replay_checked =>
      cases terminal_status <;>
        simp [authorityBoundDecision, authorityStatus,
          DiscoveryCertificatePacket.packetDecision,
          TerminalizedPromotion.promote]

theorem unreplayed_authority_blocks
    (packet : DiscoveryCertificatePacket)
    (cert : TerminalAuthorityCertificate)
    (hReplay : cert.replay_checked = false) :
    authorityBoundDecision packet (some cert) =
      TerminalizedPromotion.PromotionDecision.Block := by
  cases packet with
  | mk gate residual realization terminal_status replay_checked =>
      cases terminal_status <;>
        simp [authorityBoundDecision, authorityStatus, certificateStatus,
          hReplay, DiscoveryCertificatePacket.packetDecision,
          TerminalizedPromotion.promote]

theorem authority_status_mismatch_blocks
    (packet : DiscoveryCertificatePacket)
    (authority : Option TerminalAuthorityCertificate)
    (h :
      Not (packet.terminal_status = authorityStatus authority)) :
    authorityBoundDecision packet authority =
      TerminalizedPromotion.PromotionDecision.Block := by
  simp [authorityBoundDecision, h]

theorem authority_bound_promote_requires_authorized_status
    (packet : DiscoveryCertificatePacket)
    (authority : Option TerminalAuthorityCertificate)
    (h :
      authorityBoundDecision packet authority =
        TerminalizedPromotion.PromotionDecision.Promote) :
    Exists fun cert =>
      And (authority = some cert)
      (And (cert.replay_checked = true)
      (And (packet.terminal_status = some cert.status)
      (And
        (DomainTerminalizerPolicies.terminalizeDomain
          cert.domain cert.evidence = cert.status)
        (TerminalizedPromotion.isCertifying cert.status = true)))) := by
  cases authority with
  | none =>
      by_cases hMatch : packet.terminal_status = authorityStatus none
      case neg =>
        simp [authorityBoundDecision, hMatch] at h
      case pos =>
        have hPacket :
            DiscoveryCertificatePacket.packetDecision packet =
              TerminalizedPromotion.PromotionDecision.Promote := by
          simpa [authorityBoundDecision, hMatch] using h
        have hTerminal :=
          DiscoveryCertificatePacket.packet_promotion_requires_terminal_status
            packet hPacket
        simp [authorityStatus] at hMatch
        cases hTerminal.right with
        | intro status hStatus =>
            simp [hMatch] at hStatus
  | some cert =>
      by_cases hMatch :
          packet.terminal_status = authorityStatus (some cert)
      case neg =>
        simp [authorityBoundDecision, hMatch] at h
      case pos =>
        cases hReplay : cert.replay_checked
        case false =>
          have hPacket :
              DiscoveryCertificatePacket.packetDecision packet =
                TerminalizedPromotion.PromotionDecision.Promote := by
            simpa [authorityBoundDecision, hMatch] using h
          have hTerminal :=
            DiscoveryCertificatePacket.packet_promotion_requires_terminal_status
              packet hPacket
          have hNone : packet.terminal_status = none := by
            simpa [authorityStatus, certificateStatus, hReplay] using hMatch
          cases hTerminal.right with
          | intro status hStatus =>
              simp [hNone] at hStatus
        case true =>
          have hStatusMatch :
              packet.terminal_status = some cert.status := by
            simpa [authorityStatus, certificateStatus, hReplay] using hMatch
          have hPacket :
              DiscoveryCertificatePacket.packetDecision packet =
                TerminalizedPromotion.PromotionDecision.Promote := by
            simpa [authorityBoundDecision, hMatch] using h
          have hTerminal :=
            DiscoveryCertificatePacket.packet_promotion_requires_terminal_status
              packet hPacket
          cases hTerminal.right with
          | intro status hStatus =>
              have hSome : some cert.status = some status := by
                rw [<- hStatusMatch]
                exact hStatus.left
              have hCertifying :
                  TerminalizedPromotion.isCertifying cert.status = true := by
                cases hSome
                exact hStatus.right
              exact Exists.intro cert
                (And.intro rfl
                (And.intro hReplay
                (And.intro hStatusMatch
                (And.intro cert.routed_status hCertifying))))

theorem authorized_packet_promotes
    (packet : DiscoveryCertificatePacket)
    (cert : TerminalAuthorityCertificate)
    (hReady :
      DiscoveryCertificatePacket.realizationReady packet.realization = true)
    (hPacketReplay : packet.replay_checked = true)
    (hStatus : packet.terminal_status = some cert.status)
    (hAuthorityReplay : cert.replay_checked = true)
    (hCertifying :
      TerminalizedPromotion.isCertifying cert.status = true)
    (hGate : packet.gate.accepted = true) :
    authorityBoundDecision packet (some cert) =
      TerminalizedPromotion.PromotionDecision.Promote := by
  have hPacketPromotes :
      DiscoveryCertificatePacket.packetDecision packet =
        TerminalizedPromotion.PromotionDecision.Promote := by
    exact DiscoveryCertificatePacket.ready_packet_promotes packet
      hReady hPacketReplay cert.status hStatus hCertifying hGate
  simp [authorityBoundDecision, authorityStatus, certificateStatus,
    hAuthorityReplay, hStatus, hPacketPromotes]

def demoAuthorityEvidence :
    DomainTerminalizerPolicies.DomainEvidence :=
  { rule_exists := true
    budget_exhausted := false
    policy_violation := false
    finite_certificate := true
    certificate_verified := true
    checker_declared := false
    checker_accepts := false
    replication_protocol := false
    replicated := false }

def demoNumericalAuthority :
    TerminalAuthorityCertificate :=
  { authority_hash := "authority:numerical-demo"
    domain := DomainTerminalizerPolicies.ArtifactDomain.Numerical
    evidence := demoAuthorityEvidence
    status := TerminalizedPromotion.TerminalStatus.ExactRepair
    replay_checked := true
    authority_hash_present := by decide
    routed_status := by
      exact DomainTerminalizerPolicies.numerical_verified_certificate_exact_repair
        demoAuthorityEvidence rfl rfl rfl rfl rfl }

def demoAuthorityPacket : DiscoveryCertificatePacket :=
  { gate := { accepted := true }
    residual := { has_residual := true }
    realization :=
      { exact_on_quotients := true
        image_matches := true
        replayable := true }
    terminal_status :=
      some TerminalizedPromotion.TerminalStatus.ExactRepair
    replay_checked := true }

theorem demo_authorized_packet_promotes :
    authorityBoundDecision
        demoAuthorityPacket
        (some demoNumericalAuthority) =
      TerminalizedPromotion.PromotionDecision.Promote := by
  exact authorized_packet_promotes
    demoAuthorityPacket
    demoNumericalAuthority
    rfl rfl rfl rfl rfl rfl

theorem demo_packet_without_authority_blocks :
    authorityBoundDecision demoAuthorityPacket none =
      TerminalizedPromotion.PromotionDecision.Block := by
  exact missing_authority_blocks demoAuthorityPacket

end Paper022.TerminalAuthorityFirewall
