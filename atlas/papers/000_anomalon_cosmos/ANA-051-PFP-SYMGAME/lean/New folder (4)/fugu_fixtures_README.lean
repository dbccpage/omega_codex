namespace PFPFixtures

inductive AuthorityEffect where
  | none
  | explicit
deriving DecidableEq, Repr

def noneAuthorityEffect : AuthorityEffect := AuthorityEffect.none

inductive EvidenceCeiling where
  | replayableLabEvidence
deriving DecidableEq, Repr

def replayableLabEvidenceCeiling : EvidenceCeiling :=
  EvidenceCeiling.replayableLabEvidence

structure OraclePolicy where
  independentGateReceipts : Bool
  externalPromotionRequired : Bool
deriving DecidableEq, Repr

def independentGateExternalPromotionPolicy : OraclePolicy :=
  { independentGateReceipts := true
    externalPromotionRequired := true }

inductive FixtureRole where
  | input
  | receipt
deriving DecidableEq, Repr

def fixturesRole : FixtureRole := FixtureRole.input

inductive FixtureKind where
  | taskPacket
  | negativeMutationFixtures
deriving DecidableEq, Repr

structure FixtureItem where
  filename : String
  kind : FixtureKind
  purpose : String
deriving Repr

def fixFableLongHorizonTaskPacket : FixtureItem :=
  { filename := "fix_fable_long_horizon_task_packet.yaml"
    kind := FixtureKind.taskPacket
    purpose :=
      "Unified bootstrap fixture with carrier omega-repository-pathset-v2, packet_family code_change_proposal.bootstrap.v2, step budget 64, payload a BOOTSTRAP_REFUSED task statement with blockers and milestone specifications, preserving v1 predecessor lineage." }

def fixNegativeMutationFixtures : FixtureItem :=
  { filename := "fix_negative_mutation_fixtures.yaml"
    kind := FixtureKind.negativeMutationFixtures
    purpose :=
      "Catalog of negative mutation and perturbation test cases for fail-closed verification." }

def directoryInventory : List FixtureItem :=
  [fixFableLongHorizonTaskPacket, fixNegativeMutationFixtures]

structure BootstrapPacketDetails where
  carrier : String
  packetFamily : String
  stepBudget : Nat
  payload : String
  predecessorLineage : String
deriving Repr

def bootstrapPacketDetails : BootstrapPacketDetails :=
  { carrier := "omega-repository-pathset-v2"
    packetFamily := "code_change_proposal.bootstrap.v2"
    stepBudget := 64
    payload := "BOOTSTRAP_REFUSED task statement with blockers and milestone specifications"
    predecessorLineage := "v1 predecessor lineage" }

structure PFPPacket where
  authority : AuthorityEffect
  evidence : EvidenceCeiling
  oracle : OraclePolicy
  role : FixtureRole
deriving Repr

def fixturePacket : PFPPacket :=
  { authority := noneAuthorityEffect
    evidence := replayableLabEvidenceCeiling
    oracle := independentGateExternalPromotionPolicy
    role := fixturesRole }

theorem packet_authority_is_none :
    fixturePacket.authority = AuthorityEffect.none := rfl

theorem packet_evidence_is_replayable_lab_evidence :
    fixturePacket.evidence = EvidenceCeiling.replayableLabEvidence := rfl

theorem packet_oracle_requires_independent_gate_receipts_and_external_promotion :
    fixturePacket.oracle.independentGateReceipts = true ∧
    fixturePacket.oracle.externalPromotionRequired = true := by
  constructor <;> rfl

theorem fixtures_are_inputs_not_receipts_and_carry_no_authority :
    fixturePacket.role = FixtureRole.input ∧
    fixturePacket.role ≠ FixtureRole.receipt ∧
    fixturePacket.authority = AuthorityEffect.none := by
  constructor
  · rfl
  · constructor
    · simp [fixturePacket, fixturesRole]
    · rfl

theorem fixtures_are_not_receipts :
    fixturePacket.role ≠ FixtureRole.receipt := by
  simp [fixturePacket, fixturesRole]

theorem inventory_contains_task_packet :
    fixFableLongHorizonTaskPacket ∈ directoryInventory := by
  simp [directoryInventory]

theorem inventory_contains_negative_mutation_fixtures :
    fixNegativeMutationFixtures ∈ directoryInventory := by
  simp [directoryInventory]

theorem bootstrap_step_budget_is_64 :
    bootstrapPacketDetails.stepBudget = 64 := rfl

theorem bootstrap_packet_is_v2_with_v1_predecessor_lineage :
    bootstrapPacketDetails.packetFamily = "code_change_proposal.bootstrap.v2" ∧
    bootstrapPacketDetails.predecessorLineage = "v1 predecessor lineage" := by
  constructor <;> rfl

end PFPFixtures
