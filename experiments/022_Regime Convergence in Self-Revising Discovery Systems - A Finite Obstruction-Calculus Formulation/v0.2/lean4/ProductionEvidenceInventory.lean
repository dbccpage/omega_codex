import Paper022.ProductionEvidenceSuite

namespace Paper022.ProductionEvidenceInventory

-- External inventory for a production evidence suite. The fields mirror the
-- real artifact handles named by the papers: run component hashes, numeric
-- provenance handles, proof/checker handles, replication handles, and lift
-- handles.
structure EvidenceInventory where
  run_id : String
  registry_hash : String
  category_law_hash : String
  cost_trace_hash : String
  numeric_gate_hash : String
  exact_realization_hash : String
  discovery_packet_hash : String
  replay_bundle_hash : String
  terminal_authority_hash : String
  authority_certificate_hash : String
  numeric_dataset_hash : String
  numeric_solver_hash : String
  numeric_replay_hash : String
  numeric_rational_bound_label : String
  numeric_score_before_label : String
  numeric_score_after_label : String
  proof_theorem_label : String
  proof_object_hash : String
  proof_checker_hash : String
  proof_replay_hash : String
  experiment_id : String
  experiment_protocol_hash : String
  experiment_dataset_hash : String
  experiment_replay_hash : String
  experiment_result_hash : String
  lift_source_residual_hash : String
  lift_target_carrier_hash : String
  lift_operator_hash : String
  lift_replay_hash : String
  lift_closure_check_hash : String
  run_id_present : Not (run_id = "")
  registry_hash_present : Not (registry_hash = "")
  category_law_hash_present : Not (category_law_hash = "")
  cost_trace_hash_present : Not (cost_trace_hash = "")
  numeric_gate_hash_present : Not (numeric_gate_hash = "")
  exact_realization_hash_present : Not (exact_realization_hash = "")
  discovery_packet_hash_present : Not (discovery_packet_hash = "")
  replay_bundle_hash_present : Not (replay_bundle_hash = "")
  terminal_authority_hash_present : Not (terminal_authority_hash = "")
  authority_certificate_hash_present : Not (authority_certificate_hash = "")
  numeric_dataset_hash_present : Not (numeric_dataset_hash = "")
  numeric_solver_hash_present : Not (numeric_solver_hash = "")
  numeric_replay_hash_present : Not (numeric_replay_hash = "")
  numeric_rational_bound_label_present :
    Not (numeric_rational_bound_label = "")
  numeric_score_before_label_present :
    Not (numeric_score_before_label = "")
  numeric_score_after_label_present :
    Not (numeric_score_after_label = "")
  proof_theorem_label_present : Not (proof_theorem_label = "")
  proof_object_hash_present : Not (proof_object_hash = "")
  proof_checker_hash_present : Not (proof_checker_hash = "")
  proof_replay_hash_present : Not (proof_replay_hash = "")
  experiment_id_present : Not (experiment_id = "")
  experiment_protocol_hash_present :
    Not (experiment_protocol_hash = "")
  experiment_dataset_hash_present :
    Not (experiment_dataset_hash = "")
  experiment_replay_hash_present : Not (experiment_replay_hash = "")
  experiment_result_hash_present : Not (experiment_result_hash = "")
  lift_source_residual_hash_present :
    Not (lift_source_residual_hash = "")
  lift_target_carrier_hash_present :
    Not (lift_target_carrier_hash = "")
  lift_operator_hash_present : Not (lift_operator_hash = "")
  lift_replay_hash_present : Not (lift_replay_hash = "")
  lift_closure_check_hash_present :
    Not (lift_closure_check_hash = "")

theorem inventory_has_run_id (inventory : EvidenceInventory) :
    Not (inventory.run_id = "") :=
  inventory.run_id_present

theorem inventory_has_terminal_authority_hash
    (inventory : EvidenceInventory) :
    Not (inventory.terminal_authority_hash = "") :=
  inventory.terminal_authority_hash_present

theorem inventory_has_authority_certificate_hash
    (inventory : EvidenceInventory) :
    Not (inventory.authority_certificate_hash = "") :=
  inventory.authority_certificate_hash_present

theorem inventory_has_numeric_rational_bound_label
    (inventory : EvidenceInventory) :
    Not (inventory.numeric_rational_bound_label = "") :=
  inventory.numeric_rational_bound_label_present

theorem inventory_has_numeric_score_before_label
    (inventory : EvidenceInventory) :
    Not (inventory.numeric_score_before_label = "") :=
  inventory.numeric_score_before_label_present

theorem inventory_has_numeric_score_after_label
    (inventory : EvidenceInventory) :
    Not (inventory.numeric_score_after_label = "") :=
  inventory.numeric_score_after_label_present

theorem inventory_has_proof_object_hash
    (inventory : EvidenceInventory) :
    Not (inventory.proof_object_hash = "") :=
  inventory.proof_object_hash_present

theorem inventory_has_experiment_result_hash
    (inventory : EvidenceInventory) :
    Not (inventory.experiment_result_hash = "") :=
  inventory.experiment_result_hash_present

theorem inventory_has_lift_closure_check_hash
    (inventory : EvidenceInventory) :
    Not (inventory.lift_closure_check_hash = "") :=
  inventory.lift_closure_check_hash_present

-- A bound suite proves that the external inventory is not merely present, but
-- names exactly the handles consumed by the suite's certificates.
structure InventoryBoundEvidenceSuite where
  suite : ProductionEvidenceSuite.EvidenceSuite
  inventory : EvidenceInventory
  run_id_matches :
    inventory.run_id =
      suite.run.production.manifest.run_id
  registry_hash_matches :
    inventory.registry_hash =
      suite.run.production.manifest.registry_hash
  category_law_hash_matches :
    inventory.category_law_hash =
      suite.run.production.manifest.category_law_hash
  cost_trace_hash_matches :
    inventory.cost_trace_hash =
      suite.run.production.manifest.cost_trace_hash
  numeric_gate_hash_matches :
    inventory.numeric_gate_hash =
      suite.run.production.manifest.numeric_gate_hash
  exact_realization_hash_matches :
    inventory.exact_realization_hash =
      suite.run.production.manifest.exact_realization_hash
  discovery_packet_hash_matches :
    inventory.discovery_packet_hash =
      suite.run.production.manifest.discovery_packet_hash
  replay_bundle_hash_matches :
    inventory.replay_bundle_hash =
      suite.run.production.manifest.replay_bundle_hash
  terminal_authority_hash_matches :
    inventory.terminal_authority_hash =
      suite.run.production.manifest.terminal_authority_hash
  authority_certificate_hash_matches :
    inventory.authority_certificate_hash =
      suite.run.authority_run.authority.authority_hash
  numeric_dataset_hash_matches :
    inventory.numeric_dataset_hash =
      suite.run.production.numeric_provenance.dataset_hash
  numeric_solver_hash_matches :
    inventory.numeric_solver_hash =
      suite.run.production.numeric_provenance.solver_hash
  numeric_replay_hash_matches :
    inventory.numeric_replay_hash =
      suite.run.production.numeric_provenance.replay_hash
  numeric_rational_bound_label_matches :
    inventory.numeric_rational_bound_label =
      suite.run.production.numeric_provenance.rational_bound_label
  numeric_score_before_label_matches :
    inventory.numeric_score_before_label =
      suite.run.production.numeric_provenance.score_before_label
  numeric_score_after_label_matches :
    inventory.numeric_score_after_label =
      suite.run.production.numeric_provenance.score_after_label
  proof_theorem_label_matches :
    inventory.proof_theorem_label =
      suite.proof.theorem_label
  proof_object_hash_matches :
    inventory.proof_object_hash =
      suite.proof.proof_object_hash
  proof_checker_hash_matches :
    inventory.proof_checker_hash =
      suite.proof.checker_hash
  proof_replay_hash_matches :
    inventory.proof_replay_hash =
      suite.proof.replay_hash
  experiment_id_matches :
    inventory.experiment_id =
      suite.experiment.experiment_id
  experiment_protocol_hash_matches :
    inventory.experiment_protocol_hash =
      suite.experiment.protocol_hash
  experiment_dataset_hash_matches :
    inventory.experiment_dataset_hash =
      suite.experiment.dataset_hash
  experiment_replay_hash_matches :
    inventory.experiment_replay_hash =
      suite.experiment.replay_hash
  experiment_result_hash_matches :
    inventory.experiment_result_hash =
      suite.experiment.result_hash
  lift_source_residual_hash_matches :
    inventory.lift_source_residual_hash =
      suite.lift.source_residual_hash
  lift_target_carrier_hash_matches :
    inventory.lift_target_carrier_hash =
      suite.lift.target_carrier_hash
  lift_operator_hash_matches :
    inventory.lift_operator_hash =
      suite.lift.operator_hash
  lift_replay_hash_matches :
    inventory.lift_replay_hash =
      suite.lift.replay_hash
  lift_closure_check_hash_matches :
    inventory.lift_closure_check_hash =
      suite.lift.closure_check_hash

theorem bound_inventory_suite_present
    (bound : InventoryBoundEvidenceSuite) :
    ProductionEvidenceSuite.suiteDecision
        (ProductionEvidenceSuite.checklistOfSuite bound.suite) =
      ProductionEvidenceSuite.SuiteDecision.Present := by
  exact ProductionEvidenceSuite.suite_checklist_present bound.suite

theorem bound_inventory_authority_promotes
    (bound : InventoryBoundEvidenceSuite) :
    TerminalAuthorityFirewall.authorityBoundDecision
        bound.suite.run.production.bundle.packet
        (some bound.suite.run.authority_run.authority) =
      TerminalizedPromotion.PromotionDecision.Promote := by
  exact ProductionEvidenceSuite.suite_run_authority_promotes bound.suite

theorem bound_inventory_numeric_promotes
    (bound : InventoryBoundEvidenceSuite) :
    TerminalizedPromotion.promote { accepted := true }
        (some
          (DomainTerminalizerPolicies.terminalizeDomain
            DomainTerminalizerPolicies.ArtifactDomain.Numerical
            (NumericGateCertificates.toDomainEvidence
              (NumericGateProvenanceCertificate.toNumericGateCertificate
                bound.suite.run.production.numeric_provenance)))) =
      TerminalizedPromotion.PromotionDecision.Promote := by
  exact ProductionEvidenceSuite.suite_numeric_promotes bound.suite

theorem bound_inventory_proof_promotes
    (bound : InventoryBoundEvidenceSuite) :
    TerminalizedPromotion.promote { accepted := true }
        (some
          (DomainTerminalizerPolicies.terminalizeDomain
            DomainTerminalizerPolicies.ArtifactDomain.ProofCarrying
            (ProofCarryingArtifactCertificate.toDomainEvidence
              bound.suite.proof))) =
      TerminalizedPromotion.PromotionDecision.Promote := by
  exact ProductionEvidenceSuite.suite_proof_promotes bound.suite

theorem bound_inventory_experiment_promotes
    (bound : InventoryBoundEvidenceSuite) :
    TerminalizedPromotion.promote { accepted := true }
        (some
          (DomainTerminalizerPolicies.terminalizeDomain
            DomainTerminalizerPolicies.ArtifactDomain.Experimental
            (ExperimentalReplicationCertificate.toDomainEvidence
              bound.suite.experiment))) =
      TerminalizedPromotion.PromotionDecision.Promote := by
  exact ProductionEvidenceSuite.suite_experiment_promotes bound.suite

theorem bound_inventory_lift_promotes
    (bound : InventoryBoundEvidenceSuite) :
    TerminalizedPromotion.promote { accepted := true }
        (some
          (DomainTerminalizerPolicies.terminalizeDomain
            DomainTerminalizerPolicies.ArtifactDomain.Generic
            (LicensedLiftCertificate.toDomainEvidence
              bound.suite.lift))) =
      TerminalizedPromotion.PromotionDecision.Promote := by
  exact ProductionEvidenceSuite.suite_lift_promotes bound.suite

theorem bound_inventory_authority_hash_matches
    (bound : InventoryBoundEvidenceSuite) :
    bound.inventory.terminal_authority_hash =
      bound.suite.run.authority_run.authority.authority_hash := by
  rw [bound.terminal_authority_hash_matches]
  exact
    ProductionEvidenceSuite.suite_run_authority_hash_matches
      bound.suite

theorem bound_inventory_numeric_bound_matches
    (bound : InventoryBoundEvidenceSuite) :
    bound.inventory.numeric_rational_bound_label =
      bound.suite.run.production.numeric_provenance.rational_bound_label :=
  bound.numeric_rational_bound_label_matches

theorem bound_inventory_proof_object_matches
    (bound : InventoryBoundEvidenceSuite) :
    bound.inventory.proof_object_hash =
      bound.suite.proof.proof_object_hash :=
  bound.proof_object_hash_matches

theorem bound_inventory_experiment_result_matches
    (bound : InventoryBoundEvidenceSuite) :
    bound.inventory.experiment_result_hash =
      bound.suite.experiment.result_hash :=
  bound.experiment_result_hash_matches

theorem bound_inventory_lift_closure_check_matches
    (bound : InventoryBoundEvidenceSuite) :
    bound.inventory.lift_closure_check_hash =
      bound.suite.lift.closure_check_hash :=
  bound.lift_closure_check_hash_matches

def demoEvidenceInventory : EvidenceInventory :=
  { run_id := "run:two-object-mdl-demo"
    registry_hash := "registry:two-object-demo"
    category_law_hash := "category-laws:two-object-demo"
    cost_trace_hash := "cost-trace:three-operation-demo"
    numeric_gate_hash := "numeric-gate:mdl-demo"
    exact_realization_hash := "exact-realization:two-coord-id"
    discovery_packet_hash := "packet:numeric-mdl-demo"
    replay_bundle_hash := "replay-bundle:two-object-mdl-demo"
    terminal_authority_hash := "authority:two-object-mdl-demo"
    authority_certificate_hash := "authority:two-object-mdl-demo"
    numeric_dataset_hash := "dataset:demo"
    numeric_solver_hash := "solver:exact-rational"
    numeric_replay_hash := "replay:demo"
    numeric_rational_bound_label := "bound:1/1000"
    numeric_score_before_label := "score-before:42"
    numeric_score_after_label := "score-after:21"
    proof_theorem_label := "theorem:demo"
    proof_object_hash := "proof-object:demo"
    proof_checker_hash := "checker:lean4-demo"
    proof_replay_hash := "replay:proof-demo"
    experiment_id := "experiment:demo"
    experiment_protocol_hash := "protocol:demo"
    experiment_dataset_hash := "dataset:experiment-demo"
    experiment_replay_hash := "replay:experiment-demo"
    experiment_result_hash := "result:experiment-demo"
    lift_source_residual_hash := "residual:demo"
    lift_target_carrier_hash := "carrier:demo"
    lift_operator_hash := "operator:demo"
    lift_replay_hash := "replay:lift-demo"
    lift_closure_check_hash := "closure:demo"
    run_id_present := by decide
    registry_hash_present := by decide
    category_law_hash_present := by decide
    cost_trace_hash_present := by decide
    numeric_gate_hash_present := by decide
    exact_realization_hash_present := by decide
    discovery_packet_hash_present := by decide
    replay_bundle_hash_present := by decide
    terminal_authority_hash_present := by decide
    authority_certificate_hash_present := by decide
    numeric_dataset_hash_present := by decide
    numeric_solver_hash_present := by decide
    numeric_replay_hash_present := by decide
    numeric_rational_bound_label_present := by decide
    numeric_score_before_label_present := by decide
    numeric_score_after_label_present := by decide
    proof_theorem_label_present := by decide
    proof_object_hash_present := by decide
    proof_checker_hash_present := by decide
    proof_replay_hash_present := by decide
    experiment_id_present := by decide
    experiment_protocol_hash_present := by decide
    experiment_dataset_hash_present := by decide
    experiment_replay_hash_present := by decide
    experiment_result_hash_present := by decide
    lift_source_residual_hash_present := by decide
    lift_target_carrier_hash_present := by decide
    lift_operator_hash_present := by decide
    lift_replay_hash_present := by decide
    lift_closure_check_hash_present := by decide }

def demoInventoryBoundEvidenceSuite :
    InventoryBoundEvidenceSuite :=
  { suite := ProductionEvidenceSuite.demoProductionEvidenceSuite
    inventory := demoEvidenceInventory
    run_id_matches := rfl
    registry_hash_matches := rfl
    category_law_hash_matches := rfl
    cost_trace_hash_matches := rfl
    numeric_gate_hash_matches := rfl
    exact_realization_hash_matches := rfl
    discovery_packet_hash_matches := rfl
    replay_bundle_hash_matches := rfl
    terminal_authority_hash_matches := rfl
    authority_certificate_hash_matches := rfl
    numeric_dataset_hash_matches := rfl
    numeric_solver_hash_matches := rfl
    numeric_replay_hash_matches := rfl
    numeric_rational_bound_label_matches := rfl
    numeric_score_before_label_matches := rfl
    numeric_score_after_label_matches := rfl
    proof_theorem_label_matches := rfl
    proof_object_hash_matches := rfl
    proof_checker_hash_matches := rfl
    proof_replay_hash_matches := rfl
    experiment_id_matches := rfl
    experiment_protocol_hash_matches := rfl
    experiment_dataset_hash_matches := rfl
    experiment_replay_hash_matches := rfl
    experiment_result_hash_matches := rfl
    lift_source_residual_hash_matches := rfl
    lift_target_carrier_hash_matches := rfl
    lift_operator_hash_matches := rfl
    lift_replay_hash_matches := rfl
    lift_closure_check_hash_matches := rfl }

theorem demo_bound_inventory_suite_present :
    ProductionEvidenceSuite.suiteDecision
        (ProductionEvidenceSuite.checklistOfSuite
          demoInventoryBoundEvidenceSuite.suite) =
      ProductionEvidenceSuite.SuiteDecision.Present := by
  exact bound_inventory_suite_present demoInventoryBoundEvidenceSuite

theorem demo_bound_inventory_numeric_promotes :
    TerminalizedPromotion.promote { accepted := true }
        (some
          (DomainTerminalizerPolicies.terminalizeDomain
            DomainTerminalizerPolicies.ArtifactDomain.Numerical
            (NumericGateCertificates.toDomainEvidence
              (NumericGateProvenanceCertificate.toNumericGateCertificate
                demoInventoryBoundEvidenceSuite.suite.run.production.numeric_provenance)))) =
      TerminalizedPromotion.PromotionDecision.Promote := by
  exact bound_inventory_numeric_promotes demoInventoryBoundEvidenceSuite

theorem demo_bound_inventory_authority_hash_matches :
    demoInventoryBoundEvidenceSuite.inventory.terminal_authority_hash =
      demoInventoryBoundEvidenceSuite.suite.run.authority_run.authority.authority_hash := by
  exact bound_inventory_authority_hash_matches
    demoInventoryBoundEvidenceSuite

theorem demo_bound_inventory_proof_object_matches :
    demoInventoryBoundEvidenceSuite.inventory.proof_object_hash =
      demoInventoryBoundEvidenceSuite.suite.proof.proof_object_hash := by
  exact bound_inventory_proof_object_matches
    demoInventoryBoundEvidenceSuite

theorem demo_bound_inventory_experiment_result_matches :
    demoInventoryBoundEvidenceSuite.inventory.experiment_result_hash =
      demoInventoryBoundEvidenceSuite.suite.experiment.result_hash := by
  exact bound_inventory_experiment_result_matches
    demoInventoryBoundEvidenceSuite

theorem demo_bound_inventory_lift_closure_check_matches :
    demoInventoryBoundEvidenceSuite.inventory.lift_closure_check_hash =
      demoInventoryBoundEvidenceSuite.suite.lift.closure_check_hash := by
  exact bound_inventory_lift_closure_check_matches
    demoInventoryBoundEvidenceSuite

end Paper022.ProductionEvidenceInventory
