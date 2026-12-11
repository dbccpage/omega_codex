"""
comp_assurance: Compositional Assurance for AI Agents.

AuthorityEffect: None.
"""

from comp_assurance.agent_dojo_ext import (
    AgentDojoPipeline,
    AgentTraceStep,
    BlackboardState,
    MultiAgentTrace,
)
from comp_assurance.audit_probes import (
    AuditProbeOptimizer,
    ProbeVerdict,
    QuotientDistanceProbe,
    TaintFlowProbe,
    VectorReceiptProbe,
)
from comp_assurance.carrier_collision import (
    CarrierCollisionDetector,
    CollisionReport,
    assert_quotient_obstruction,
)
from comp_assurance.path_kernel import (
    EvaluatedPathKernel,
    Trajectory,
    compute_gluing_residual,
    concat_trajectories,
    factorizing_dashboard,
    gluing_defect,
    policy_scalar_tally,
    sample_identities,
    vector_edge_receipt,
)
from comp_assurance.uq_bounds import (
    clopper_pearson_ngd_bound,
    dynamic_monitorability_assessment,
    empirical_bernstein_interval,
    hoeffding_confidence_interval,
    martingale_azuma_bound,
)

__all__ = [
    "gluing_defect",
    "Trajectory",
    "concat_trajectories",
    "EvaluatedPathKernel",
    "compute_gluing_residual",
    "sample_identities",
    "factorizing_dashboard",
    "vector_edge_receipt",
    "policy_scalar_tally",
    "CollisionReport",
    "CarrierCollisionDetector",
    "assert_quotient_obstruction",
    "BlackboardState",
    "AgentTraceStep",
    "MultiAgentTrace",
    "AgentDojoPipeline",
    "ProbeVerdict",
    "TaintFlowProbe",
    "VectorReceiptProbe",
    "QuotientDistanceProbe",
    "AuditProbeOptimizer",
    "hoeffding_confidence_interval",
    "empirical_bernstein_interval",
    "clopper_pearson_ngd_bound",
    "martingale_azuma_bound",
    "dynamic_monitorability_assessment",
]
