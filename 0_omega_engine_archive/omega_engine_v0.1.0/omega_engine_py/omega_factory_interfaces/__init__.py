"""omega_factory_interfaces — dual-home factory interface PROTO (Python).

SCALE-004: pipeline/operator/evaluator (S1), terminalizer/replayer/proposal +
engine/runtime/narrative thin stubs (S3). Rust PROD twins in
`omega_engine/crates/omega_factory_interfaces` (S2/S3). Skeleton host path:
`omega_engine_pipeline` (S4).

AuthorityEffect: None. No auto-apply. No GlobalGreen. Types do not mint authority.
"""

from omega_factory_interfaces.engine import EngineSlot, StaticEngine
from omega_factory_interfaces.evaluator import (
    CallableEvaluator,
    EvaluatorReport,
    EvaluatorRequest,
    FactoryEvaluator,
    always_fail_judge,
    always_pass_judge,
)
from omega_factory_interfaces.narrative import NarrativeEmission, StaticNarrative
from omega_factory_interfaces.operator import (
    FactoryOperator,
    OperatorCommand,
    OperatorDecisionRecord,
    StaticOperator,
)
from omega_factory_interfaces.pipeline import (
    FactoryPipeline,
    PipelinePlan,
    PipelineStage,
    StaticPipeline,
    ordered_stages_from_dicts,
)
from omega_factory_interfaces.proposal import ProposalCarrier, StaticProposal
from omega_factory_interfaces.replayer import (
    ReplayRequest,
    ReplayResult,
    StaticReplayer,
)
from omega_factory_interfaces.runtime import RuntimeContext, StaticRuntime
from omega_factory_interfaces.terminalizer import StaticTerminalizer, TerminalReceipt
from omega_factory_interfaces.types import (
    AUTHORITY_EFFECT,
    PACKAGE_NAME,
    S1_RESIDUAL_OPEN_IDS,
    SCHEMA_VERSION,
    SPRINT,
    FactoryInterfaceError,
    InterfaceReceipt,
    assert_authority_none,
    merge_residual_ids,
)

__all__ = [
    "AUTHORITY_EFFECT",
    "PACKAGE_NAME",
    "S1_RESIDUAL_OPEN_IDS",
    "SCHEMA_VERSION",
    "SPRINT",
    "CallableEvaluator",
    "EngineSlot",
    "EvaluatorReport",
    "EvaluatorRequest",
    "FactoryEvaluator",
    "FactoryInterfaceError",
    "FactoryOperator",
    "FactoryPipeline",
    "InterfaceReceipt",
    "NarrativeEmission",
    "OperatorCommand",
    "OperatorDecisionRecord",
    "PipelinePlan",
    "PipelineStage",
    "ProposalCarrier",
    "ReplayRequest",
    "ReplayResult",
    "RuntimeContext",
    "StaticEngine",
    "StaticNarrative",
    "StaticOperator",
    "StaticPipeline",
    "StaticProposal",
    "StaticReplayer",
    "StaticRuntime",
    "StaticTerminalizer",
    "TerminalReceipt",
    "always_fail_judge",
    "always_pass_judge",
    "assert_authority_none",
    "merge_residual_ids",
    "ordered_stages_from_dicts",
]
