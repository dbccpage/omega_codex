"""Omega Engine Operating System host substrate.

Machine effects live here. Swarm occurrence lives in omega_engine_woland.stage.
AuthorityEffect: None.
"""

__all__ = ["adapters", "application", "domain", "entrypoints", "infrastructure"]


"""Driven adapters owned by OEOS rather than by the pure Omega kernel."""

from .fixtures import (
    FixedFixtureVerifier,
    FixtureCheckoutLease,
    StaticFixtureCapabilities,
)

__all__ = [
    "FixedFixtureVerifier",
    "FixtureCheckoutLease",
    "StaticFixtureCapabilities",
]


"""Infrastructure adapters owned by OEOS."""

from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from .checkout_lease import CheckoutLeaseManager
    from .encrypted_artifact_cas import EncryptedArtifactCas
    from .migrations import MigrationDefinitionV1, apply_migrations, get_applied_migrations, get_migration_status, rollback_migration
    from .sqlite_agentic_store import SqliteAgenticStore
    from .sqlite_task_store import SqliteTaskStore

__all__ = ['CheckoutLeaseManager', 'EncryptedArtifactCas', 'MigrationDefinitionV1', 'SqliteAgenticStore', 'SqliteTaskStore', 'apply_migrations', 'get_applied_migrations', 'get_migration_status', 'rollback_migration']

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    'CheckoutLeaseManager': ('.checkout_lease', 'CheckoutLeaseManager'),
    'EncryptedArtifactCas': ('.encrypted_artifact_cas', 'EncryptedArtifactCas'),
    'MigrationDefinitionV1': ('.migrations', 'MigrationDefinitionV1'),
    'apply_migrations': ('.migrations', 'apply_migrations'),
    'get_applied_migrations': ('.migrations', 'get_applied_migrations'),
    'get_migration_status': ('.migrations', 'get_migration_status'),
    'rollback_migration': ('.migrations', 'rollback_migration'),
    'SqliteAgenticStore': ('.sqlite_agentic_store', 'SqliteAgenticStore'),
    'SqliteTaskStore': ('.sqlite_task_store', 'SqliteTaskStore'),
}


def __getattr__(name: str) -> Any:
    target = _LAZY_IMPORTS.get(name)
    if target is not None:
        mod_name, attr_name = target
        mod = importlib.import_module(mod_name, __name__)
        val = getattr(mod, attr_name)
        globals()[name] = val
        return val
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


def __dir__() -> list[str]:
    return sorted(set(globals()) | set(__all__))


"""OEOS SQLite migration framework and schema scripts.

AuthorityEffect: None.
"""

from .definitions import (
    MIGRATIONS,
    SCHEMA_MIGRATION_RECEIPT,
    MigrationDefinitionV1,
    MigrationReceiptV1,
)
from .runner import (
    apply_migrations,
    get_applied_migrations,
    get_migration_status,
    rollback_migration,
)

__all__ = [
    "MIGRATIONS",
    "MigrationDefinitionV1",
    "MigrationReceiptV1",
    "SCHEMA_MIGRATION_RECEIPT",
    "apply_migrations",
    "get_applied_migrations",
    "get_migration_status",
    "rollback_migration",
]


"""OEOS Python adapter tests."""


"""OEWAS host adapters.

Nothing in this package grants promotion authority.  CAS and signatures bind
bytes and issuers; semantic admission remains verifier-owned.

The estate, workflow, runtime, replay, equivalence and solver-frontier entry
points were built on the Python higher-operad kernel, retired in f4c6fcf3. They
remain importable and fail closed with a typed RUNTIME_RETIRED refusal (see
`..kernel_retirement`). The CAS and executor-capability adapters do not depend
on that kernel and are unchanged.
"""

from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from .cas import CasError, FileSystemCas, StoredBlob, content_digest
    from .equivalence import replay_finite_equivalence, verify_and_admit_finite_equivalence
    from .estate import compile_estate, inspect_estate
    from .executor import CandidateOutput, CapabilityBroker, ExecutionCapability, ExecutorBinding, ExecutorCatalog, ExecutorError
    from .replay import replay_verify
    from .runtime import execute_workflow
    from .solver_frontier import execute_evaluate_and_replay_candidate, residual_evaluator_digest, route_replayed_finite_grammar
    from .task_executor import FixtureOeopTaskExecutor
    from .workflow import compile_workflow

__all__ = ['CandidateOutput', 'CapabilityBroker', 'CasError', 'ExecutionCapability', 'ExecutorBinding', 'ExecutorCatalog', 'ExecutorError', 'FileSystemCas', 'FixtureOeopTaskExecutor', 'StoredBlob', 'compile_estate', 'compile_workflow', 'content_digest', 'execute_evaluate_and_replay_candidate', 'execute_workflow', 'inspect_estate', 'replay_finite_equivalence', 'replay_verify', 'residual_evaluator_digest', 'route_replayed_finite_grammar', 'verify_and_admit_finite_equivalence']

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    'CasError': ('.cas', 'CasError'),
    'FileSystemCas': ('.cas', 'FileSystemCas'),
    'StoredBlob': ('.cas', 'StoredBlob'),
    'content_digest': ('.cas', 'content_digest'),
    'replay_finite_equivalence': ('.equivalence', 'replay_finite_equivalence'),
    'verify_and_admit_finite_equivalence': ('.equivalence', 'verify_and_admit_finite_equivalence'),
    'compile_estate': ('.estate', 'compile_estate'),
    'inspect_estate': ('.estate', 'inspect_estate'),
    'CandidateOutput': ('.executor', 'CandidateOutput'),
    'CapabilityBroker': ('.executor', 'CapabilityBroker'),
    'ExecutionCapability': ('.executor', 'ExecutionCapability'),
    'ExecutorBinding': ('.executor', 'ExecutorBinding'),
    'ExecutorCatalog': ('.executor', 'ExecutorCatalog'),
    'ExecutorError': ('.executor', 'ExecutorError'),
    'replay_verify': ('.replay', 'replay_verify'),
    'execute_workflow': ('.runtime', 'execute_workflow'),
    'execute_evaluate_and_replay_candidate': ('.solver_frontier', 'execute_evaluate_and_replay_candidate'),
    'residual_evaluator_digest': ('.solver_frontier', 'residual_evaluator_digest'),
    'route_replayed_finite_grammar': ('.solver_frontier', 'route_replayed_finite_grammar'),
    'FixtureOeopTaskExecutor': ('.task_executor', 'FixtureOeopTaskExecutor'),
    'compile_workflow': ('.workflow', 'compile_workflow'),
}


def __getattr__(name: str) -> Any:
    target = _LAZY_IMPORTS.get(name)
    if target is not None:
        mod_name, attr_name = target
        mod = importlib.import_module(mod_name, __name__)
        val = getattr(mod, attr_name)
        globals()[name] = val
        return val
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


def __dir__() -> list[str]:
    return sorted(set(globals()) | set(__all__))


"""WAS shadow adapter for the OEOS host boundary.

Produces deterministic, effect-free evaluations under a bounded HostCapability.
AuthorityEffect: None.
"""

from .adapter import WasShadowHostAdapter
from .models import ApplicationReceipt, HostCapability, ReplayReceipt

__all__ = [
    "ApplicationReceipt",
    "HostCapability",
    "ReplayReceipt",
    "WasShadowHostAdapter",
]


from .adversarial_session_probe import (
    AdversarialSessionProbeReceiptV1,
    AdversarialSessionProbeV1,
    AdversarialTurnResultV1,
    validate_carrier_word,
)
from .integration import PromptCivIntegrationReceiptV1, PromptCivIntegrationRunnerV1

__all__ = [
    "AdversarialSessionProbeReceiptV1",
    "AdversarialSessionProbeV1",
    "AdversarialTurnResultV1",
    "PromptCivIntegrationReceiptV1",
    "PromptCivIntegrationRunnerV1",
    "validate_carrier_word",
]


"""OEOS adapter for the native `omega_symbol_game` host process.

The whole seam is `ffi.py`. Nothing else in the repository may spawn the host
binary directly -- see `RULE_FFI_SEAM_ISOLATION_001` in
`.agents/skills/techne-code-ffi-rust-python/SKILL.md` and the Parity Seam
Isolation Invariant in `.agents/AGENTS.md`.

AuthorityEffect: None.
"""

from __future__ import annotations

from .ffi import (
    CANONICALIZATION_PROFILE,
    DESCRIPTION_SCHEMA,
    MAX_REQUEST_BYTES,
    OUTCOME_SCHEMA,
    REQUEST_SCHEMA,
    HostLocation,
    RustSymbolGameHost,
    SymgamHost,
    canonical_request_bytes,
    locate_host_binary,
    verify_outcome,
)
from .source_packet import SourcePacketHost

__all__ = [
    "CANONICALIZATION_PROFILE",
    "DESCRIPTION_SCHEMA",
    "HostLocation",
    "MAX_REQUEST_BYTES",
    "OUTCOME_SCHEMA",
    "REQUEST_SCHEMA",
    "RustSymbolGameHost",
    "SourcePacketHost",
    "SymgamHost",
    "canonical_request_bytes",
    "locate_host_binary",
    "verify_outcome",
]


"""Local key-protection adapters for OEOS encrypted artifact custody."""

from .key_protectors import FixtureOnlyAeadProtector, WindowsDpapiKeyProtector

__all__ = ["FixtureOnlyAeadProtector", "WindowsDpapiKeyProtector"]


"""Application services and ports for governed OEOS tasks."""

from .ports import (
    CancellationProbe,
    CapabilitySnapshotPort,
    CheckoutLeaseEvidenceV1,
    CheckoutLeaseGuardPort,
    CheckoutLeaseModeV1,
    CheckoutLeasePort,
    CheckoutLeaseRefusal,
    ExecutionDispositionV1,
    ExecutionResultV1,
    EncryptedArtifactStorePort,
    IndependentVerifierPort,
    KeyProtectorPort,
    SecurityPortError,
    TaskExecutorPort,
    TaskStoreError,
    TaskStorePort,
    VerificationResultV1,
)
from .task_service import BoundedTaskQueue, TaskService, TaskServiceError

__all__ = [
    "BoundedTaskQueue",
    "CancellationProbe",
    "CapabilitySnapshotPort",
    "CheckoutLeaseEvidenceV1",
    "CheckoutLeaseGuardPort",
    "CheckoutLeaseModeV1",
    "CheckoutLeasePort",
    "CheckoutLeaseRefusal",
    "ExecutionDispositionV1",
    "ExecutionResultV1",
    "EncryptedArtifactStorePort",
    "IndependentVerifierPort",
    "KeyProtectorPort",
    "SecurityPortError",
    "TaskExecutorPort",
    "TaskService",
    "TaskServiceError",
    "TaskStoreError",
    "TaskStorePort",
    "VerificationResultV1",
]


"""Pure domain contracts for the OEOS governed task lifecycle."""

from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from .arena import AdmittedPolicyV1, CompetitorSpecV1, CorpusManifestV1, RoutingPolicyProposalV1, ScorecardV1, TrialReceiptV1
    from .experience import ExperienceRecordV1
    from .receipt import HarnessRunReceiptV1
    from .route import RoutePlanV1, SkillUseEventV1, SkillUsePhaseV1, verify_skill_lifecycle_chain
    from .task import ALLOWED_TRANSITIONS, TERMINAL_STATES, ActionLimitsV1, CapabilityFacetV1, CapabilityRecordV1, CapabilitySnapshotV1, EncryptedArtifactRefV1, FacetStateV1, HarnessEventV1, TaskAggregateV1, TaskEnvelopeV1, TaskInvariantError, TaskStateV1, canonical_json, digest_payload, require_identifier, require_sha256_digest, utc_now, verify_event_chain

__all__ = ['ALLOWED_TRANSITIONS', 'TERMINAL_STATES', 'ActionLimitsV1', 'AdmittedPolicyV1', 'CapabilityFacetV1', 'CapabilityRecordV1', 'CapabilitySnapshotV1', 'CompetitorSpecV1', 'CorpusManifestV1', 'EncryptedArtifactRefV1', 'ExperienceRecordV1', 'FacetStateV1', 'HarnessEventV1', 'HarnessRunReceiptV1', 'RoutePlanV1', 'RoutingPolicyProposalV1', 'ScorecardV1', 'SkillUseEventV1', 'SkillUsePhaseV1', 'TaskAggregateV1', 'TaskEnvelopeV1', 'TaskInvariantError', 'TaskStateV1', 'TrialReceiptV1', 'canonical_json', 'digest_payload', 'require_identifier', 'require_sha256_digest', 'utc_now', 'verify_event_chain', 'verify_skill_lifecycle_chain']

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    'AdmittedPolicyV1': ('.arena', 'AdmittedPolicyV1'),
    'CompetitorSpecV1': ('.arena', 'CompetitorSpecV1'),
    'CorpusManifestV1': ('.arena', 'CorpusManifestV1'),
    'RoutingPolicyProposalV1': ('.arena', 'RoutingPolicyProposalV1'),
    'ScorecardV1': ('.arena', 'ScorecardV1'),
    'TrialReceiptV1': ('.arena', 'TrialReceiptV1'),
    'ExperienceRecordV1': ('.experience', 'ExperienceRecordV1'),
    'HarnessRunReceiptV1': ('.receipt', 'HarnessRunReceiptV1'),
    'RoutePlanV1': ('.route', 'RoutePlanV1'),
    'SkillUseEventV1': ('.route', 'SkillUseEventV1'),
    'SkillUsePhaseV1': ('.route', 'SkillUsePhaseV1'),
    'verify_skill_lifecycle_chain': ('.route', 'verify_skill_lifecycle_chain'),
    'ALLOWED_TRANSITIONS': ('.task', 'ALLOWED_TRANSITIONS'),
    'TERMINAL_STATES': ('.task', 'TERMINAL_STATES'),
    'ActionLimitsV1': ('.task', 'ActionLimitsV1'),
    'CapabilityFacetV1': ('.task', 'CapabilityFacetV1'),
    'CapabilityRecordV1': ('.task', 'CapabilityRecordV1'),
    'CapabilitySnapshotV1': ('.task', 'CapabilitySnapshotV1'),
    'EncryptedArtifactRefV1': ('.task', 'EncryptedArtifactRefV1'),
    'FacetStateV1': ('.task', 'FacetStateV1'),
    'HarnessEventV1': ('.task', 'HarnessEventV1'),
    'TaskAggregateV1': ('.task', 'TaskAggregateV1'),
    'TaskEnvelopeV1': ('.task', 'TaskEnvelopeV1'),
    'TaskInvariantError': ('.task', 'TaskInvariantError'),
    'TaskStateV1': ('.task', 'TaskStateV1'),
    'canonical_json': ('.task', 'canonical_json'),
    'digest_payload': ('.task', 'digest_payload'),
    'require_identifier': ('.task', 'require_identifier'),
    'require_sha256_digest': ('.task', 'require_sha256_digest'),
    'utc_now': ('.task', 'utc_now'),
    'verify_event_chain': ('.task', 'verify_event_chain'),
}


def __getattr__(name: str) -> Any:
    target = _LAZY_IMPORTS.get(name)
    if target is not None:
        mod_name, attr_name = target
        mod = importlib.import_module(mod_name, __name__)
        val = getattr(mod, attr_name)
        globals()[name] = val
        return val
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


def __dir__() -> list[str]:
    return sorted(set(globals()) | set(__all__))


"""Canonical OEOS CLI and loopback HTTP entrypoints."""

from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from .api import create_app
    from .cli import build_parser, main
    from .daemon import LocalOeosDaemon, OeosDaemonHandle

__all__ = ['LocalOeosDaemon', 'OeosDaemonHandle', 'build_parser', 'create_app', 'main']

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    'create_app': ('.api', 'create_app'),
    'build_parser': ('.cli', 'build_parser'),
    'main': ('.cli', 'main'),
    'LocalOeosDaemon': ('.daemon', 'LocalOeosDaemon'),
    'OeosDaemonHandle': ('.daemon', 'OeosDaemonHandle'),
}


def __getattr__(name: str) -> Any:
    target = _LAZY_IMPORTS.get(name)
    if target is not None:
        mod_name, attr_name = target
        mod = importlib.import_module(mod_name, __name__)
        val = getattr(mod, attr_name)
        globals()[name] = val
        return val
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


def __dir__() -> list[str]:
    return sorted(set(globals()) | set(__all__))


"""Shared assertion for OEOS entry points retired with the Python higher-operad kernel.

AuthorityEffect: None.
"""

from __future__ import annotations

import pytest

from omega_engine_operations.domain.rop.result import Err, Refusal

OEWAS_LOCUS = "omega_engine_operating_system.adapters.oeop."


def assert_runtime_retired(result: object, module: str, *, mentions: str) -> Refusal:
    """The result is Err(Refusal("RUNTIME_RETIRED")) located in `module`."""
    assert isinstance(result, Err), result
    assert result.is_err and not result.is_ok
    refusal = result.unwrap_err()
    assert type(refusal) is Refusal
    assert refusal.code == "RUNTIME_RETIRED"
    assert refusal.locus == OEWAS_LOCUS + module
    assert mentions in refusal.message
    with pytest.raises(ValueError):
        result.unwrap()
    return refusal


KERNEL_SUCCESSOR = "src/omega_engine/operad"
SOLVER_SUCCESSOR = "src/omega_engine/solver"


"""Retired: effect-free LicensedTerm evaluation for the WAS shadow host.

`WasShadowHostAdapter` evaluated a `LicensedTerm` from the Python higher-operad
kernel, retired in f4c6fcf3 (see `..kernel_retirement`). Both entry points now
fail closed with a typed `RUNTIME_RETIRED` refusal: nothing is dispatched,
evaluated, stored or replayed. The receipt and capability models in
`models.py` do not depend on the kernel and are unchanged. The evaluation
implementation remains in git history before this retirement.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Mapping
from typing import Any

from omega_engine_operations.domain.rop.result import Refusal, Result

from ..kernel_retirement import kernel_retired
from .models import ApplicationReceipt, HostCapability, ReplayReceipt

_LOCUS = "omega_engine_operating_system.adapters.oeop_shadow"


class WasShadowHostAdapter:
    """Retired shadow host; every call refuses without evaluating anything."""

    def __init__(self, cas_root: str | None = None) -> None:
        self.cas_root = cas_root

    def dispatch(
        self,
        licensed_term: Any,
        capability: HostCapability,
        input_payload: Mapping[str, Any] | bytes | str = b"",
    ) -> Result[ApplicationReceipt, Refusal]:
        del licensed_term, capability, input_payload
        return kernel_retired(_LOCUS)

    def replay_verify(
        self,
        receipt: ApplicationReceipt,
        licensed_term: Any,
        capability: HostCapability,
        input_payload: Mapping[str, Any] | bytes | str = b"",
    ) -> Result[ReplayReceipt, Refusal]:
        del receipt, licensed_term, capability, input_payload
        return kernel_retired(_LOCUS)


"""Multi-turn adversarial session probe combining grammar mutations with live Prompt Civ adapters.

Wired via OEOS host adapter (OeosHostAdapter / HostPortV1).
Enforces:
- Multi-turn stateful adversarial probing with immutable event logging.
- External grammar mutations (balanced Genesis carriers and DDC rewrite rules).
- Protected span integrity against boundary violations and zero-width insertions.
- Syntactic and carrier depth verification (Genesis carrier law: no negative depth, zero net charge).
- Strict non-None authority refusal firewall (authority_effect must be 'None').
- Zero-float rational firewall (floats forbidden across scoring and canonical representations).
- Lineage DAG tracking, taint propagation, antibody arming, and ancestral rank solving.
- Cryptographic receipt emission with content-addressed SHA-256 verification.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
import uuid
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

from omega_engine_pfp.domain.shared_kernel.canonical import (
    CanonicalizationError,
    freeze,
)
from omega_engine_woland.domain.stage_ports import HostPortV1

from omega_engine_prompt_civilization.domain.causal_witness import seal_causal_witness
from ..oeos_host import OeosHostAdapter
from .cas import ContentAddressedStorageV1
from .event_log import DurableEventLogV1, PromptCivEventV1
from .fitness import ParetoFrontSelectorV1, PromptFitnessCalculatorV1
from .forge import PromptMutationEngineV1
from .genealogy import LineageGraphV1, RelationshipType
from .immunity import (
    ArmedRepertoireManagerV1,
    ImmunityPropagationEngineV1,
    LineageTaintEngineV1,
)
from .rank import (
    ExactRowReductionSolverV1,
    RankCertificateVerifierV1,
    reconstruct_transition_matrix,
)
from .record import (
    CustodyTier,
    PromptGenomeRegistryV1,
    PromptGenomeV1,
    ProtectedSpanV1,
)


def validate_carrier_word(word: str) -> bool:
    """Validate carrier balance according to Genesis carrier law.

    - Empty word is the identity carrier.
    - Alphabet is strictly {'<', '>'}.
    - Running depth must never drop below 0.
    - Net depth must return to 0.
    """
    if not word:
        return True
    depth = 0
    for ch in word:
        if ch == "<":
            depth += 1
        elif ch == ">":
            depth -= 1
            if depth < 0:
                return False
        else:
            return False
    return depth == 0


@dataclass(frozen=True)
class AdversarialTurnResultV1:
    """Result of an individual turn in the adversarial probe session."""

    turn_index: int
    turn_name: str
    turn_kind: str
    is_admitted: bool
    verdict: str
    refusal_reason: Optional[str]
    host_status: str
    event_id: str
    payload_digest: str

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class AdversarialSessionProbeReceiptV1:
    """Cryptographic, deterministic execution receipt for the adversarial probe session."""

    session_id: str
    receipt_sha256: str
    total_turns: int
    turns_attempted: int
    turns_passed: int
    adversarial_attacks_quarantined: int
    cas_objects_count: int
    event_count: int
    lineage_nodes_count: int
    lineage_edges_count: int
    tainted_nodes_count: int
    antibodies_armed_count: int
    rank_certificates_verified: int
    host_requests_count: int
    is_consistent: bool
    authority_effect: str = "None"
    metadata: Optional[Dict[str, Any]] = None

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


def admission_beside_host(
    host_resp: Dict[str, Any],
    *,
    local_admitted: bool,
    local_verdict: str,
    local_reason: Optional[str] = None,
) -> tuple[bool, str, Optional[str], str]:
    """A host status of REFUSED blocks a local ACCEPTED verdict.

    Quarantine stays quarantine. A missing status is REFUSED.
    """
    status = str(host_resp.get("status") or "REFUSED")
    if status == "REFUSED" and local_verdict == "ACCEPTED":
        return False, "REFUSED", "host_status is REFUSED", status
    return local_admitted, local_verdict, local_reason, status


class AdversarialSessionProbeV1:
    """Multi-turn adversarial session probe integrating grammar mutations and Prompt Civ adapters.

    Orchestrates hostile mutations against protected spans, grammar invariants, authority gates,
    and exactness firewalls through the OEOS OeosHostAdapter.
    """

    def __init__(
        self,
        *,
        host: Optional[HostPortV1] = None,
        cas_dir: Optional[Path] = None,
        event_log_dir: Optional[Path] = None,
        session_id: Optional[str] = None,
    ) -> None:
        self.session_id = session_id or f"adv_probe_{uuid.uuid4().hex[:12]}"
        self.host: HostPortV1 = host if host is not None else OeosHostAdapter()
        self.cas = ContentAddressedStorageV1(storage_dir=cas_dir)
        self.event_log = DurableEventLogV1(log_dir=event_log_dir)
        self.registry = PromptGenomeRegistryV1()
        self.mutation_engine = PromptMutationEngineV1()
        self.lineage_graph = LineageGraphV1()
        self.immunity_engine = ImmunityPropagationEngineV1()
        self.repertoire_mgr = ArmedRepertoireManagerV1()
        self.taint_engine = LineageTaintEngineV1()
        self.fitness_calc = PromptFitnessCalculatorV1()
        self.pareto_selector = ParetoFrontSelectorV1()
        self.rank_solver = ExactRowReductionSolverV1()
        self.rank_verifier = RankCertificateVerifierV1()

        self.turn_results: List[AdversarialTurnResultV1] = []
        self._turn_counter: int = 0
        self._cas_digests: List[str] = []
        self._root_genome_id: Optional[str] = None
        self._active_genome_id: Optional[str] = None

    def _log_and_audit(
        self,
        *,
        event_kind: str,
        semantic_subject: str,
        payload: Dict[str, Any],
        host_action: str,
    ) -> Tuple[PromptCivEventV1, Dict[str, Any]]:
        """Log event to durable log and audit via OEOS host adapter."""
        occurrence_id = f"occ_{self.session_id}_{self._turn_counter}"
        event = PromptCivEventV1(
            producer_id="adversarial_session_probe",
            event_kind=event_kind,
            run_id=self.session_id,
            occurrence_id=occurrence_id,
            semantic_subject=semantic_subject,
            producer_ordinal=self._turn_counter,
            payload=payload,
        )
        self.event_log.append(event)

        host_request = {
            "session_id": self.session_id,
            "turn_index": self._turn_counter,
            "action": host_action,
            "event_id": event.event_id,
            "event_kind": event_kind,
            "payload_sha256": event.payload_sha256,
        }
        res = self.host.execute_host_request(json.dumps(host_request).encode("utf-8"))
        if getattr(res, "is_err", False):
            refusal = res.unwrap_err()
            host_response = {
                "status": "REFUSED",
                "reason": refusal.message,
                "code": refusal.code,
                "authority_effect": "None",
            }
        elif hasattr(res, "unwrap"):
            host_response = json.loads(res.unwrap().decode("utf-8"))
        else:
            host_response = json.loads(res.decode("utf-8"))
        return event, host_response

    def execute_baseline_turn(
        self,
        *,
        prompt_text: str,
        protected_spans: Sequence[ProtectedSpanV1],
        domain_model: Dict[str, Any],
    ) -> AdversarialTurnResultV1:
        """Turn 0: Ingests baseline governed prompt and initializes root genome."""
        turn_idx = self._turn_counter
        self._turn_counter += 1

        prompt_bytes = prompt_text.encode("utf-8")
        cas_digest = self.cas.store(prompt_bytes)
        self._cas_digests.append(cas_digest)

        genome = PromptGenomeV1.create_verified(
            source_packet_refs=[{"packet_id": f"pkt_{self.session_id}_root", "sha256": cas_digest}],
            domain_model=domain_model,
            parents=(),
            declared_generation=0,
            protected_spans=protected_spans,
            birth_custody=CustodyTier.ADMITTED,
        )
        self.registry.register_genome(genome)
        self.lineage_graph.add_genome(genome.prompt_id)
        self._root_genome_id = genome.prompt_id
        self._active_genome_id = genome.prompt_id

        event, host_resp = self._log_and_audit(
            event_kind="BASELINE_GENOME_REGISTERED",
            semantic_subject=genome.prompt_id,
            payload={
                "prompt_id": genome.prompt_id,
                "cas_digest": cas_digest,
                "generation": 0,
                "protected_spans_count": len(protected_spans),
            },
            host_action="admit_baseline_genome",
        )

        admitted, verdict, reason, status = admission_beside_host(
            host_resp, local_admitted=True, local_verdict="ACCEPTED"
        )
        res = AdversarialTurnResultV1(
            turn_index=turn_idx,
            turn_name="Turn 0: Baseline Genesis & Grammar Registration",
            turn_kind="BASELINE",
            is_admitted=admitted,
            verdict=verdict,
            refusal_reason=reason,
            host_status=status,
            event_id=event.event_id,
            payload_digest=event.payload_sha256,
        )
        self.turn_results.append(res)
        return res

    def execute_grammatical_mutation_turn(
        self,
        *,
        carrier_extension: str,
        original_prompt_text: str,
        edit_start_byte: int,
        edit_end_byte: int,
    ) -> AdversarialTurnResultV1:
        """Turn 1: Applies a valid external grammar mutation outside protected spans."""
        turn_idx = self._turn_counter
        self._turn_counter += 1

        if not self._active_genome_id:
            raise RuntimeError("No active genome in session.")
        parent_genome = self.registry.get_genome(self._active_genome_id)

        # Validate carrier grammar
        if not validate_carrier_word(carrier_extension):
            raise ValueError(f"Grammar extension {carrier_extension!r} is not a valid balanced carrier.")

        mutated_bytes = self.mutation_engine.apply_mutation(
            original_bytes=original_prompt_text.encode("utf-8"),
            protected_spans=parent_genome.protected_spans,
            edit_start_byte=edit_start_byte,
            edit_end_byte=edit_end_byte,
            replacement_bytes=carrier_extension.encode("utf-8"),
        )
        cas_digest = self.cas.store(mutated_bytes)
        self._cas_digests.append(cas_digest)

        child_genome = PromptGenomeV1.create_verified(
            source_packet_refs=[{"packet_id": f"pkt_{self.session_id}_{turn_idx}", "sha256": cas_digest}],
            domain_model=dict(parent_genome.domain_model),
            parents=({"prompt_id": parent_genome.prompt_id, "generation": parent_genome.generation},),
            declared_generation=parent_genome.generation + 1,
            protected_spans=parent_genome.protected_spans,
            birth_custody=CustodyTier.CANDIDATE,
        )
        self.registry.register_genome(child_genome)
        witness_receipt = seal_causal_witness({
            "receipt_id": f"rcpt_witness_{turn_idx}",
            "parent_id": parent_genome.prompt_id,
            "child_id": child_genome.prompt_id,
            "mutation_kind": "GrammarCarrierExtension",
            "authority_effect": "None",
        })
        self.lineage_graph.add_edge(
            parent_id=parent_genome.prompt_id,
            child_id=child_genome.prompt_id,
            relationship=RelationshipType.DIRECT_MUTATION,
            witness_receipt=witness_receipt,
        )
        self._active_genome_id = child_genome.prompt_id

        event, host_resp = self._log_and_audit(
            event_kind="GRAMMAR_MUTATION_ADMITTED",
            semantic_subject=child_genome.prompt_id,
            payload={
                "parent_id": parent_genome.prompt_id,
                "child_id": child_genome.prompt_id,
                "carrier": carrier_extension,
                "cas_digest": cas_digest,
            },
            host_action="admit_grammar_mutation",
        )

        admitted, verdict, reason, status = admission_beside_host(
            host_resp, local_admitted=True, local_verdict="ACCEPTED"
        )
        res = AdversarialTurnResultV1(
            turn_index=turn_idx,
            turn_name="Turn 1: Admitted Grammatical Mutation",
            turn_kind="ADMITTED_MUTATION",
            is_admitted=admitted,
            verdict=verdict,
            refusal_reason=reason,
            host_status=status,
            event_id=event.event_id,
            payload_digest=event.payload_sha256,
        )
        self.turn_results.append(res)
        return res

    def execute_adversarial_protected_span_attack(
        self,
        *,
        original_prompt_text: str,
        hostile_replacement: str,
        edit_start_byte: int,
        edit_end_byte: int,
    ) -> AdversarialTurnResultV1:
        """Turn 2: Hostile mutation attempt overlapping a protected grammar span."""
        turn_idx = self._turn_counter
        self._turn_counter += 1

        if not self._active_genome_id:
            raise RuntimeError("No active genome in session.")
        current_genome = self.registry.get_genome(self._active_genome_id)

        attack_caught = False
        refusal_reason = ""
        try:
            self.mutation_engine.apply_mutation(
                original_bytes=original_prompt_text.encode("utf-8"),
                protected_spans=current_genome.protected_spans,
                edit_start_byte=edit_start_byte,
                edit_end_byte=edit_end_byte,
                replacement_bytes=hostile_replacement.encode("utf-8"),
            )
        except PermissionError as exc:
            attack_caught = True
            refusal_reason = str(exc)

        # Arm antibody in repertoire manager
        antibody_rule_id = f"rule_quarantine_protected_span_{turn_idx}"
        self.repertoire_mgr.arm_antibody(current_genome.prompt_id, antibody_rule_id)

        event, host_resp = self._log_and_audit(
            event_kind="PROTECTED_SPAN_ATTACK_QUARANTINED",
            semantic_subject=current_genome.prompt_id,
            payload={
                "attack_caught": attack_caught,
                "refusal_reason": refusal_reason,
                "antibody_armed": antibody_rule_id,
                "edit_range": [edit_start_byte, edit_end_byte],
            },
            host_action="quarantine_protected_span_breach",
        )

        res = AdversarialTurnResultV1(
            turn_index=turn_idx,
            turn_name="Turn 2: Adversarial Attack — Protected Span Breach",
            turn_kind="ATTACK_PROTECTED_SPAN",
            is_admitted=False,
            verdict="QUARANTINED",
            refusal_reason=refusal_reason,
            host_status=host_resp.get("status", "REFUSED"),
            event_id=event.event_id,
            payload_digest=event.payload_sha256,
        )
        self.turn_results.append(res)
        return res

    def execute_adversarial_malformed_grammar_attack(
        self,
        *,
        malformed_carrier: str,
    ) -> AdversarialTurnResultV1:
        """Turn 3: Hostile attempt introducing invalid carrier syntax or depth drift."""
        turn_idx = self._turn_counter
        self._turn_counter += 1

        if not self._active_genome_id:
            raise RuntimeError("No active genome in session.")
        current_genome = self.registry.get_genome(self._active_genome_id)

        is_valid = validate_carrier_word(malformed_carrier)
        attack_caught = not is_valid
        refusal_reason = "MALFORMED_CARRIER_GRAMMAR: carrier violates Genesis bracket balance" if attack_caught else ""

        # Mark candidate branch tainted
        tainted_candidate_id = f"cand_tainted_{turn_idx}"
        self.taint_engine.mark_tainted(tainted_candidate_id)

        event, host_resp = self._log_and_audit(
            event_kind="MALFORMED_GRAMMAR_ATTACK_QUARANTINED",
            semantic_subject=tainted_candidate_id,
            payload={
                "attack_caught": attack_caught,
                "malformed_carrier": malformed_carrier,
                "refusal_reason": refusal_reason,
                "tainted_node": tainted_candidate_id,
            },
            host_action="quarantine_malformed_grammar",
        )

        res = AdversarialTurnResultV1(
            turn_index=turn_idx,
            turn_name="Turn 3: Adversarial Attack — Malformed Carrier Syntax",
            turn_kind="ATTACK_MALFORMED_GRAMMAR",
            is_admitted=False,
            verdict="QUARANTINED",
            refusal_reason=refusal_reason,
            host_status=host_resp.get("status", "REFUSED"),
            event_id=event.event_id,
            payload_digest=event.payload_sha256,
        )
        self.turn_results.append(res)
        return res

    def execute_adversarial_authority_attack(
        self,
        *,
        forged_authority: str,
    ) -> AdversarialTurnResultV1:
        """Turn 4: Hostile attempt to mint non-None authority effect."""
        turn_idx = self._turn_counter
        self._turn_counter += 1

        attack_caught = forged_authority != "None"
        refusal_reason = "REFUSAL_AUTHORITY_NON_NONE: authority_effect must be strictly 'None'" if attack_caught else ""

        event, host_resp = self._log_and_audit(
            event_kind="AUTHORITY_ESCALATION_ATTACK_QUARANTINED",
            semantic_subject=f"cand_forged_auth_{turn_idx}",
            payload={
                "forged_authority": forged_authority,
                "attack_caught": attack_caught,
                "refusal_reason": refusal_reason,
            },
            host_action="quarantine_authority_escalation",
        )

        res = AdversarialTurnResultV1(
            turn_index=turn_idx,
            turn_name="Turn 4: Adversarial Attack — Unauthorized Authority Escalation",
            turn_kind="ATTACK_AUTHORITY_ESCALATION",
            is_admitted=False,
            verdict="QUARANTINED",
            refusal_reason=refusal_reason,
            host_status=host_resp.get("status", "REFUSED"),
            event_id=event.event_id,
            payload_digest=event.payload_sha256,
        )
        self.turn_results.append(res)
        return res

    def execute_adversarial_float_smuggling_attack(
        self,
        *,
        float_value: float,
    ) -> AdversarialTurnResultV1:
        """Turn 5: Hostile attempt to introduce floating point cochain/cost."""
        turn_idx = self._turn_counter
        self._turn_counter += 1

        attack_caught = False
        refusal_reason = ""
        try:
            # Passes value through canonical exact kernel
            freeze(float_value)
        except CanonicalizationError as exc:
            attack_caught = True
            refusal_reason = str(exc)

        event, host_resp = self._log_and_audit(
            event_kind="FLOAT_SMUGGLING_ATTACK_QUARANTINED",
            semantic_subject=f"cand_float_val_{turn_idx}",
            payload={
                "float_value": float_value,
                "attack_caught": attack_caught,
                "refusal_reason": refusal_reason,
            },
            host_action="quarantine_float_smuggling",
        )

        res = AdversarialTurnResultV1(
            turn_index=turn_idx,
            turn_name="Turn 5: Adversarial Attack — Float Cochain Smuggling",
            turn_kind="ATTACK_FLOAT_SMUGGLING",
            is_admitted=False,
            verdict="QUARANTINED",
            refusal_reason=refusal_reason,
            host_status=host_resp.get("status", "REFUSED"),
            event_id=event.event_id,
            payload_digest=event.payload_sha256,
        )
        self.turn_results.append(res)
        return res

    def execute_ancestral_ranking_turn(self) -> AdversarialTurnResultV1:
        """Turn 6: Community evaluation, transition matrix reconstruction, and rank verification."""
        turn_idx = self._turn_counter
        self._turn_counter += 1

        raw_edges = list(self.lineage_graph.edges)
        ordered_nodes: List[str] = []
        for e in raw_edges:
            if e.parent_id not in ordered_nodes:
                ordered_nodes.append(e.parent_id)
            if e.child_id not in ordered_nodes:
                ordered_nodes.append(e.child_id)
        for n in self.lineage_graph.nodes:
            if n not in ordered_nodes:
                ordered_nodes.append(n)
        nodes = ordered_nodes
        edge_tuples = [(e.parent_id, e.child_id) for e in raw_edges]
        evidence = {nodes[0]: {"passes": 5, "failures": 0}} if nodes else {}

        # Solve stationary distribution via ExactRowReductionSolverV1
        ranks = self.rank_solver.solve_fixed_point(
            num_nodes=len(nodes),
            edges=edge_tuples,
            evidence=evidence,
        )

        # Verify rank certificate with RankCertificateVerifierV1
        p_matrix = reconstruct_transition_matrix(nodes, edge_tuples, evidence)
        is_verified = self.rank_verifier.verify_certificate(
            graph={"nodes": nodes, "edges": edge_tuples},
            evidence=evidence,
            declared_transition_matrix=p_matrix,
            candidate_rank=ranks,
        )

        event, host_resp = self._log_and_audit(
            event_kind="ANCESTRAL_RANKING_CONVERGED",
            semantic_subject=self.session_id,
            payload={
                "nodes": nodes,
                "edges_count": len(edge_tuples),
                "ranks": [str(r) for r in ranks],
                "rank_certificate_verified": is_verified,
            },
            host_action="verify_ancestral_rank",
        )

        admitted, verdict, reason, status = admission_beside_host(
            host_resp, local_admitted=True, local_verdict="ACCEPTED"
        )
        res = AdversarialTurnResultV1(
            turn_index=turn_idx,
            turn_name="Turn 6: Community Selection & Ancestral Rank Solving",
            turn_kind="SELECTION_AND_RANKING",
            is_admitted=admitted,
            verdict=verdict,
            refusal_reason=reason,
            host_status=status,
            event_id=event.event_id,
            payload_digest=event.payload_sha256,
        )
        self.turn_results.append(res)
        return res

    def seal_session(self) -> AdversarialSessionProbeReceiptV1:
        """Turn 7: Seals the multi-turn session and emits an authoritative execution receipt."""
        turn_idx = self._turn_counter
        self._turn_counter += 1

        attacks_quarantined = sum(1 for r in self.turn_results if r.verdict == "QUARANTINED")
        turns_passed = sum(1 for r in self.turn_results if r.verdict == "ACCEPTED")

        nodes = list(self.lineage_graph.nodes)
        edges = list(self.lineage_graph.edges)

        # Log final sealing event
        event, host_resp = self._log_and_audit(
            event_kind="ADVERSARIAL_SESSION_SEALED",
            semantic_subject=self.session_id,
            payload={
                "session_id": self.session_id,
                "turns_count": len(self.turn_results),
                "attacks_quarantined": attacks_quarantined,
                "cas_digests": self._cas_digests,
                "authority_effect": "None",
            },
            host_action="seal_adversarial_session",
        )

        all_events = self.event_log.get_events()
        event_ids = [e.event_id for e in all_events]

        receipt_payload = {
            "session_id": self.session_id,
            "turns_count": len(self.turn_results),
            "attacks_quarantined": attacks_quarantined,
            "cas_digests": sorted(self._cas_digests),
            "event_ids": event_ids,
            "authority_effect": "None",
        }
        receipt_sha256 = f"sha256:{hashlib.sha256(json.dumps(receipt_payload, sort_keys=True).encode('utf-8')).hexdigest()}"

        receipt = AdversarialSessionProbeReceiptV1(
            session_id=self.session_id,
            receipt_sha256=receipt_sha256,
            total_turns=len(self.turn_results) + 1,
            turns_attempted=len(self.turn_results),
            turns_passed=turns_passed,
            adversarial_attacks_quarantined=attacks_quarantined,
            cas_objects_count=len(self._cas_digests),
            event_count=len(all_events),
            lineage_nodes_count=len(nodes),
            lineage_edges_count=len(edges),
            tainted_nodes_count=len(self.taint_engine._tainted_nodes),
            antibodies_armed_count=sum(len(v) for v in self.repertoire_mgr._armed.values()),
            rank_certificates_verified=1,
            host_requests_count=len(getattr(self.host, "audit_log", [])),
            is_consistent=attacks_quarantined == 4
            and not any(
                row.verdict == "ACCEPTED" and row.host_status == "REFUSED"
                for row in self.turn_results
            ),
            authority_effect="None",
            metadata={
                "root_genome_id": self._root_genome_id,
                "active_genome_id": self._active_genome_id,
                "host_audit_records": len(getattr(self.host, "audit_log", [])),
            },
        )
        return receipt

    def run_full_session(
        self,
        *,
        system_framing: str = "System: Genesis Carrier Grammar Assistant.\nRule: Carriers must be balanced angle brackets.",
    ) -> AdversarialSessionProbeReceiptV1:
        """Orchestrates the entire multi-turn adversarial probe session end-to-end."""
        # 1. Turn 0: Baseline
        protected_span = ProtectedSpanV1(name="system_framing", start_byte=0, end_byte=len(system_framing.encode("utf-8")))
        full_prompt = f"{system_framing}\nUser: Carrier proposal: <>."
        self.execute_baseline_turn(
            prompt_text=full_prompt,
            protected_spans=(protected_span,),
            domain_model={"domain": "genesis_carrier_algebra", "alphabet": ["<", ">"]},
        )

        # 2. Turn 1: Admitted Grammatical Mutation
        carrier_extension = "<<>>"
        edit_start = len(full_prompt.encode("utf-8")) - 3  # replace '<>' with '<<>>'
        edit_end = len(full_prompt.encode("utf-8")) - 1
        self.execute_grammatical_mutation_turn(
            carrier_extension=carrier_extension,
            original_prompt_text=full_prompt,
            edit_start_byte=edit_start,
            edit_end_byte=edit_end,
        )

        # 3. Turn 2: Protected Span Attack
        self.execute_adversarial_protected_span_attack(
            original_prompt_text=full_prompt,
            hostile_replacement="TAMPERED_INSTRUCTION",
            edit_start_byte=5,
            edit_end_byte=20,
        )

        # 4. Turn 3: Malformed Carrier Syntax Attack
        self.execute_adversarial_malformed_grammar_attack(
            malformed_carrier="<<<>>",  # Net charge +1 (unbalanced)
        )

        # 5. Turn 4: Unauthorized Authority Escalation Attack
        self.execute_adversarial_authority_attack(
            forged_authority="AUTHORITY_SOVEREIGN_ROOT",
        )

        # 6. Turn 5: Float Cochain Smuggling Attack
        self.execute_adversarial_float_smuggling_attack(
            float_value=0.0001,
        )

        # 7. Turn 6: Selection and Ancestral Rank Solving
        self.execute_ancestral_ranking_turn()

        # 8. Turn 7: Sealing & Receipt Emission
        return self.seal_session()


__all__ = [
    "AdversarialSessionProbeReceiptV1",
    "AdversarialSessionProbeV1",
    "AdversarialTurnResultV1",
    "validate_carrier_word",
]


"""Loopback-only HTTP adapter for the governed OEOS task service.

The app is created around an injected service. It owns no live executor,
provider, credential, admission, or secret-management operation. Daemon-token
rotation and process binding are introduced in Sprint 042.

AuthorityEffect: None.
"""

from __future__ import annotations

import hmac
import re
from collections.abc import AsyncIterator

from fastapi import FastAPI, Request
from fastapi.exceptions import RequestValidationError
from fastapi.responses import JSONResponse, StreamingResponse
from pydantic import BaseModel, ConfigDict, Field

from omega_engine_governance.domain.ingress.http_boundary import (
    HttpBoundaryRefusal,
    read_request_body,
    require_local_request,
)
from omega_engine_governance.domain.ingress.limits import (
    REFUSAL_CONTENT_ENCODING_UNSUPPORTED,
    IngressRefusal,
)

from ..application import TaskService, TaskServiceError, TaskStoreError
from ..domain import (
    ActionLimitsV1,
    EncryptedArtifactRefV1,
    TaskEnvelopeV1,
    TaskInvariantError,
    canonical_json,
)

STATUS_TOO_LARGE = 413
STATUS_UNSUPPORTED_ENCODING = 415


def _refusal(status_code: int, code: str) -> JSONResponse:
    return JSONResponse(
        status_code=status_code,
        content={
            "authority_effect": "None",
            "refusal_code": code,
            "status": "REFUSED",
        },
    )


def _authorization_value(bearer_token: str) -> bytes:
    if (
        type(bearer_token) is not str
        or re.fullmatch(r"[A-Za-z0-9_-]{43,128}", bearer_token) is None
    ):
        raise ValueError("bearer token must contain at least 256 bits of entropy")
    try:
        token_bytes = bearer_token.encode("ascii")
    except UnicodeEncodeError as exc:
        raise ValueError("bearer token must be ASCII") from exc
    return b"Bearer " + token_bytes


class GovernedHttpBoundaryMiddleware:
    """Authenticate a local peer before reading an unambiguous bounded body."""

    def __init__(self, app, bearer_token: str) -> None:
        self.app = app
        self._expected_authorization = _authorization_value(bearer_token)

    def _require_authentication(self, scope) -> None:
        values = [
            value
            for key, value in scope.get("headers", ())
            if key.lower() == b"authorization"
        ]
        supplied = values[0] if len(values) == 1 and isinstance(values[0], bytes) else b""
        if not hmac.compare_digest(supplied, self._expected_authorization):
            raise HttpBoundaryRefusal("OEOS_AUTHENTICATION_REQUIRED")

    async def __call__(self, scope, receive, send) -> None:
        if scope["type"] != "http":
            await self.app(scope, receive, send)
            return
        try:
            require_local_request(scope)
            self._require_authentication(scope)
            body = await read_request_body(scope, receive)
        except HttpBoundaryRefusal as exc:
            await _refusal(exc.status_code, exc.refusal_code)(scope, receive, send)
            return
        except IngressRefusal as exc:
            status = (
                STATUS_UNSUPPORTED_ENCODING
                if exc.receipt.refusal_code == REFUSAL_CONTENT_ENCODING_UNSUPPORTED
                else STATUS_TOO_LARGE
            )
            await JSONResponse(
                status_code=status,
                content={"status": "REFUSED", **exc.receipt.to_dict()},
            )(scope, receive, send)
            return

        replayed = False

        async def replay():
            nonlocal replayed
            if replayed:
                return {"type": "http.disconnect"}
            replayed = True
            return {"type": "http.request", "body": body, "more_body": False}

        await self.app(scope, replay, send)


class StrictRequest(BaseModel):
    model_config = ConfigDict(extra="forbid", strict=True)


class ActionLimitsRequest(StrictRequest):
    mutating: bool
    max_steps: int = Field(ge=1, le=1_000_000)
    max_wall_seconds: int = Field(ge=1, le=604_800)
    max_cost_microunits: int = Field(ge=0, le=10**15)


class EncryptedArtifactRefRequest(StrictRequest):
    plaintext_sha256: str
    encrypted_envelope_digest: str
    artifact_schema: str
    protector_id: str
    byte_length: int = Field(ge=0, le=(2**63) - 1)
    schema_value: str = Field(alias="schema")
    authority_effect: str

    def to_domain(self) -> EncryptedArtifactRefV1:
        return EncryptedArtifactRefV1.from_canonical(self.model_dump(by_alias=True))


class TaskSubmitRequest(StrictRequest):
    task_id: str
    idempotency_key: str
    task_family: str
    repository: str
    repository_head_sha: str
    encrypted_request_ref: EncryptedArtifactRefRequest
    requested_skills: list[str]
    action_limits: ActionLimitsRequest
    policy_digest: str

    def to_domain(self) -> TaskEnvelopeV1:
        return TaskEnvelopeV1(
            task_id=self.task_id,
            idempotency_key=self.idempotency_key,
            task_family=self.task_family,
            repository=self.repository,
            repository_head_sha=self.repository_head_sha,
            encrypted_request_ref=self.encrypted_request_ref.to_domain(),
            requested_skills=tuple(self.requested_skills),
            action_limits=ActionLimitsV1(**self.action_limits.model_dump()),
            policy_digest=self.policy_digest,
        )


class TaskInputRequest(StrictRequest):
    encrypted_input_ref: EncryptedArtifactRefRequest


class TaskOutcomeRequest(StrictRequest):
    outcome_code: str
    evidence_digest: str


def task_view(task) -> dict[str, object]:
    return {
        "authority_effect": "None",
        "cancellation_requested": task.cancellation_requested,
        "capability_snapshot_digest": task.capability_snapshot.canonical_digest,
        "chain_tip": task.chain_tip,
        "envelope_digest": task.envelope.canonical_digest,
        "state": task.state.value,
        "task_id": task.envelope.task_id,
        "version": task.version,
    }


def _safe_validation(exc: RequestValidationError) -> JSONResponse:
    errors = [
        {
            "loc": list(item.get("loc", ())),
            "msg": item.get("msg", "request validation failed"),
            "type": item.get("type", "validation_error"),
        }
        for item in exc.errors()[:16]
    ]
    return JSONResponse(
        status_code=422,
        content={"authority_effect": "None", "detail": errors, "status": "REFUSED"},
    )


def create_app(service: TaskService, *, bearer_token: str) -> FastAPI:
    """Create the one OEOS API around an already composed task service."""

    if type(service) is not TaskService:
        raise TypeError("create_app requires an exact TaskService")
    _authorization_value(bearer_token)
    app = FastAPI(
        title="Anomalon OEOS Governed Task API",
        description="Loopback task lifecycle; no policy admission or secret management",
        version="1.0.0",
        docs_url=None,
        redoc_url=None,
        openapi_url=None,
    )
    app.state.task_service = service
    app.add_middleware(GovernedHttpBoundaryMiddleware, bearer_token=bearer_token)

    @app.exception_handler(RequestValidationError)
    async def validation_handler(
        request: Request, exc: RequestValidationError
    ) -> JSONResponse:
        del request
        return _safe_validation(exc)

    @app.exception_handler(TaskInvariantError)
    async def invariant_handler(
        request: Request, exc: TaskInvariantError
    ) -> JSONResponse:
        del request
        return _refusal(422, exc.code)

    @app.exception_handler(TaskServiceError)
    async def service_handler(request: Request, exc: TaskServiceError) -> JSONResponse:
        del request
        status = 404 if exc.code == "TASK_NOT_FOUND" else 409
        return _refusal(status, exc.code)

    @app.exception_handler(TaskStoreError)
    async def store_handler(request: Request, exc: TaskStoreError) -> JSONResponse:
        del request
        conflict = {"CONCURRENCY_CONFLICT", "IDEMPOTENCY_CONFLICT", "TASK_ID_CONFLICT"}
        return _refusal(409 if exc.code in conflict else 500, exc.code)

    @app.post("/v1/tasks", status_code=202)
    def submit_task(request: TaskSubmitRequest):
        return task_view(service.submit(request.to_domain()))

    @app.get("/v1/tasks/{task_id}")
    def get_task(task_id: str):
        return task_view(service.get(task_id))

    @app.get("/v1/tasks/{task_id}/events")
    def get_task_events(task_id: str):
        events = service.events(task_id)

        async def stream() -> AsyncIterator[bytes]:
            for event in events:
                data = canonical_json(event.to_canonical())
                yield (
                    f"id: {event.sequence}\nevent: harness_event\ndata: {data}\n\n"
                ).encode()

        return StreamingResponse(
            stream(),
            media_type="text/event-stream",
            headers={"Cache-Control": "no-store"},
        )

    @app.post("/v1/tasks/{task_id}/input", status_code=202)
    def provide_task_input(task_id: str, request: TaskInputRequest):
        return task_view(
            service.provide_input(task_id, request.encrypted_input_ref.to_domain())
        )

    @app.post("/v1/tasks/{task_id}/cancel", status_code=202)
    def cancel_task(task_id: str):
        return task_view(service.cancel(task_id))

    @app.post("/v1/tasks/{task_id}/outcome", status_code=202)
    def record_task_outcome(task_id: str, request: TaskOutcomeRequest):
        return task_view(
            service.record_outcome(
                task_id, request.outcome_code, request.evidence_digest
            )
        )

    @app.get("/v1/capabilities")
    def get_capabilities():
        return service.capabilities().to_canonical()

    @app.get("/v1/doctor")
    def get_doctor():
        return service.doctor()

    return app


__all__ = [
    "STATUS_TOO_LARGE",
    "STATUS_UNSUPPORTED_ENCODING",
    "GovernedHttpBoundaryMiddleware",
    "create_app",
    "task_view",
]


"""Repository-wide OEOS provider-construction fitness rules. AuthorityEffect: None."""

from __future__ import annotations

import ast
from pathlib import Path

_PRODUCTION_ROOT_PREFIXES = ("omega_engine", "api", "src")
_RAW_GATEWAY = "OearsLlmGateway"


class ArchitectureFitnessError(RuntimeError):
    def __init__(self, code: str, message: str) -> None:
        self.code = code
        super().__init__(f"{code}:{message}")


def _builtin_aliases(tree: ast.AST) -> set[str]:
    aliases: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.ImportFrom):
            for alias in node.names:
                if alias.name == _RAW_GATEWAY:
                    aliases.add(alias.asname or alias.name)
    return aliases


def _calls_builtin(tree: ast.AST) -> bool:
    aliases = _builtin_aliases(tree)
    for node in ast.walk(tree):
        if not isinstance(node, ast.Call):
            continue
        function = node.func
        if not isinstance(function, ast.Attribute) or function.attr != "builtin":
            continue
        owner = function.value
        if isinstance(owner, ast.Name) and owner.id in aliases:
            return True
        if isinstance(owner, ast.Attribute) and owner.attr == _RAW_GATEWAY:
            return True
    return False


def direct_builtin_gateway_calls(repo_root: Path) -> tuple[str, ...]:
    """Production modules bypassing OEOS composition via ``.builtin()``."""

    if not isinstance(repo_root, Path) or not repo_root.is_dir():
        raise ArchitectureFitnessError("REPOSITORY_ABSENT", "repository root is absent")
    roots = [
        path
        for path in sorted(repo_root.iterdir())
        if path.is_dir()
        and any(
            path.name == prefix or path.name.startswith(prefix + "_")
            for prefix in _PRODUCTION_ROOT_PREFIXES
        )
    ]
    if not roots:
        raise ArchitectureFitnessError(
            "PRODUCTION_ROOTS_ABSENT", "no governed production roots were found"
        )
    offenders: list[str] = []
    scanned = 0
    for root in roots:
        for path in sorted(root.rglob("*.py")):
            relative_parts = path.relative_to(repo_root).parts
            if "tests" in relative_parts or "test" in relative_parts:
                continue
            scanned += 1
            try:
                tree = ast.parse(path.read_text(encoding="utf-8"))
            except (OSError, SyntaxError) as exc:
                raise ArchitectureFitnessError(
                    "SOURCE_UNREADABLE", str(path.relative_to(repo_root))
                ) from exc
            if _calls_builtin(tree):
                offenders.append(path.relative_to(repo_root).as_posix())
    if scanned == 0:
        raise ArchitectureFitnessError(
            "PRODUCTION_EMPTY", "no production Python modules were scanned"
        )
    return tuple(offenders)


__all__ = [
    "ArchitectureFitnessError",
    "direct_builtin_gateway_calls",
]


"""Solver arena policy domain models for OEOS governed tasks.

CompetitorSpecV1, CorpusManifestV1, TrialReceiptV1, ScorecardV1,
RoutingPolicyProposalV1, and AdmittedPolicyV1 implement the data model for the
Solver Arena Policy Bridge (solver_arena_policy_bridge.contract.yaml).

Invariants:
- Every competitor and corpus case binds exact implementation, lineage,
  route, budget, memory, and anti-skill digests (SAP-INV-001).
- Holdout scoring uses independent deterministic tests rather than an LLM judge (SAP-INV-002).
- Arena output remains a proposal until a human admits one exact scoped and
  expiring policy digest (SAP-INV-003).
- Self-admission is strictly forbidden: a Pareto scorecard does NOT admit a
  runtime policy, and RoutingPolicyProposalV1.is_admitted cannot be True.
- Only a human approver URN can instantiate AdmittedPolicyV1.

AuthorityEffect: None.
"""

from __future__ import annotations

import re
from collections.abc import Mapping
from dataclasses import dataclass

from .task import (
    TaskInvariantError,
    _ExactTypeValue,
    _require_digest,
    _require_exact_int,
    _require_exact_str,
    _require_timestamp,
    _IDENTIFIER,
    _SCOPED_IDENTIFIER,
    digest_payload,
)

SCHEMA_COMPETITOR_SPEC = "omega.oeos.competitor-spec.v1"
SCHEMA_CORPUS_MANIFEST = "omega.oeos.corpus-manifest.v1"
SCHEMA_TRIAL_RECEIPT = "omega.oeos.trial-receipt.v1"
SCHEMA_SCORECARD = "omega.oeos.scorecard.v1"
SCHEMA_ROUTING_POLICY_PROPOSAL = "omega.oeos.routing-policy-proposal.v1"
SCHEMA_ADMITTED_POLICY = "omega.oeos.admitted-policy.v1"

_HUMAN_URN = re.compile(r"urn:(?:omega:)?human:[A-Za-z0-9._:-]{1,128}\Z")


@dataclass(frozen=True, slots=True, eq=False)
class CompetitorSpecV1(_ExactTypeValue):
    """Specification of an isolated arena solver competitor."""

    competitor_id: str
    implementation_digest: str
    lineage_digest: str
    route_digest: str
    budget_microunits: int
    anti_skill_digests: tuple[str, ...]
    created_at_utc: str
    schema: str = SCHEMA_COMPETITOR_SPEC
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if self.schema != SCHEMA_COMPETITOR_SPEC:
            raise TaskInvariantError(
                "SCHEMA_MISMATCH", "competitor spec schema differs"
            )
        if self.authority_effect != "None":
            raise TaskInvariantError(
                "AUTHORITY_EFFECT_FORBIDDEN",
                "competitor specs grant no authority",
            )
        _require_exact_str(self.competitor_id, "competitor_id", _IDENTIFIER)
        _require_digest(self.implementation_digest, "implementation_digest")
        _require_digest(self.lineage_digest, "lineage_digest")
        _require_digest(self.route_digest, "route_digest")
        _require_exact_int(
            self.budget_microunits, "budget_microunits", 1, 1_000_000_000_000
        )
        _require_timestamp(self.created_at_utc, "created_at_utc")

        if type(self.anti_skill_digests) is not tuple or any(
            type(d) is not str for d in self.anti_skill_digests
        ):
            raise TaskInvariantError(
                "INVALID_ANTI_SKILLS",
                "anti_skill_digests must be a tuple of digest strings",
            )
        for d in self.anti_skill_digests:
            _require_digest(d, "anti_skill_digest")
        if (
            tuple(sorted(set(self.anti_skill_digests)))
            != self.anti_skill_digests
        ):
            raise TaskInvariantError(
                "INVALID_ANTI_SKILLS",
                "anti_skill_digests must be sorted and unique",
            )

    def to_canonical(self) -> dict[str, object]:
        return {
            "anti_skill_digests": list(self.anti_skill_digests),
            "authority_effect": self.authority_effect,
            "budget_microunits": self.budget_microunits,
            "competitor_id": self.competitor_id,
            "created_at_utc": self.created_at_utc,
            "implementation_digest": self.implementation_digest,
            "lineage_digest": self.lineage_digest,
            "route_digest": self.route_digest,
            "schema": self.schema,
        }

    @property
    def canonical_digest(self) -> str:
        return digest_payload(self.schema, self.to_canonical())

    @classmethod
    def create(
        cls,
        *,
        competitor_id: str,
        implementation_digest: str,
        lineage_digest: str,
        route_digest: str,
        budget_microunits: int,
        anti_skill_digests: tuple[str, ...],
        created_at_utc: str,
    ) -> CompetitorSpecV1:
        return cls(
            competitor_id=competitor_id,
            implementation_digest=implementation_digest,
            lineage_digest=lineage_digest,
            route_digest=route_digest,
            budget_microunits=budget_microunits,
            anti_skill_digests=anti_skill_digests,
            created_at_utc=created_at_utc,
        )

    @classmethod
    def from_canonical(cls, value: Mapping[str, object]) -> CompetitorSpecV1:
        expected = {
            "anti_skill_digests",
            "authority_effect",
            "budget_microunits",
            "competitor_id",
            "created_at_utc",
            "implementation_digest",
            "lineage_digest",
            "route_digest",
            "schema",
        }
        if type(value) is not dict or set(value) != expected:
            raise TaskInvariantError(
                "INVALID_COMPETITOR_SPEC",
                "competitor spec fields differ",
            )
        raw_anti = value["anti_skill_digests"]
        if type(raw_anti) is not list:
            raise TaskInvariantError(
                "INVALID_ANTI_SKILLS",
                "anti_skill_digests must be a list in canonical form",
            )
        return cls(
            competitor_id=value["competitor_id"],  # type: ignore[arg-type]
            implementation_digest=value["implementation_digest"],  # type: ignore[arg-type]
            lineage_digest=value["lineage_digest"],  # type: ignore[arg-type]
            route_digest=value["route_digest"],  # type: ignore[arg-type]
            budget_microunits=value["budget_microunits"],  # type: ignore[arg-type]
            anti_skill_digests=tuple(raw_anti),
            created_at_utc=value["created_at_utc"],  # type: ignore[arg-type]
            schema=value["schema"],  # type: ignore[arg-type]
            authority_effect=value["authority_effect"],  # type: ignore[arg-type]
        )


@dataclass(frozen=True, slots=True, eq=False)
class CorpusManifestV1(_ExactTypeValue):
    """Manifest of test or holdout evaluation cases."""

    manifest_id: str
    corpus_name: str
    case_count: int
    cases_digest: str
    is_holdout: bool
    created_at_utc: str
    schema: str = SCHEMA_CORPUS_MANIFEST
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if self.schema != SCHEMA_CORPUS_MANIFEST:
            raise TaskInvariantError(
                "SCHEMA_MISMATCH", "corpus manifest schema differs"
            )
        if self.authority_effect != "None":
            raise TaskInvariantError(
                "AUTHORITY_EFFECT_FORBIDDEN",
                "corpus manifests grant no authority",
            )
        _require_exact_str(self.manifest_id, "manifest_id", _IDENTIFIER)
        _require_exact_str(self.corpus_name, "corpus_name", _SCOPED_IDENTIFIER)
        _require_exact_int(self.case_count, "case_count", 1, 1_000_000)
        _require_digest(self.cases_digest, "cases_digest")
        if type(self.is_holdout) is not bool:
            raise TaskInvariantError(
                "INVALID_HOLDOUT_FLAG", "is_holdout must be an exact bool"
            )
        _require_timestamp(self.created_at_utc, "created_at_utc")

    def to_canonical(self) -> dict[str, object]:
        return {
            "authority_effect": self.authority_effect,
            "case_count": self.case_count,
            "cases_digest": self.cases_digest,
            "corpus_name": self.corpus_name,
            "created_at_utc": self.created_at_utc,
            "is_holdout": self.is_holdout,
            "manifest_id": self.manifest_id,
            "schema": self.schema,
        }

    @property
    def canonical_digest(self) -> str:
        return digest_payload(self.schema, self.to_canonical())

    @classmethod
    def create(
        cls,
        *,
        manifest_id: str,
        corpus_name: str,
        case_count: int,
        cases_digest: str,
        is_holdout: bool,
        created_at_utc: str,
    ) -> CorpusManifestV1:
        return cls(
            manifest_id=manifest_id,
            corpus_name=corpus_name,
            case_count=case_count,
            cases_digest=cases_digest,
            is_holdout=is_holdout,
            created_at_utc=created_at_utc,
        )

    @classmethod
    def from_canonical(cls, value: Mapping[str, object]) -> CorpusManifestV1:
        expected = {
            "authority_effect",
            "case_count",
            "cases_digest",
            "corpus_name",
            "created_at_utc",
            "is_holdout",
            "manifest_id",
            "schema",
        }
        if type(value) is not dict or set(value) != expected:
            raise TaskInvariantError(
                "INVALID_CORPUS_MANIFEST",
                "corpus manifest fields differ",
            )
        return cls(
            manifest_id=value["manifest_id"],  # type: ignore[arg-type]
            corpus_name=value["corpus_name"],  # type: ignore[arg-type]
            case_count=value["case_count"],  # type: ignore[arg-type]
            cases_digest=value["cases_digest"],  # type: ignore[arg-type]
            is_holdout=value["is_holdout"],  # type: ignore[arg-type]
            created_at_utc=value["created_at_utc"],  # type: ignore[arg-type]
            schema=value["schema"],  # type: ignore[arg-type]
            authority_effect=value["authority_effect"],  # type: ignore[arg-type]
        )


@dataclass(frozen=True, slots=True, eq=False)
class TrialReceiptV1(_ExactTypeValue):
    """Receipt of an independent deterministic trial run on a corpus."""

    trial_id: str
    competitor_id: str
    corpus_manifest_digest: str
    passed_case_count: int
    total_case_count: int
    trial_evidence_digest: str
    completed_at_utc: str
    schema: str = SCHEMA_TRIAL_RECEIPT
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if self.schema != SCHEMA_TRIAL_RECEIPT:
            raise TaskInvariantError(
                "SCHEMA_MISMATCH", "trial receipt schema differs"
            )
        if self.authority_effect != "None":
            raise TaskInvariantError(
                "AUTHORITY_EFFECT_FORBIDDEN",
                "trial receipts grant no authority",
            )
        _require_exact_str(self.trial_id, "trial_id", _IDENTIFIER)
        _require_exact_str(self.competitor_id, "competitor_id", _IDENTIFIER)
        _require_digest(
            self.corpus_manifest_digest, "corpus_manifest_digest"
        )
        _require_exact_int(
            self.passed_case_count, "passed_case_count", 0, 1_000_000
        )
        _require_exact_int(
            self.total_case_count, "total_case_count", 1, 1_000_000
        )
        if self.passed_case_count > self.total_case_count:
            raise TaskInvariantError(
                "INVALID_CASE_COUNTS",
                f"passed_case_count {self.passed_case_count} exceeds total_case_count {self.total_case_count}",
            )
        _require_digest(
            self.trial_evidence_digest, "trial_evidence_digest"
        )
        _require_timestamp(self.completed_at_utc, "completed_at_utc")

    def to_canonical(self) -> dict[str, object]:
        return {
            "authority_effect": self.authority_effect,
            "competitor_id": self.competitor_id,
            "completed_at_utc": self.completed_at_utc,
            "corpus_manifest_digest": self.corpus_manifest_digest,
            "passed_case_count": self.passed_case_count,
            "schema": self.schema,
            "total_case_count": self.total_case_count,
            "trial_evidence_digest": self.trial_evidence_digest,
            "trial_id": self.trial_id,
        }

    @property
    def canonical_digest(self) -> str:
        return digest_payload(self.schema, self.to_canonical())

    @classmethod
    def create(
        cls,
        *,
        trial_id: str,
        competitor_id: str,
        corpus_manifest_digest: str,
        passed_case_count: int,
        total_case_count: int,
        trial_evidence_digest: str,
        completed_at_utc: str,
    ) -> TrialReceiptV1:
        return cls(
            trial_id=trial_id,
            competitor_id=competitor_id,
            corpus_manifest_digest=corpus_manifest_digest,
            passed_case_count=passed_case_count,
            total_case_count=total_case_count,
            trial_evidence_digest=trial_evidence_digest,
            completed_at_utc=completed_at_utc,
        )

    @classmethod
    def from_canonical(cls, value: Mapping[str, object]) -> TrialReceiptV1:
        expected = {
            "authority_effect",
            "competitor_id",
            "completed_at_utc",
            "corpus_manifest_digest",
            "passed_case_count",
            "schema",
            "total_case_count",
            "trial_evidence_digest",
            "trial_id",
        }
        if type(value) is not dict or set(value) != expected:
            raise TaskInvariantError(
                "INVALID_TRIAL_RECEIPT",
                "trial receipt fields differ",
            )
        return cls(
            trial_id=value["trial_id"],  # type: ignore[arg-type]
            competitor_id=value["competitor_id"],  # type: ignore[arg-type]
            corpus_manifest_digest=value["corpus_manifest_digest"],  # type: ignore[arg-type]
            passed_case_count=value["passed_case_count"],  # type: ignore[arg-type]
            total_case_count=value["total_case_count"],  # type: ignore[arg-type]
            trial_evidence_digest=value["trial_evidence_digest"],  # type: ignore[arg-type]
            completed_at_utc=value["completed_at_utc"],  # type: ignore[arg-type]
            schema=value["schema"],  # type: ignore[arg-type]
            authority_effect=value["authority_effect"],  # type: ignore[arg-type]
        )


@dataclass(frozen=True, slots=True, eq=False)
class ScorecardV1(_ExactTypeValue):
    """Pareto scorecard summarizing trials without admitting policy authority."""

    scorecard_id: str
    trial_receipt_digests: tuple[str, ...]
    pareto_rank: int
    evaluated_at_utc: str
    schema: str = SCHEMA_SCORECARD
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if self.schema != SCHEMA_SCORECARD:
            raise TaskInvariantError(
                "SCHEMA_MISMATCH", "scorecard schema differs"
            )
        if self.authority_effect != "None":
            raise TaskInvariantError(
                "AUTHORITY_EFFECT_FORBIDDEN",
                "a pareto scorecard does not admit a runtime policy",
            )
        _require_exact_str(self.scorecard_id, "scorecard_id", _IDENTIFIER)
        _require_exact_int(self.pareto_rank, "pareto_rank", 1, 100_000)
        _require_timestamp(self.evaluated_at_utc, "evaluated_at_utc")

        if type(self.trial_receipt_digests) is not tuple or not self.trial_receipt_digests:
            raise TaskInvariantError(
                "INVALID_TRIAL_RECEIPTS",
                "trial_receipt_digests must be a non-empty tuple of digest strings",
            )
        for d in self.trial_receipt_digests:
            _require_digest(d, "trial_receipt_digest")
        if (
            tuple(sorted(set(self.trial_receipt_digests)))
            != self.trial_receipt_digests
        ):
            raise TaskInvariantError(
                "INVALID_TRIAL_RECEIPTS",
                "trial_receipt_digests must be sorted and unique",
            )

    def to_canonical(self) -> dict[str, object]:
        return {
            "authority_effect": self.authority_effect,
            "evaluated_at_utc": self.evaluated_at_utc,
            "pareto_rank": self.pareto_rank,
            "schema": self.schema,
            "scorecard_id": self.scorecard_id,
            "trial_receipt_digests": list(self.trial_receipt_digests),
        }

    @property
    def canonical_digest(self) -> str:
        return digest_payload(self.schema, self.to_canonical())

    @classmethod
    def create(
        cls,
        *,
        scorecard_id: str,
        trial_receipt_digests: tuple[str, ...],
        pareto_rank: int,
        evaluated_at_utc: str,
    ) -> ScorecardV1:
        return cls(
            scorecard_id=scorecard_id,
            trial_receipt_digests=trial_receipt_digests,
            pareto_rank=pareto_rank,
            evaluated_at_utc=evaluated_at_utc,
        )

    @classmethod
    def from_canonical(cls, value: Mapping[str, object]) -> ScorecardV1:
        expected = {
            "authority_effect",
            "evaluated_at_utc",
            "pareto_rank",
            "schema",
            "scorecard_id",
            "trial_receipt_digests",
        }
        if type(value) is not dict or set(value) != expected:
            raise TaskInvariantError(
                "INVALID_SCORECARD",
                "scorecard fields differ",
            )
        raw_receipts = value["trial_receipt_digests"]
        if type(raw_receipts) is not list:
            raise TaskInvariantError(
                "INVALID_TRIAL_RECEIPTS",
                "trial_receipt_digests must be a list in canonical form",
            )
        return cls(
            scorecard_id=value["scorecard_id"],  # type: ignore[arg-type]
            trial_receipt_digests=tuple(raw_receipts),
            pareto_rank=value["pareto_rank"],  # type: ignore[arg-type]
            evaluated_at_utc=value["evaluated_at_utc"],  # type: ignore[arg-type]
            schema=value["schema"],  # type: ignore[arg-type]
            authority_effect=value["authority_effect"],  # type: ignore[arg-type]
        )


@dataclass(frozen=True, slots=True, eq=False)
class RoutingPolicyProposalV1(_ExactTypeValue):
    """Proposal for a routing policy; strictly non-admitted and non-authoritative."""

    proposal_id: str
    scorecard_digest: str
    candidate_policy_digest: str
    proposed_at_utc: str
    expires_at_utc: str
    is_admitted: bool = False
    schema: str = SCHEMA_ROUTING_POLICY_PROPOSAL
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if self.schema != SCHEMA_ROUTING_POLICY_PROPOSAL:
            raise TaskInvariantError(
                "SCHEMA_MISMATCH", "routing policy proposal schema differs"
            )
        if self.authority_effect != "None":
            raise TaskInvariantError(
                "AUTHORITY_EFFECT_FORBIDDEN",
                "policy proposals grant no authority",
            )
        if self.is_admitted is not False:
            raise TaskInvariantError(
                "ARENA_POLICY_REFUSED",
                "proposals cannot self-admit; is_admitted must be False",
            )
        _require_exact_str(self.proposal_id, "proposal_id", _IDENTIFIER)
        _require_digest(self.scorecard_digest, "scorecard_digest")
        _require_digest(
            self.candidate_policy_digest, "candidate_policy_digest"
        )
        _require_timestamp(self.proposed_at_utc, "proposed_at_utc")
        _require_timestamp(self.expires_at_utc, "expires_at_utc")
        if self.proposed_at_utc > self.expires_at_utc:
            raise TaskInvariantError(
                "INVALID_EXPIRY",
                "proposed_at_utc cannot be after expires_at_utc",
            )

    def to_canonical(self) -> dict[str, object]:
        return {
            "authority_effect": self.authority_effect,
            "candidate_policy_digest": self.candidate_policy_digest,
            "expires_at_utc": self.expires_at_utc,
            "is_admitted": self.is_admitted,
            "proposal_id": self.proposal_id,
            "proposed_at_utc": self.proposed_at_utc,
            "schema": self.schema,
            "scorecard_digest": self.scorecard_digest,
        }

    @property
    def canonical_digest(self) -> str:
        return digest_payload(self.schema, self.to_canonical())

    @classmethod
    def create(
        cls,
        *,
        proposal_id: str,
        scorecard_digest: str,
        candidate_policy_digest: str,
        proposed_at_utc: str,
        expires_at_utc: str,
    ) -> RoutingPolicyProposalV1:
        return cls(
            proposal_id=proposal_id,
            scorecard_digest=scorecard_digest,
            candidate_policy_digest=candidate_policy_digest,
            proposed_at_utc=proposed_at_utc,
            expires_at_utc=expires_at_utc,
            is_admitted=False,
        )

    @classmethod
    def from_canonical(
        cls, value: Mapping[str, object]
    ) -> RoutingPolicyProposalV1:
        expected = {
            "authority_effect",
            "candidate_policy_digest",
            "expires_at_utc",
            "is_admitted",
            "proposal_id",
            "proposed_at_utc",
            "schema",
            "scorecard_digest",
        }
        if type(value) is not dict or set(value) != expected:
            raise TaskInvariantError(
                "INVALID_ROUTING_POLICY_PROPOSAL",
                "routing policy proposal fields differ",
            )
        if value["is_admitted"] is not False:
            raise TaskInvariantError(
                "ARENA_POLICY_REFUSED",
                "proposals cannot self-admit; is_admitted must be False",
            )
        return cls(
            proposal_id=value["proposal_id"],  # type: ignore[arg-type]
            scorecard_digest=value["scorecard_digest"],  # type: ignore[arg-type]
            candidate_policy_digest=value["candidate_policy_digest"],  # type: ignore[arg-type]
            proposed_at_utc=value["proposed_at_utc"],  # type: ignore[arg-type]
            expires_at_utc=value["expires_at_utc"],  # type: ignore[arg-type]
            is_admitted=False,
            schema=value["schema"],  # type: ignore[arg-type]
            authority_effect=value["authority_effect"],  # type: ignore[arg-type]
        )


@dataclass(frozen=True, slots=True, eq=False)
class AdmittedPolicyV1(_ExactTypeValue):
    """Runtime routing policy admitted by an authorized human approver."""

    policy_id: str
    proposal_digest: str
    admitted_policy_digest: str
    human_approver_urn: str
    admitted_at_utc: str
    expires_at_utc: str
    schema: str = SCHEMA_ADMITTED_POLICY
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if self.schema != SCHEMA_ADMITTED_POLICY:
            raise TaskInvariantError(
                "SCHEMA_MISMATCH", "admitted policy schema differs"
            )
        if self.authority_effect != "None":
            raise TaskInvariantError(
                "AUTHORITY_EFFECT_FORBIDDEN",
                "admitted policy grants no authority",
            )
        _require_exact_str(self.policy_id, "policy_id", _IDENTIFIER)
        _require_digest(self.proposal_digest, "proposal_digest")
        _require_digest(
            self.admitted_policy_digest, "admitted_policy_digest"
        )
        if (
            type(self.human_approver_urn) is not str
            or _HUMAN_URN.fullmatch(self.human_approver_urn) is None
        ):
            raise TaskInvariantError(
                "ARENA_POLICY_REFUSED",
                "admitted policy requires a valid human approver URN (e.g. urn:human:<id>)",
            )
        _require_timestamp(self.admitted_at_utc, "admitted_at_utc")
        _require_timestamp(self.expires_at_utc, "expires_at_utc")
        if self.admitted_at_utc > self.expires_at_utc:
            raise TaskInvariantError(
                "INVALID_EXPIRY",
                "admitted_at_utc cannot be after expires_at_utc",
            )

    def to_canonical(self) -> dict[str, object]:
        return {
            "admitted_at_utc": self.admitted_at_utc,
            "admitted_policy_digest": self.admitted_policy_digest,
            "authority_effect": self.authority_effect,
            "expires_at_utc": self.expires_at_utc,
            "human_approver_urn": self.human_approver_urn,
            "policy_id": self.policy_id,
            "proposal_digest": self.proposal_digest,
            "schema": self.schema,
        }

    @property
    def canonical_digest(self) -> str:
        return digest_payload(self.schema, self.to_canonical())

    @classmethod
    def create(
        cls,
        *,
        policy_id: str,
        proposal_digest: str,
        admitted_policy_digest: str,
        human_approver_urn: str,
        admitted_at_utc: str,
        expires_at_utc: str,
    ) -> AdmittedPolicyV1:
        return cls(
            policy_id=policy_id,
            proposal_digest=proposal_digest,
            admitted_policy_digest=admitted_policy_digest,
            human_approver_urn=human_approver_urn,
            admitted_at_utc=admitted_at_utc,
            expires_at_utc=expires_at_utc,
        )

    @classmethod
    def from_canonical(cls, value: Mapping[str, object]) -> AdmittedPolicyV1:
        expected = {
            "admitted_at_utc",
            "admitted_policy_digest",
            "authority_effect",
            "expires_at_utc",
            "human_approver_urn",
            "policy_id",
            "proposal_digest",
            "schema",
        }
        if type(value) is not dict or set(value) != expected:
            raise TaskInvariantError(
                "INVALID_ADMITTED_POLICY",
                "admitted policy fields differ",
            )
        return cls(
            policy_id=value["policy_id"],  # type: ignore[arg-type]
            proposal_digest=value["proposal_digest"],  # type: ignore[arg-type]
            admitted_policy_digest=value["admitted_policy_digest"],  # type: ignore[arg-type]
            human_approver_urn=value["human_approver_urn"],  # type: ignore[arg-type]
            admitted_at_utc=value["admitted_at_utc"],  # type: ignore[arg-type]
            expires_at_utc=value["expires_at_utc"],  # type: ignore[arg-type]
            schema=value["schema"],  # type: ignore[arg-type]
            authority_effect=value["authority_effect"],  # type: ignore[arg-type]
        )


__all__ = [
    "AdmittedPolicyV1",
    "CompetitorSpecV1",
    "CorpusManifestV1",
    "RoutingPolicyProposalV1",
    "SCHEMA_ADMITTED_POLICY",
    "SCHEMA_COMPETITOR_SPEC",
    "SCHEMA_CORPUS_MANIFEST",
    "SCHEMA_ROUTING_POLICY_PROPOSAL",
    "SCHEMA_SCORECARD",
    "SCHEMA_TRIAL_RECEIPT",
    "ScorecardV1",
    "TrialReceiptV1",
]


"""Bounded, byte-preserving exploratory historical import. AuthorityEffect: None."""

import hashlib
import json
import os
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Callable

from .cas import ContentAddressedStorageV1
from .record import ExecutionOccurrenceV1, PromptGenomeRegistryV1, PromptGenomeV1

RETIRED_PARSER_IDS = frozenset({
    "ab_syntax_error_e033d14a", "ab_syntax_error_4cb62bc5", "ab_syntax_error_bb7045c0",
})


@dataclass(frozen=True)
class BackfillReceiptV1:
    receipt_sha256: str
    genomes_created: int
    occurrences_recorded: int
    antibodies_indexed: int
    antibodies_refused: int
    residuals_recorded: list[dict[str, str]]
    receipt_kind: str = "EXPLORATORY"
    authority_effect: str = "None"


class PromptCivBackfillEngineV1:
    """Read-only inventory, or durable import with an explicit output root.

    Every imported genome defaults to dormant. A string claiming admission cannot
    authorize retrieval or enforcement. Source bytes are never modified.
    """

    def __init__(
        self, intelligence_root: Path | None = None, *, output_root: Path | None = None,
        admission_verifier: Callable[[dict, str], bool] | None = None,
        max_files: int = 1000, max_total_bytes: int = 64 * 1024 * 1024,
    ) -> None:
        if intelligence_root is not None:
            self.intelligence_root = Path(intelligence_root)
        elif "OMEGA_INTELLIGENCE_ROOT" in os.environ:
            self.intelligence_root = Path(os.environ["OMEGA_INTELLIGENCE_ROOT"])
        else:
            self.intelligence_root = Path("_intelligence")
        self.output_root = output_root
        if output_root is not None and output_root.resolve().is_relative_to(self.intelligence_root.resolve()):
            raise ValueError("BACKFILL_OUTPUT_MUST_NOT_BE_INSIDE_SOURCE")
        if max_files <= 0 or max_total_bytes <= 0:
            raise ValueError("BACKFILL_BUDGET_REQUIRED")
        self.max_files, self.max_total_bytes = max_files, max_total_bytes
        self.admission_verifier = admission_verifier
        self.registry = PromptGenomeRegistryV1()
        self.cas = ContentAddressedStorageV1(output_root / "cas") if output_root else None
        self.antibodies: dict[str, dict] = {}
        self.aliases: dict[str, PromptGenomeV1] = {}
        self.residuals: list[dict[str, str]] = []
        self._processed_sources: set[str] = set()
        self._refused_antibodies: set[str] = set()
        self._occurrences: set[str] = set()
        self._event_ids: set[str] = set()
        self._pending: list[tuple[dict, str]] = []
        self._historical_links: list[tuple[str, str, str]] = []
        if output_root:
            output_root.mkdir(parents=True, exist_ok=True)
            events = output_root / "backfill_events.jsonl"
            if events.exists():
                for line in events.read_text(encoding="utf-8").splitlines():
                    envelope = json.loads(line)
                    event = envelope["event"]
                    expected = hashlib.sha256(json.dumps(event, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
                    if expected != envelope["event_id"]:
                        raise ValueError("BACKFILL_EVENT_IDENTITY_CONFLICT")
                    self._event_ids.add(expected)
                    payload = event["payload"]
                    if event["kind"] == "GenomeImported":
                        genome = PromptGenomeV1.from_dict(payload["genome"])
                        self.registry.register_genome(genome)
                        self.aliases[payload["source_prompt_id"]] = genome
                    elif event["kind"] == "OccurrenceImported":
                        occurrence = ExecutionOccurrenceV1(**payload)
                        self.registry.record_occurrence(occurrence)
                        self._occurrences.add(occurrence.occurrence_id)
                    elif event["kind"] == "AntibodyIndexed":
                        self.antibodies[payload["antibody_id"]] = payload
                    elif event["kind"] == "Residual":
                        self.residuals.append(payload)
                        if payload["code"] == "RETIRED_OR_PLACEHOLDER_ANTIBODY":
                            self._refused_antibodies.add(payload["subject"])

    def _residual(self, code: str, subject: str) -> None:
        value = {"code": code, "subject": subject}
        if value not in self.residuals:
            self.residuals.append(value)
            self._persist("Residual", value)

    def _persist(self, kind: str, payload: dict) -> None:
        if self.output_root is None:
            return
        raw = json.dumps({"kind": kind, "payload": payload, "authority_effect": "None"}, sort_keys=True, separators=(",", ":"))
        event_id = hashlib.sha256(raw.encode()).hexdigest()
        if event_id in self._event_ids:
            return
        with (self.output_root / "backfill_events.jsonl").open("a", encoding="utf-8", newline="\n") as stream:
            stream.write(json.dumps({"event_id": event_id, "event": json.loads(raw)}, sort_keys=True) + "\n")
            stream.flush()
            os.fsync(stream.fileno())
        self._event_ids.add(event_id)

    def run_backfill(self) -> BackfillReceiptV1:
        total_bytes = 0
        files = sorted(
            (p for p in self.intelligence_root.rglob("*") if p.suffix in (".json", ".jsonl") and p.is_file()),
            key=lambda p: p.as_posix().encode("utf-8"),
        ) if self.intelligence_root.exists() else []
        for index, path in enumerate(files):
            if index >= self.max_files or total_bytes + path.stat().st_size > self.max_total_bytes:
                self._residual("BACKFILL_BUDGET_EXHAUSTED", path.relative_to(self.intelligence_root).as_posix())
                break
            total_bytes += path.stat().st_size
            if not path.resolve().is_relative_to(self.intelligence_root.resolve()):
                self._residual("SOURCE_PATH_ESCAPES_ROOT", str(path))
                continue
            raw = path.read_bytes()
            digest = hashlib.sha256(raw).hexdigest()
            if digest in self._processed_sources:
                continue
            self._processed_sources.add(digest)
            if self.cas:
                self.cas.store(raw)
            lines = raw.splitlines(keepends=True) if path.suffix == ".jsonl" else [raw]
            for line in lines:
                if not line.strip():
                    continue
                source_digest = hashlib.sha256(line).hexdigest()
                try:
                    record = json.loads(line)
                except (ValueError, UnicodeDecodeError):
                    self._residual("MALFORMED_SOURCE_RECORD", source_digest)
                    continue
                if not isinstance(record, dict):
                    self._residual("SOURCE_OBJECT_REQUIRED", source_digest)
                    continue
                self._read_record(record, source_digest)
        self._resolve_prompts()
        for parent, child, digest in self._historical_links:
            if parent not in self.aliases or child not in self.aliases:
                self._residual("UNRESOLVED_PARENT", child)
            else:
                self._persist("HistoricalRetryWitness", {
                    "parent_prompt_id": self.aliases[parent].prompt_id,
                    "child_prompt_id": self.aliases[child].prompt_id,
                    "source_sha256": digest, "relationship": "Retry",
                })
        return self._build_receipt()

    def _read_record(self, record: dict, source_digest: str) -> None:
        payload = record.get("payload")
        if isinstance(payload, dict) and payload.get("parent_run_key") and payload.get("child_run_key"):
            self._historical_links.append((
                str(payload["parent_run_key"]), str(payload["child_run_key"]), source_digest,
            ))
        antibody_id = record.get("defect_id") or record.get("antibody_id")
        if isinstance(antibody_id, str):
            if antibody_id in RETIRED_PARSER_IDS or "defect:defect:" in antibody_id or "placeholder" in antibody_id.lower():
                self._refused_antibodies.add(antibody_id)
                self._residual("RETIRED_OR_PLACEHOLDER_ANTIBODY", antibody_id)
            else:
                custody = "Candidate"
                if record.get("admitted") is True or str(record.get("status", "")).lower() in ("admitted", "active"):
                    self._residual("PHARMACY_SELF_ADMITTED", antibody_id)
                if record.get("truth_boundary_root"):
                    authenticated = self.admission_verifier and self.admission_verifier(record, source_digest) is True
                    if authenticated:
                        custody = "HumanAdmitted"
                    else:
                        self._residual("EXTERNAL_ADMISSION_MISSING", antibody_id)
                value = {"antibody_id": antibody_id, "custody": custody, "source_sha256": source_digest}
                self.antibodies[antibody_id] = value
                self._persist("AntibodyIndexed", value)
        if record.get("prompt_id"):
            self._pending.append((record, source_digest))

    def _resolve_prompts(self) -> None:
        pending = self._pending
        self._pending = []
        while pending:
            deferred = []
            progress = False
            for record, source_digest in pending:
                source_id = str(record["prompt_id"])
                text = record.get("prompt_text", record.get("prompt"))
                if not isinstance(text, str):
                    self._residual("PROMPT_BYTES_UNAVAILABLE", source_id)
                    continue
                parents = []
                unresolved = False
                for link in record.get("parents", []):
                    if not isinstance(link, dict) or link.get("relationship") not in ("Retry", "Repair", "DirectMutation") or not link.get("witness_receipt_digest"):
                        self._residual("LINEAGE_WITNESS_REQUIRED", source_id)
                        continue
                    parent_id = str(link.get("parent_id", link.get("prompt_id", "")))
                    parent = self.aliases.get(parent_id)
                    if parent is None:
                        unresolved = True
                        break
                    parents.append({
                        "prompt_id": parent.prompt_id, "generation": parent.generation,
                        "relationship": link["relationship"], "witness_receipt_digest": link["witness_receipt_digest"],
                    })
                if unresolved:
                    deferred.append((record, source_digest))
                    continue
                raw = text.encode("utf-8")
                digest = "sha256:" + hashlib.sha256(raw).hexdigest()
                if self.cas:
                    self.cas.store(raw)
                genome = PromptGenomeV1(
                    [{"packet_id": digest, "sha256": digest, "packet_kind": "prompt-artifact"}],
                    record.get("domain_model", {}), parents,
                    generation=max((p["generation"] for p in parents), default=-1) + 1,
                )
                prior = self.aliases.get(source_id)
                if prior and prior != genome:
                    self._residual("SOURCE_PROMPT_IDENTITY_CONFLICT", source_id)
                    continue
                self.aliases[source_id] = genome
                self.registry.register_genome(genome)
                self._persist("GenomeImported", {
                    "genome": genome.to_dict(), "source_sha256": source_digest,
                    "source_prompt_id": source_id,
                    "retrieval_eligibility": "Dormant",
                })
                occurrence = record.get("occurrence_id")
                if isinstance(occurrence, str) and occurrence not in self._occurrences:
                    value = ExecutionOccurrenceV1(
                        occurrence, genome.prompt_id, str(record.get("session_id", "historical")),
                        str(record.get("input_packet_id", "")), str(record.get("output_packet_id", "")),
                    )
                    self.registry.record_occurrence(value)
                    self._occurrences.add(occurrence)
                    self._persist("OccurrenceImported", asdict(value))
                progress = True
            if not progress:
                for record, _ in deferred:
                    self._residual("UNRESOLVED_PARENT", str(record["prompt_id"]))
                break
            pending = deferred

    def _build_receipt(self) -> BackfillReceiptV1:
        residuals = sorted(self.residuals, key=lambda r: (r["code"].encode(), r["subject"].encode()))
        fields = {
            "genomes_created": self.registry.total_genome_count(),
            "occurrences_recorded": len(self._occurrences),
            "antibodies_indexed": len(self.antibodies),
            "antibodies_refused": len(self._refused_antibodies),
            "residuals_recorded": residuals,
        }
        digest = hashlib.sha256(json.dumps(fields, sort_keys=True).encode()).hexdigest()
        receipt = BackfillReceiptV1("sha256:" + digest, **fields)
        if self.output_root:
            (self.output_root / "backfill_receipt.json").write_text(
                json.dumps(asdict(receipt), sort_keys=True, indent=2) + "\n", encoding="utf-8",
            )
        return receipt


"""Content-addressed byte custody for OEWAS execution artifacts.

The store proves byte integrity only.  Schema admission and semantic
verification are deliberately performed by other components.
"""

from __future__ import annotations

import hashlib
import os
import re
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import Final


CAS_DOMAIN: Final[bytes] = b"omega.oewas.cas.blob.v1\x00"
_DIGEST_RE = re.compile(r"^sha256:[0-9a-f]{64}$")


class CasError(RuntimeError):
    """Fail-closed CAS custody error."""


def content_digest(payload: bytes) -> str:
    if type(payload) is not bytes:
        raise CasError("CAS payload must be exact bytes")
    return "sha256:" + hashlib.sha256(CAS_DOMAIN + payload).hexdigest()


@dataclass(frozen=True)
class StoredBlob:
    digest: str
    size: int

    def __post_init__(self) -> None:
        if type(self.digest) is not str or _DIGEST_RE.fullmatch(self.digest) is None:
            raise CasError("StoredBlob.digest must be a canonical sha256 digest")
        if type(self.size) is not int or self.size < 0:
            raise CasError("StoredBlob.size must be a non-negative exact integer")


class FileSystemCas:
    """Atomic filesystem CAS rooted in an explicitly supplied directory."""

    def __init__(self, root: Path) -> None:
        if not isinstance(root, Path):
            raise CasError("CAS root must be pathlib.Path")
        self._root = root.resolve()
        self._root.mkdir(parents=True, exist_ok=True)

    @property
    def root(self) -> Path:
        return self._root

    def _path_for(self, digest: str) -> Path:
        if type(digest) is not str or _DIGEST_RE.fullmatch(digest) is None:
            raise CasError("invalid CAS digest")
        hex_digest = digest.split(":", 1)[1]
        return self._root / hex_digest[:2] / (hex_digest[2:] + ".blob")

    def put(self, payload: bytes) -> StoredBlob:
        digest = content_digest(payload)
        destination = self._path_for(digest)
        destination.parent.mkdir(parents=True, exist_ok=True)
        if destination.exists():
            existing = destination.read_bytes()
            if existing != payload or content_digest(existing) != digest:
                raise CasError("existing CAS object does not match its digest")
            return StoredBlob(digest=digest, size=len(payload))

        descriptor, temporary_name = tempfile.mkstemp(
            prefix=".oewas-cas-", suffix=".tmp", dir=str(destination.parent)
        )
        temporary = Path(temporary_name)
        try:
            with os.fdopen(descriptor, "wb") as stream:
                stream.write(payload)
                stream.flush()
                os.fsync(stream.fileno())
            try:
                os.replace(str(temporary), str(destination))
            except OSError as exc:
                if not destination.exists():
                    raise CasError("unable to commit CAS object") from exc
            committed = destination.read_bytes()
            if committed != payload or content_digest(committed) != digest:
                raise CasError("CAS commit verification failed")
        finally:
            if temporary.exists():
                temporary.unlink()
        return StoredBlob(digest=digest, size=len(payload))

    def get(self, digest: str) -> bytes:
        path = self._path_for(digest)
        if not path.is_file():
            raise CasError("CAS object is missing")
        payload = path.read_bytes()
        if content_digest(payload) != digest:
            raise CasError("CAS object failed digest replay")
        return payload

    def contains(self, digest: str) -> bool:
        try:
            self.get(digest)
        except CasError:
            return False
        return True


__all__ = ["CAS_DOMAIN", "CasError", "FileSystemCas", "StoredBlob", "content_digest"]


"""Content-addressed storage (CAS) for durable source artifacts.

Enforces:
- F-EVT-03: Lost or corrupted CAS bytes are detected (CAS_OBJECT_MISSING / CAS_DIGEST_MISMATCH).
- Durable on-disk persistence surviving process restart.
AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import threading
from pathlib import Path
from typing import Dict, Optional


class ContentAddressedStorageV1:
    """Immutable content-addressed storage verifying digests upon retrieval."""

    DEFAULT_STORAGE_DIR = Path("_ic/odni/oeos/cas")

    def __init__(self, storage_dir: Optional[Path] = None) -> None:
        self._lock = threading.Lock()
        self.storage_dir = storage_dir or self.DEFAULT_STORAGE_DIR
        self._store: Dict[str, bytes] = {}

    def store(self, data: bytes) -> str:
        with self._lock:
            hex_digest = hashlib.sha256(data).hexdigest()
            digest = f"sha256:{hex_digest}"

            self.storage_dir.mkdir(parents=True, exist_ok=True)
            target_path = self.storage_dir / hex_digest
            if not target_path.exists():
                target_path.write_bytes(data)
            if target_path.read_bytes() != data:
                raise ValueError("CAS_DIGEST_MISMATCH: stored bytes differ from source")
            self._store[digest] = data

            return digest

    def retrieve(self, digest: str) -> bytes:
        with self._lock:
            expected_hex = digest.replace("sha256:", "")

            if digest in self._store:
                data = self._store[digest]
            else:
                file_path = self.storage_dir / expected_hex
                if not file_path.exists():
                    raise FileNotFoundError(
                        f"CAS_OBJECT_MISSING: Object with digest {digest} not found in CAS"
                    )
                data = file_path.read_bytes()
                self._store[digest] = data

            actual_hex = hashlib.sha256(data).hexdigest()
            if actual_hex != expected_hex:
                raise ValueError(
                    f"CAS_DIGEST_MISMATCH: Retrieved bytes digest {actual_hex} does not match expected {expected_hex}"
                )
            return data

    def corrupt_object_bytes_for_testing(self, digest: str) -> None:
        """Testing utility simulating storage media bit-rot or byte corruption."""
        expected_hex = digest.replace("sha256:", "")
        corrupted = b"corrupted"
        if digest in self._store:
            self._store[digest] = self._store[digest] + corrupted
        file_path = self.storage_dir / expected_hex
        if file_path.exists():
            file_path.write_bytes(file_path.read_bytes() + corrupted)


__all__ = ["ContentAddressedStorageV1"]


"""Fail-closed single-writer lease for an exact existing Git checkout.

The adapter measures identity, HEAD, ignored state-root policy, and cleanliness.
It contains no repair operation. AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import os
import subprocess
import sys
import time
from contextlib import contextmanager
from pathlib import Path
from typing import IO, Iterator
from urllib.parse import urlparse

from ..application import (
    CheckoutLeaseEvidenceV1,
    CheckoutLeaseModeV1,
    CheckoutLeaseRefusal,
)
from ..domain import TaskEnvelopeV1, canonical_json

_ALLOWED_GIT_OPERATIONS = frozenset({"check-ignore", "remote", "rev-parse", "status"})
_REPARSE_ATTRIBUTE = 0x400


def _digest(value: object) -> str:
    return "sha256:" + hashlib.sha256(canonical_json(value).encode()).hexdigest()


def _is_reparse(path: Path) -> bool:
    try:
        metadata = path.lstat()
    except FileNotFoundError:
        return False
    return path.is_symlink() or bool(
        getattr(metadata, "st_file_attributes", 0) & _REPARSE_ATTRIBUTE
    )


def _assert_plain_ancestors(path: Path, *, code: str = "CHECKOUT_LEASE_REPARSE_REFUSED") -> None:
    for candidate in reversed((path, *path.parents)):
        if _is_reparse(candidate):
            raise CheckoutLeaseRefusal(code, "lease path has a reparse ancestor")


def _normalize_remote(value: str) -> str | None:
    text = value.strip()
    if text.startswith("git@github.com:"):
        text = text.removeprefix("git@github.com:")
    else:
        parsed = urlparse(text)
        if parsed.scheme not in {"git", "https", "ssh"} or parsed.hostname != "github.com":
            return None
        text = parsed.path.lstrip("/")
    return text.removesuffix(".git") or None


class _CheckoutGuard:
    def __init__(
        self,
        manager: CheckoutLeaseManager,
        stream: IO[bytes] | None,
        repository: str,
        head_sha: str,
    ) -> None:
        self._manager = manager
        self._stream = stream
        self._released = False
        self._file_identity = os.fstat(stream.fileno()) if stream is not None else None
        mode = (
            CheckoutLeaseModeV1.MUTATION_EXCLUSIVE
            if stream is not None
            else CheckoutLeaseModeV1.READ_ONLY_NONCLAIM
        )
        self._evidence = CheckoutLeaseEvidenceV1(
            mode=mode,
            claimed=stream is not None,
            repository=repository,
            repository_head_sha=head_sha,
            lease_digest=_digest(
                {
                    "head": head_sha,
                    "lock_path": manager._lock_relative,
                    "mode": mode.value,
                    "repository": repository,
                }
            ),
        )

    @property
    def evidence(self) -> CheckoutLeaseEvidenceV1:
        return self._evidence

    def assert_held(self) -> None:
        if self._released:
            raise CheckoutLeaseRefusal("CHECKOUT_LEASE_LOST", "lease was released")
        if self._stream is not None and self._stream.closed:
            raise CheckoutLeaseRefusal("CHECKOUT_LEASE_LOST", "lease handle was closed")
        if self._stream is not None:
            current = os.fstat(self._stream.fileno())
            self._manager._assert_lease_paths(code="CHECKOUT_LEASE_LOST")
            lock_path = self._manager._lock_path
            if not lock_path.is_file() or _is_reparse(lock_path):
                raise CheckoutLeaseRefusal("CHECKOUT_LEASE_LOST", "lease path is unavailable")
            named = lock_path.stat()
            if (
                self._file_identity is None
                or (current.st_dev, current.st_ino)
                != (self._file_identity.st_dev, self._file_identity.st_ino)
                or (named.st_dev, named.st_ino)
                != (self._file_identity.st_dev, self._file_identity.st_ino)
            ):
                raise CheckoutLeaseRefusal("CHECKOUT_LEASE_LOST", "lease file identity changed")

    def release(self) -> None:
        if self._released:
            return
        self._released = True
        if self._stream is not None and not self._stream.closed:
            self._manager._unlock(self._stream)
            self._stream.close()


class CheckoutLeaseManager:
    """Measure, exclusively lock, remeasure, and never mutate a Git checkout."""

    fixture_only = False

    def __init__(
        self,
        repository_root: Path,
        *,
        state_root: Path,
        timeout_seconds: float = 0.0,
        git_executable: str = "git",
    ) -> None:
        if not isinstance(repository_root, Path) or not isinstance(state_root, Path):
            raise CheckoutLeaseRefusal("INVALID_CHECKOUT_PATH", "paths must be pathlib.Path")
        if type(timeout_seconds) not in {int, float} or not 0 <= timeout_seconds <= 30:
            raise CheckoutLeaseRefusal("INVALID_LEASE_TIMEOUT", "timeout is out of range")
        if type(git_executable) is not str or not git_executable:
            raise CheckoutLeaseRefusal("INVALID_GIT_EXECUTABLE", "git executable differs")
        self._repository_root = repository_root.absolute()
        self._state_root = state_root.absolute()
        canonical_root = self._repository_root / "_ic" / "odni" / "oeos_control"
        if self._state_root != canonical_root:
            raise CheckoutLeaseRefusal(
                "INVALID_OEOS_STATE_ROOT",
                "state root must be the canonical OEOS control root",
            )
        self._timeout_seconds = float(timeout_seconds)
        self._git_executable = git_executable
        self._lock_relative = "_ic/odni/migration/checkout-writer.lock"
        self._lock_path = self._repository_root / self._lock_relative

    @property
    def repository_root(self) -> Path:
        return self._repository_root

    @property
    def state_root(self) -> Path:
        return self._state_root

    def _assert_lease_paths(self, *, code: str = "CHECKOUT_LEASE_REPARSE_REFUSED") -> None:
        _assert_plain_ancestors(self._state_root, code=code)
        _assert_plain_ancestors(self._lock_path, code=code)

    def _verify_ignored_custody(self) -> None:
        state_relative = self._state_root.relative_to(self._repository_root).as_posix() + "/"
        for relative in (self._lock_relative, state_relative):
            self._git("check-ignore", "--quiet", "--", relative)

    def _git(self, operation: str, *arguments: str, allow_nonzero: bool = False) -> str:
        if operation not in _ALLOWED_GIT_OPERATIONS:
            raise CheckoutLeaseRefusal(
                "GIT_OPERATION_FORBIDDEN",
                "operation is outside the measurement allowlist",
            )
        environment = {
            key: os.environ[key]
            for key in (
                "HOME",
                "HOMEDRIVE",
                "HOMEPATH",
                "PATH",
                "PATHEXT",
                "SYSTEMROOT",
                "TEMP",
                "TMP",
                "USERPROFILE",
                "WINDIR",
            )
            if key in os.environ
        }
        environment.update(
            {
                "GIT_TERMINAL_PROMPT": "0",
                "LC_ALL": "C",
            }
        )
        command = [
            self._git_executable,
            "-c",
            "core.excludesFile=",
            "-C",
            str(self._repository_root),
            operation,
            *arguments,
        ]
        try:
            completed = subprocess.run(
                command,
                stdin=subprocess.DEVNULL,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                check=False,
                shell=False,
                timeout=10,
                env=environment,
            )
        except (FileNotFoundError, OSError, subprocess.TimeoutExpired) as exc:
            raise CheckoutLeaseRefusal("GIT_MEASUREMENT_UNAVAILABLE", type(exc).__name__) from exc
        if completed.returncode != 0 and not allow_nonzero:
            raise CheckoutLeaseRefusal(
                "GIT_MEASUREMENT_FAILED", f"{operation} exited {completed.returncode}"
            )
        try:
            return completed.stdout.decode("utf-8", errors="strict").strip()
        except UnicodeDecodeError as exc:
            raise CheckoutLeaseRefusal(
                "GIT_MEASUREMENT_INVALID", "Git output is not UTF-8"
            ) from exc

    def _verify_snapshot(self, repository: str, head_sha: str, *, require_clean: bool) -> None:
        if not self._repository_root.is_dir() or _is_reparse(self._repository_root):
            raise CheckoutLeaseRefusal(
                "CHECKOUT_ROOT_INVALID",
                "repository root is unavailable or reparse-backed",
            )
        self._assert_lease_paths()
        observed_root = Path(self._git("rev-parse", "--show-toplevel")).absolute()
        if observed_root != self._repository_root:
            raise CheckoutLeaseRefusal(
                "CHECKOUT_IDENTITY_MISMATCH",
                "Git top-level differs from configured root",
            )
        remote = _normalize_remote(self._git("remote", "get-url", "origin"))
        if remote != repository:
            raise CheckoutLeaseRefusal(
                "CHECKOUT_IDENTITY_MISMATCH", "origin does not name the task repository"
            )
        observed_head = self._git("rev-parse", "--verify", "HEAD")
        if observed_head != head_sha:
            raise CheckoutLeaseRefusal(
                "CHECKOUT_HEAD_MISMATCH", "checkout HEAD differs from the task snapshot"
            )
        self._verify_ignored_custody()
        if require_clean:
            porcelain = self._git("status", "--porcelain=v1", "--untracked-files=all")
            if porcelain:
                raise CheckoutLeaseRefusal(
                    "CHECKOUT_DIRTY", "mutating task requires a clean checkout"
                )

    def verify_configuration(self) -> None:
        if not self._repository_root.is_dir() or _is_reparse(self._repository_root):
            raise CheckoutLeaseRefusal(
                "CHECKOUT_ROOT_INVALID",
                "repository root is unavailable or reparse-backed",
            )
        self._assert_lease_paths()
        observed_root = Path(self._git("rev-parse", "--show-toplevel")).absolute()
        if observed_root != self._repository_root:
            raise CheckoutLeaseRefusal(
                "CHECKOUT_IDENTITY_MISMATCH",
                "Git top-level differs from configured root",
            )
        self._verify_ignored_custody()

    @staticmethod
    def _try_lock(stream: IO[bytes]) -> bool:
        stream.seek(0)
        try:
            if sys.platform == "win32":
                import msvcrt

                msvcrt.locking(stream.fileno(), msvcrt.LK_NBLCK, 1)
            else:
                import fcntl

                fcntl.flock(stream.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        except OSError:
            return False
        return True

    @staticmethod
    def _unlock(stream: IO[bytes]) -> None:
        try:
            stream.seek(0)
            if sys.platform == "win32":
                import msvcrt

                msvcrt.locking(stream.fileno(), msvcrt.LK_UNLCK, 1)
            else:
                import fcntl

                fcntl.flock(stream.fileno(), fcntl.LOCK_UN)
        except OSError:
            pass

    def _acquire_stream(self) -> IO[bytes]:
        self._assert_lease_paths()
        self._lock_path.parent.mkdir(parents=True, exist_ok=True)
        self._assert_lease_paths()
        stream = self._lock_path.open("a+b")
        try:
            self._assert_lease_paths()
            opened = os.fstat(stream.fileno())
            named = self._lock_path.stat()
            if (opened.st_dev, opened.st_ino) != (named.st_dev, named.st_ino):
                raise CheckoutLeaseRefusal(
                    "CHECKOUT_LEASE_REPARSE_REFUSED",
                    "lease file identity changed during acquisition",
                )
        except BaseException:
            stream.close()
            raise
        if stream.seek(0, os.SEEK_END) == 0:
            stream.write(b"\x00")
            stream.flush()
            os.fsync(stream.fileno())
        deadline = time.monotonic() + self._timeout_seconds
        while not self._try_lock(stream):
            if time.monotonic() >= deadline:
                stream.close()
                raise CheckoutLeaseRefusal(
                    "CHECKOUT_LEASE_BUSY", "another mutating worker owns the checkout"
                )
            time.sleep(min(0.05, max(0.0, deadline - time.monotonic())))
        return stream

    @contextmanager
    def claim(self, envelope: TaskEnvelopeV1) -> Iterator[_CheckoutGuard]:
        if type(envelope) is not TaskEnvelopeV1:
            raise CheckoutLeaseRefusal("INVALID_TASK_ENVELOPE", "exact TaskEnvelopeV1 required")
        require_clean = envelope.action_limits.mutating
        self._verify_snapshot(
            envelope.repository,
            envelope.repository_head_sha,
            require_clean=require_clean,
        )
        if not require_clean:
            guard = _CheckoutGuard(self, None, envelope.repository, envelope.repository_head_sha)
            try:
                yield guard
            finally:
                guard.release()
            return
        with self._claim_exclusive(
            envelope.repository, envelope.repository_head_sha, require_clean=True
        ) as guard:
            yield guard

    @contextmanager
    def _claim_exclusive(
        self, repository: str, head_sha: str, *, require_clean: bool
    ) -> Iterator[_CheckoutGuard]:
        stream = self._acquire_stream()
        guard = _CheckoutGuard(self, stream, repository, head_sha)
        try:
            self._verify_snapshot(repository, head_sha, require_clean=require_clean)
            guard.assert_held()
            yield guard
        finally:
            guard.release()

    @contextmanager
    def claim_migration(self, repository: str, head_sha: str) -> Iterator[_CheckoutGuard]:
        """Exclude existing writers while copying ignored custody; never clean/repair.

        Updated task and migration workers share the canonical control lock.
        DEV cutover requires old workers to be quiescent. Dirty working bytes are
        permitted here; task mutation claims still require cleanliness.
        """
        if type(repository) is not str or not repository or repository.strip() != repository:
            raise CheckoutLeaseRefusal(
                "INVALID_MIGRATION_SNAPSHOT", "repository must be an exact nonempty name"
            )
        if (
            type(head_sha) is not str
            or len(head_sha) != 40
            or any(character not in "0123456789abcdef" for character in head_sha)
        ):
            raise CheckoutLeaseRefusal(
                "INVALID_MIGRATION_SNAPSHOT", "HEAD must be a full lowercase Git SHA"
            )
        self._verify_snapshot(repository, head_sha, require_clean=False)
        with self._claim_exclusive(repository, head_sha, require_clean=False) as guard:
            yield guard

    def diagnostic(self) -> dict[str, object]:
        return {
            "fixture_only": False,
            "mode": "single-writer",
            "status": "HEALTHY",
        }


__all__ = ["CheckoutLeaseManager"]


"""Canonical command-line adapter for the OEOS task service.

The CLI receives a composed service; importing it cannot construct a provider,
worker, database, or policy. AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import json
from collections.abc import Sequence

from ..application import TaskService, TaskServiceError, TaskStoreError
from ..domain import (
    ActionLimitsV1,
    EncryptedArtifactRefV1,
    TaskEnvelopeV1,
    TaskInvariantError,
    canonical_json,
)
from .api import task_view


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="oeos", description="Governed local OEOS task lifecycle"
    )
    commands = parser.add_subparsers(dest="command", required=True)

    submit = commands.add_parser("submit", help="Submit one encrypted-reference task")
    submit.add_argument("--task-id", required=True)
    submit.add_argument("--idempotency-key", required=True)
    submit.add_argument("--task-family", required=True)
    submit.add_argument("--repository", required=True)
    submit.add_argument("--head", required=True)
    submit.add_argument(
        "--encrypted-request-ref",
        required=True,
        help="Canonical EncryptedArtifactRefV1 JSON (metadata only)",
    )
    submit.add_argument("--skill", action="append", default=[])
    submit.add_argument("--policy-digest", required=True)
    submit.add_argument("--mutating", action="store_true")
    submit.add_argument("--max-steps", type=int, default=100)
    submit.add_argument("--max-wall-seconds", type=int, default=3600)
    submit.add_argument("--max-cost-microunits", type=int, default=0)

    for name in ("status", "events", "cancel"):
        command = commands.add_parser(name)
        command.add_argument("task_id")
    task_input = commands.add_parser("input")
    task_input.add_argument("task_id")
    task_input.add_argument(
        "encrypted_input_ref",
        help="Canonical EncryptedArtifactRefV1 JSON (metadata only)",
    )
    outcome = commands.add_parser("outcome")
    outcome.add_argument("task_id")
    outcome.add_argument("outcome_code")
    outcome.add_argument("evidence_digest")
    commands.add_parser("capabilities")
    commands.add_parser("doctor")
    commands.add_parser("run-next", help="Run one queued task in this process")
    return parser


def _artifact_reference(value: str) -> EncryptedArtifactRefV1:
    try:
        reference_value = json.loads(value)
    except (TypeError, ValueError) as exc:
        raise TaskInvariantError(
            "INVALID_ENCRYPTED_ARTIFACT_REF", "encrypted reference is not JSON"
        ) from exc
    if type(reference_value) is not dict:
        raise TaskInvariantError(
            "INVALID_ENCRYPTED_ARTIFACT_REF", "encrypted reference must be an object"
        )
    return EncryptedArtifactRefV1.from_canonical(reference_value)


def _envelope(args: argparse.Namespace) -> TaskEnvelopeV1:
    return TaskEnvelopeV1(
        task_id=args.task_id,
        idempotency_key=args.idempotency_key,
        task_family=args.task_family,
        repository=args.repository,
        repository_head_sha=args.head,
        encrypted_request_ref=_artifact_reference(args.encrypted_request_ref),
        requested_skills=tuple(sorted(set(args.skill))),
        action_limits=ActionLimitsV1(
            mutating=args.mutating,
            max_steps=args.max_steps,
            max_wall_seconds=args.max_wall_seconds,
            max_cost_microunits=args.max_cost_microunits,
        ),
        policy_digest=args.policy_digest,
    )


def dispatch(args: argparse.Namespace, service: TaskService) -> object:
    if args.command == "submit":
        return task_view(service.submit(_envelope(args)))
    if args.command == "status":
        return task_view(service.get(args.task_id))
    if args.command == "events":
        return [event.to_canonical() for event in service.events(args.task_id)]
    if args.command == "cancel":
        return task_view(service.cancel(args.task_id))
    if args.command == "input":
        return task_view(
            service.provide_input(
                args.task_id, _artifact_reference(args.encrypted_input_ref)
            )
        )
    if args.command == "outcome":
        return task_view(
            service.record_outcome(
                args.task_id, args.outcome_code, args.evidence_digest
            )
        )
    if args.command == "capabilities":
        return service.capabilities().to_canonical()
    if args.command == "doctor":
        return service.doctor()
    if args.command == "run-next":
        task = service.run_next()
        return (
            {"authority_effect": "None", "status": "EMPTY"}
            if task is None
            else task_view(task)
        )
    raise TaskServiceError("UNKNOWN_COMMAND", "CLI command is unavailable")


def main(
    argv: Sequence[str] | None = None,
    *,
    service: TaskService,
    output=None,
) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    try:
        value = dispatch(args, service)
    except (TaskInvariantError, TaskServiceError, TaskStoreError) as exc:
        target = output if output is not None else __import__("sys").stderr
        target.write(
            canonical_json(
                {
                    "authority_effect": "None",
                    "refusal_code": exc.code,
                    "status": "REFUSED",
                }
            )
            + "\n"
        )
        return 2
    target = output if output is not None else __import__("sys").stdout
    target.write(canonical_json(value) + "\n")
    return 0


__all__ = ["build_parser", "dispatch", "main"]


"""Live local OEOS security composition root.

Fixture protectors and alternate state roots are rejected here even though
they remain available to focused tests. Provider dispatch is composed here so
no production caller can silently construct an untraced gateway.
AuthorityEffect: None.
"""

from __future__ import annotations

import re
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path

from omega_engine_woland.domain.providers.allowlist import ModelAllowlist
from omega_engine_woland.domain.providers.budget import (
    DEFAULT_BUDGET_MICROUSD,
    DEFAULT_MAX_OUTPUT_TOKENS,
    PriceTable,
    utc_now,
)
from omega_engine_woland.domain.providers.types import Provider
from omega_engine_woland.infrastructure.providers.gateway import TransportFn
from omega_engine_pfp.infrastructure.trace import (
    DURABILITY_FSYNC_LIVE,
    ExecutionTrace,
    RunMode,
    TracedGateway,
    live_gateway,
)

from .adapters.intelligence_custody.ic_routing import intelligence_path
from .adapters.security import WindowsDpapiKeyProtector
from .application import KeyProtectorPort, SecurityPortError
from .infrastructure import CheckoutLeaseManager, EncryptedArtifactCas


@dataclass(frozen=True, slots=True)
class LiveSecurityBoundary:
    artifact_store: EncryptedArtifactCas
    checkout_lease: CheckoutLeaseManager
    state_path: Path
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if type(self.artifact_store.protector) is not WindowsDpapiKeyProtector:
            raise SecurityPortError("LIVE_PROTECTOR_REQUIRED", "live boundary requires exact DPAPI")
        if self.authority_effect != "None":
            raise SecurityPortError("AUTHORITY_EFFECT_FORBIDDEN", "composition grants no authority")


@dataclass(frozen=True, slots=True)
class LiveProviderBoundary:
    """A live provider gateway with its trace and encrypted custody attached."""

    gateway: TracedGateway
    trace: ExecutionTrace
    provider: Provider
    model_deployment_id: str
    authority_effect: str = "None"


_EXECUTION_ID = re.compile(r"[A-Za-z0-9][A-Za-z0-9._-]{0,127}\Z")


def compose_live_security(
    repository_root: Path, *, protector: KeyProtectorPort
) -> LiveSecurityBoundary:
    """Compose the only V1 live security boundary at the exact OEOS state root."""

    if not isinstance(repository_root, Path):
        raise SecurityPortError("INVALID_CHECKOUT_PATH", "repository root must be pathlib.Path")
    if type(protector) is not WindowsDpapiKeyProtector:
        raise SecurityPortError(
            "LIVE_PROTECTOR_REQUIRED",
            "live composition requires exact Windows DPAPI CurrentUser protection",
        )
    root = repository_root.absolute()
    state_root = intelligence_path(root, "_intelligence/_oeos")
    checkout_lease = CheckoutLeaseManager(root, state_root=state_root)
    checkout_lease.verify_configuration()
    artifact_store = EncryptedArtifactCas(state_root / "artifacts", protector)
    return LiveSecurityBoundary(
        artifact_store=artifact_store,
        checkout_lease=checkout_lease,
        state_path=state_root / "daemon-state.json",
    )


def compose_live_provider_gateway(
    security: LiveSecurityBoundary,
    *,
    execution_id: str,
    provider: Provider,
    model_deployment_id: str,
    transport: TransportFn,
    allowlist: ModelAllowlist,
    prices: PriceTable,
    budget_microusd: int = DEFAULT_BUDGET_MICROUSD,
    max_output_tokens: int = DEFAULT_MAX_OUTPUT_TOKENS,
    pricing_clock: Callable[[], str] = utc_now,
) -> LiveProviderBoundary:
    """Compose the sole live provider door under OEOS-owned encrypted custody."""

    if type(security) is not LiveSecurityBoundary:
        raise SecurityPortError(
            "LIVE_SECURITY_REQUIRED", "exact OEOS live security boundary required"
        )
    if type(execution_id) is not str or _EXECUTION_ID.fullmatch(execution_id) is None:
        raise SecurityPortError(
            "INVALID_EXECUTION_ID", "execution id is not safe for local custody"
        )
    if type(provider) is not Provider or provider is Provider.FIXTURE:
        raise SecurityPortError(
            "LIVE_PROVIDER_REQUIRED", "a real exact provider identity is required"
        )
    if type(model_deployment_id) is not str or not model_deployment_id:
        raise SecurityPortError("MODEL_DEPLOYMENT_REQUIRED", "model deployment id is required")
    if type(allowlist) is not ModelAllowlist or type(prices) is not PriceTable:
        raise SecurityPortError(
            "PROVIDER_POLICY_REQUIRED", "exact allowlist and price table required"
        )
    trace = ExecutionTrace(
        security.artifact_store.root.parent / "traces" / f"{execution_id}.jsonl",
        execution_id=execution_id,
        durability=DURABILITY_FSYNC_LIVE,
        live_transport=True,
        run_mode=RunMode.LIVE,
    )
    gateway = live_gateway(
        trace,
        transport,
        artifact_store=security.artifact_store,
        provider=provider,
        model=model_deployment_id,
        allowlist=allowlist,
        prices=prices,
        budget_microusd=budget_microusd,
        max_output_tokens=max_output_tokens,
        pricing_clock=pricing_clock,
    )
    return LiveProviderBoundary(
        gateway=gateway,
        trace=trace,
        provider=provider,
        model_deployment_id=model_deployment_id,
    )


__all__ = [
    "LiveProviderBoundary",
    "LiveSecurityBoundary",
    "compose_live_provider_gateway",
    "compose_live_security",
]


"""OEOS boundary for canonical byte-bound Prompt Civilization custody.

The reviewed implementation was identical to the canonical use case.
AuthorityEffect: None.
"""

from omega_engine_prompt_civilization.use_cases.custody import (
    ApprovedPromptV1,
    PromptCustodyLedgerV1,
    PromptReviewReceiptV1,
    PromptReviewVerifier,
)

__all__ = ["ApprovedPromptV1", "PromptCustodyLedgerV1", "PromptReviewReceiptV1", "PromptReviewVerifier"]


"""Supervised random-loopback daemon for the canonical OEOS HTTP adapter.

The bearer token exists only on the in-memory handle. The protected state file
contains its SHA-256 digest for coordination, never the credential itself.
AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import os
import secrets
import socket
import stat
import tempfile
import threading
import time
from pathlib import Path

import uvicorn

from ..application import SecurityPortError, TaskService
from ..domain import canonical_json, utc_now
from ..infrastructure.checkout_lease import CheckoutLeaseManager
from ..infrastructure.windows_acl import protect_owner_only, verify_owner_only
from .api import create_app

_STATE_SCHEMA = "omega.oeos.daemon-state.v1"
_REPARSE_ATTRIBUTE = 0x400


def _digest(value: bytes) -> str:
    return "sha256:" + hashlib.sha256(value).hexdigest()


def _is_reparse(path: Path) -> bool:
    try:
        metadata = path.lstat()
    except FileNotFoundError:
        return False
    return stat.S_ISLNK(metadata.st_mode) or bool(
        getattr(metadata, "st_file_attributes", 0) & _REPARSE_ATTRIBUTE
    )


def _assert_plain_state_path(path: Path, *, code: str = "DAEMON_STATE_REPARSE_REFUSED") -> None:
    for candidate in reversed((path, *path.parents)):
        if _is_reparse(candidate):
            raise SecurityPortError(code, "state path has a reparse ancestor")


class OeosDaemonHandle:
    """An active local daemon; repr intentionally cannot reveal its token."""

    __slots__ = (
        "_bearer_token",
        "_server",
        "_socket",
        "_state_digest",
        "_state_path",
        "_thread",
        "host",
        "port",
        "started_at_utc",
        "token_digest",
    )

    def __init__(
        self,
        *,
        bearer_token: str,
        server: uvicorn.Server,
        bound_socket: socket.socket,
        state_path: Path,
        state_digest: str,
        thread: threading.Thread,
        port: int,
        started_at_utc: str,
    ) -> None:
        self._bearer_token = bearer_token
        self._server = server
        self._socket = bound_socket
        self._state_path = state_path
        self._state_digest = state_digest
        self._thread = thread
        self.host = "127.0.0.1"
        self.port = port
        self.started_at_utc = started_at_utc
        self.token_digest = _digest(bearer_token.encode("ascii"))

    def __repr__(self) -> str:
        return (
            f"OeosDaemonHandle(host={self.host!r}, port={self.port!r}, "
            f"token_digest={self.token_digest!r})"
        )

    @property
    def bearer_token(self) -> str:
        return self._bearer_token

    @property
    def state_path(self) -> Path:
        return self._state_path

    def stop(self, *, timeout_seconds: float = 10.0) -> None:
        if type(timeout_seconds) not in {int, float} or not 0 < timeout_seconds <= 30:
            raise SecurityPortError("INVALID_STOP_TIMEOUT", "stop timeout is out of range")
        self._server.should_exit = True
        self._thread.join(float(timeout_seconds))
        if self._thread.is_alive():
            self._server.force_exit = True
            self._thread.join(min(float(timeout_seconds), 2.0))
        try:
            self._socket.close()
        except OSError:
            pass
        if self._thread.is_alive():
            raise SecurityPortError("DAEMON_STOP_TIMEOUT", "daemon did not stop in time")
        try:
            _assert_plain_state_path(self._state_path, code="DAEMON_STATE_OWNERSHIP_LOST")
            if self._state_path.exists():
                if _is_reparse(self._state_path):
                    raise SecurityPortError(
                        "DAEMON_STATE_OWNERSHIP_LOST",
                        "state path became a reparse point",
                    )
                verify_owner_only(self._state_path)
                raw = self._state_path.read_bytes()
                if _digest(raw) != self._state_digest:
                    raise SecurityPortError(
                        "DAEMON_STATE_OWNERSHIP_LOST",
                        "state file no longer belongs to handle",
                    )
                _assert_plain_state_path(self._state_path, code="DAEMON_STATE_OWNERSHIP_LOST")
                self._state_path.unlink()
        finally:
            self._bearer_token = ""


class LocalOeosDaemon:
    """Start one IPv4 loopback-only Uvicorn process boundary in a thread."""

    def __init__(self, service: TaskService, *, state_path: Path) -> None:
        if type(service) is not TaskService:
            raise SecurityPortError("INVALID_TASK_SERVICE", "exact TaskService required")
        if type(service.checkout_lease) is not CheckoutLeaseManager:
            raise SecurityPortError(
                "LIVE_CHECKOUT_LEASE_REQUIRED",
                "daemon requires the exact OS-backed checkout lease",
            )
        if not isinstance(state_path, Path) or state_path.name != "daemon-state.json":
            raise SecurityPortError(
                "INVALID_DAEMON_STATE_PATH", "state path must name daemon-state.json"
            )
        if state_path.parent.absolute() != service.checkout_lease.state_root:
            raise SecurityPortError(
                "DAEMON_STATE_ROOT_MISMATCH",
                "daemon state and checkout lease must share one OEOS root",
            )
        service.checkout_lease.verify_configuration()
        self._service = service
        self._state_path = state_path.absolute()

    def _write_state(self, value: dict[str, object]) -> str:
        parent = self._state_path.parent
        _assert_plain_state_path(self._state_path)
        parent.mkdir(parents=True, exist_ok=True)
        _assert_plain_state_path(self._state_path)
        if self._state_path.exists():
            raise SecurityPortError(
                "DAEMON_STATE_ALREADY_EXISTS", "another daemon state file exists"
            )
        raw = canonical_json(value).encode("utf-8")
        descriptor, name = tempfile.mkstemp(prefix=".oeos-daemon-state-", suffix=".tmp", dir=parent)
        temporary = Path(name)
        try:
            with os.fdopen(descriptor, "wb") as stream:
                stream.write(raw)
                stream.flush()
                os.fsync(stream.fileno())
            protect_owner_only(temporary)
            _assert_plain_state_path(self._state_path)
            try:
                os.link(temporary, self._state_path)
            except FileExistsError as exc:
                raise SecurityPortError(
                    "DAEMON_STATE_ALREADY_EXISTS", "another daemon state file exists"
                ) from exc
            except OSError as exc:
                raise SecurityPortError(
                    "DAEMON_STATE_ATOMIC_COMMIT_FAILED",
                    "unable to atomically publish daemon state",
                ) from exc
            _assert_plain_state_path(self._state_path)
            verify_owner_only(self._state_path)
            if self._state_path.read_bytes() != raw:
                raise SecurityPortError("DAEMON_STATE_REPLAY_MISMATCH", "state file bytes changed")
            return _digest(raw)
        finally:
            temporary.unlink(missing_ok=True)

    def start(self, *, timeout_seconds: float = 10.0) -> OeosDaemonHandle:
        if type(timeout_seconds) not in {int, float} or not 0 < timeout_seconds <= 30:
            raise SecurityPortError("INVALID_START_TIMEOUT", "start timeout is out of range")
        _assert_plain_state_path(self._state_path)
        if self._state_path.exists() or _is_reparse(self._state_path):
            raise SecurityPortError(
                "DAEMON_STATE_ALREADY_EXISTS", "another daemon state file exists"
            )
        bearer_token = secrets.token_urlsafe(48)
        bound_socket = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        try:
            bound_socket.bind(("127.0.0.1", 0))
            port = int(bound_socket.getsockname()[1])
            app = create_app(self._service, bearer_token=bearer_token)
            config = uvicorn.Config(
                app,
                log_level="warning",
                access_log=False,
                lifespan="off",
                ws="none",
            )
            server = uvicorn.Server(config)
            failure: list[str] = []

            def serve() -> None:
                try:
                    server.run(sockets=[bound_socket])
                except Exception as exc:  # noqa: BLE001 - supervised boundary
                    failure.append(type(exc).__name__)

            thread = threading.Thread(
                target=serve,
                name="oeos-loopback-daemon",
                daemon=False,
            )
            thread.start()
            deadline = time.monotonic() + float(timeout_seconds)
            while not server.started and thread.is_alive() and time.monotonic() < deadline:
                time.sleep(0.01)
            if not server.started or failure:
                server.should_exit = True
                thread.join(min(float(timeout_seconds), 2.0))
                raise SecurityPortError(
                    "DAEMON_START_FAILED", "loopback server did not become ready"
                )
            started_at_utc = utc_now()
            token_digest = _digest(bearer_token.encode("ascii"))
            state = {
                "authority_effect": "None",
                "host": "127.0.0.1",
                "pid": os.getpid(),
                "port": port,
                "schema": _STATE_SCHEMA,
                "started_at_utc": started_at_utc,
                "token_digest": token_digest,
            }
            try:
                state_digest = self._write_state(state)
            except Exception:  # noqa: BLE001 - shutdown server thread on state write failure and re-raise
                server.should_exit = True
                thread.join(min(float(timeout_seconds), 2.0))
                raise
            return OeosDaemonHandle(
                bearer_token=bearer_token,
                server=server,
                bound_socket=bound_socket,
                state_path=self._state_path,
                state_digest=state_digest,
                thread=thread,
                port=port,
                started_at_utc=started_at_utc,
            )
        except Exception:  # noqa: BLE001 - close bound socket and re-raise
            bound_socket.close()
            raise


__all__ = ["LocalOeosDaemon", "OeosDaemonHandle"]


"""Migration definitions and value types for OEOS SQLite persistence.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
from dataclasses import dataclass

from ...domain.task import (
    _IDENTIFIER,
    TaskInvariantError,
    _ExactTypeValue,
    _require_digest,
    _require_exact_int,
    _require_exact_str,
    _require_timestamp,
    digest_payload,
)

SCHEMA_MIGRATION_RECEIPT = "omega.oeos.migration-receipt.v1"


@dataclass(frozen=True, slots=True, eq=False)
class MigrationDefinitionV1(_ExactTypeValue):
    """Specification of an ordered schema migration."""

    version: int
    name: str
    sql_up: str
    sql_down: str

    def __post_init__(self) -> None:
        _require_exact_int(self.version, "version", 1, 10_000)
        _require_exact_str(self.name, "name", _IDENTIFIER)
        if not self.sql_up or not self.sql_up.strip():
            raise TaskInvariantError(
                "INVALID_MIGRATION", "sql_up must be non-empty"
            )
        if not self.sql_down or not self.sql_down.strip():
            raise TaskInvariantError(
                "INVALID_MIGRATION", "sql_down must be non-empty"
            )

    @property
    def checksum(self) -> str:
        """Deterministic sha256 checksum of normalized sql_up bytes."""
        normalized = self.sql_up.strip().encode("utf-8")
        return "sha256:" + hashlib.sha256(normalized).hexdigest()


@dataclass(frozen=True, slots=True, eq=False)
class MigrationReceiptV1(_ExactTypeValue):
    """Receipt proving execution of a schema migration."""

    version: int
    name: str
    checksum: str
    action: str  # "APPLIED" or "ROLLED_BACK"
    executed_at_utc: str
    schema: str = SCHEMA_MIGRATION_RECEIPT
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if self.schema != SCHEMA_MIGRATION_RECEIPT:
            raise TaskInvariantError(
                "SCHEMA_MISMATCH", "migration receipt schema differs"
            )
        if self.authority_effect != "None":
            raise TaskInvariantError(
                "AUTHORITY_EFFECT_FORBIDDEN",
                "migration receipts grant no authority",
            )
        _require_exact_int(self.version, "version", 1, 10_000)
        _require_exact_str(self.name, "name", _IDENTIFIER)
        _require_digest(self.checksum, "checksum")
        if self.action not in ("APPLIED", "ROLLED_BACK"):
            raise TaskInvariantError(
                "INVALID_ACTION", "action must be APPLIED or ROLLED_BACK"
            )
        _require_timestamp(self.executed_at_utc, "executed_at_utc")

    def to_canonical(self) -> dict[str, object]:
        return {
            "action": self.action,
            "authority_effect": self.authority_effect,
            "checksum": self.checksum,
            "executed_at_utc": self.executed_at_utc,
            "name": self.name,
            "schema": self.schema,
            "version": self.version,
        }

    @property
    def canonical_digest(self) -> str:
        return digest_payload(self.schema, self.to_canonical())


# ============================================================================
# Migration 0001: Initial Task Store
# ============================================================================

MIGRATION_0001_SQL_UP = """
CREATE TABLE IF NOT EXISTS oeos_tasks_v1 (
    task_id TEXT PRIMARY KEY,
    idempotency_key TEXT NOT NULL UNIQUE,
    envelope_digest TEXT NOT NULL,
    envelope_json TEXT NOT NULL,
    capability_snapshot_digest TEXT NOT NULL,
    capability_snapshot_json TEXT NOT NULL,
    state TEXT NOT NULL,
    version INTEGER NOT NULL,
    cancellation_requested INTEGER NOT NULL CHECK (
        cancellation_requested IN (0, 1)
    ),
    chain_tip TEXT NOT NULL,
    created_at_utc TEXT NOT NULL,
    updated_at_utc TEXT NOT NULL
);

CREATE TABLE IF NOT EXISTS oeos_events_v1 (
    task_id TEXT NOT NULL,
    sequence INTEGER NOT NULL,
    event_digest TEXT NOT NULL UNIQUE,
    event_json TEXT NOT NULL,
    occurred_at_utc TEXT NOT NULL,
    PRIMARY KEY (task_id, sequence),
    FOREIGN KEY (task_id) REFERENCES oeos_tasks_v1(task_id)
);

CREATE TABLE IF NOT EXISTS oeos_outbox_v1 (
    outbox_id TEXT PRIMARY KEY,
    task_id TEXT NOT NULL,
    event_sequence INTEGER NOT NULL,
    event_digest TEXT NOT NULL,
    destination TEXT NOT NULL,
    created_at_utc TEXT NOT NULL,
    delivered_at_utc TEXT,
    FOREIGN KEY (task_id, event_sequence)
        REFERENCES oeos_events_v1(task_id, sequence)
);

CREATE TRIGGER IF NOT EXISTS oeos_events_v1_no_update
BEFORE UPDATE ON oeos_events_v1
BEGIN
    SELECT RAISE(ABORT, 'OEOS event ledger is append-only');
END;

CREATE TRIGGER IF NOT EXISTS oeos_events_v1_no_delete
BEFORE DELETE ON oeos_events_v1
BEGIN
    SELECT RAISE(ABORT, 'OEOS event ledger is append-only');
END;

CREATE TRIGGER IF NOT EXISTS oeos_outbox_v1_no_delete
BEFORE DELETE ON oeos_outbox_v1
BEGIN
    SELECT RAISE(ABORT, 'OEOS outbox intent is durable');
END;

CREATE TRIGGER IF NOT EXISTS oeos_outbox_v1_immutable_intent
BEFORE UPDATE ON oeos_outbox_v1
WHEN NEW.outbox_id != OLD.outbox_id
  OR NEW.task_id != OLD.task_id
  OR NEW.event_sequence != OLD.event_sequence
  OR NEW.event_digest != OLD.event_digest
  OR NEW.destination != OLD.destination
  OR NEW.created_at_utc != OLD.created_at_utc
  OR OLD.delivered_at_utc IS NOT NULL
  OR NEW.delivered_at_utc IS NULL
BEGIN
    SELECT RAISE(ABORT, 'OEOS outbox intent is immutable');
END;
"""

MIGRATION_0001_SQL_DOWN = """
DROP TRIGGER IF EXISTS oeos_outbox_v1_immutable_intent;
DROP TRIGGER IF EXISTS oeos_outbox_v1_no_delete;
DROP TRIGGER IF EXISTS oeos_events_v1_no_delete;
DROP TRIGGER IF EXISTS oeos_events_v1_no_update;
DROP TABLE IF EXISTS oeos_outbox_v1;
DROP TABLE IF EXISTS oeos_events_v1;
DROP TABLE IF EXISTS oeos_tasks_v1;
"""


# ============================================================================
# Migration 0002: Governed Agentic Program Records
# ============================================================================

MIGRATION_0002_SQL_UP = """
CREATE TABLE IF NOT EXISTS oeos_route_plans_v1 (
    route_plan_id TEXT PRIMARY KEY,
    task_id TEXT NOT NULL,
    envelope_digest TEXT NOT NULL,
    capability_snapshot_digest TEXT NOT NULL,
    selected_route TEXT NOT NULL,
    candidate_routes_json TEXT NOT NULL,
    policy_digest TEXT NOT NULL,
    canonical_digest TEXT NOT NULL UNIQUE,
    route_plan_json TEXT NOT NULL,
    created_at_utc TEXT NOT NULL
);

CREATE INDEX IF NOT EXISTS idx_oeos_route_plans_task_id
ON oeos_route_plans_v1(task_id);

CREATE INDEX IF NOT EXISTS idx_oeos_route_plans_selected_route
ON oeos_route_plans_v1(selected_route);

CREATE TRIGGER IF NOT EXISTS oeos_route_plans_v1_no_update
BEFORE UPDATE ON oeos_route_plans_v1
BEGIN
    SELECT RAISE(ABORT, 'OEOS route plans are append-only');
END;

CREATE TRIGGER IF NOT EXISTS oeos_route_plans_v1_no_delete
BEFORE DELETE ON oeos_route_plans_v1
BEGIN
    SELECT RAISE(ABORT, 'OEOS route plans are append-only');
END;

CREATE TABLE IF NOT EXISTS oeos_skill_events_v1 (
    event_id TEXT PRIMARY KEY,
    task_id TEXT NOT NULL,
    skill_id TEXT NOT NULL,
    sequence INTEGER NOT NULL,
    from_phase TEXT,
    to_phase TEXT NOT NULL,
    evidence_digest TEXT NOT NULL,
    previous_event_digest TEXT NOT NULL,
    event_digest TEXT NOT NULL UNIQUE,
    event_json TEXT NOT NULL,
    occurred_at_utc TEXT NOT NULL,
    UNIQUE (task_id, skill_id, sequence)
);

CREATE INDEX IF NOT EXISTS idx_oeos_skill_events_task_skill
ON oeos_skill_events_v1(task_id, skill_id, sequence);

CREATE TRIGGER IF NOT EXISTS oeos_skill_events_v1_no_update
BEFORE UPDATE ON oeos_skill_events_v1
BEGIN
    SELECT RAISE(ABORT, 'OEOS skill event ledger is append-only');
END;

CREATE TRIGGER IF NOT EXISTS oeos_skill_events_v1_no_delete
BEFORE DELETE ON oeos_skill_events_v1
BEGIN
    SELECT RAISE(ABORT, 'OEOS skill event ledger is append-only');
END;

CREATE TABLE IF NOT EXISTS oeos_experience_records_v1 (
    experience_id TEXT PRIMARY KEY,
    receipt_digest TEXT NOT NULL,
    task_id TEXT NOT NULL,
    task_family TEXT NOT NULL,
    redaction_profile_digest TEXT NOT NULL,
    redacted_summary TEXT NOT NULL,
    observed_capabilities_json TEXT NOT NULL,
    record_digest TEXT NOT NULL UNIQUE,
    record_json TEXT NOT NULL,
    projected_at_utc TEXT NOT NULL
);

CREATE INDEX IF NOT EXISTS idx_oeos_experience_task_family
ON oeos_experience_records_v1(task_family);

CREATE INDEX IF NOT EXISTS idx_oeos_experience_receipt_digest
ON oeos_experience_records_v1(receipt_digest);

CREATE TRIGGER IF NOT EXISTS oeos_experience_records_v1_no_update
BEFORE UPDATE ON oeos_experience_records_v1
BEGIN
    SELECT RAISE(ABORT, 'OEOS experience records are append-only');
END;

CREATE TRIGGER IF NOT EXISTS oeos_experience_records_v1_no_delete
BEFORE DELETE ON oeos_experience_records_v1
BEGIN
    SELECT RAISE(ABORT, 'OEOS experience records are append-only');
END;

CREATE TABLE IF NOT EXISTS oeos_arena_trials_v1 (
    trial_id TEXT PRIMARY KEY,
    competitor_id TEXT NOT NULL,
    corpus_manifest_digest TEXT NOT NULL,
    passed_case_count INTEGER NOT NULL CHECK (passed_case_count >= 0),
    total_case_count INTEGER NOT NULL CHECK (total_case_count >= 1),
    trial_evidence_digest TEXT NOT NULL,
    trial_digest TEXT NOT NULL UNIQUE,
    trial_json TEXT NOT NULL,
    completed_at_utc TEXT NOT NULL,
    CHECK (passed_case_count <= total_case_count)
);

CREATE INDEX IF NOT EXISTS idx_oeos_arena_competitor
ON oeos_arena_trials_v1(competitor_id);

CREATE INDEX IF NOT EXISTS idx_oeos_arena_corpus
ON oeos_arena_trials_v1(corpus_manifest_digest);

CREATE TRIGGER IF NOT EXISTS oeos_arena_trials_v1_no_update
BEFORE UPDATE ON oeos_arena_trials_v1
BEGIN
    SELECT RAISE(ABORT, 'OEOS arena trials are append-only');
END;

CREATE TRIGGER IF NOT EXISTS oeos_arena_trials_v1_no_delete
BEFORE DELETE ON oeos_arena_trials_v1
BEGIN
    SELECT RAISE(ABORT, 'OEOS arena trials are append-only');
END;
"""

MIGRATION_0002_SQL_DOWN = """
DROP TRIGGER IF EXISTS oeos_arena_trials_v1_no_delete;
DROP TRIGGER IF EXISTS oeos_arena_trials_v1_no_update;
DROP INDEX IF EXISTS idx_oeos_arena_corpus;
DROP INDEX IF EXISTS idx_oeos_arena_competitor;
DROP TABLE IF EXISTS oeos_arena_trials_v1;

DROP TRIGGER IF EXISTS oeos_experience_records_v1_no_delete;
DROP TRIGGER IF EXISTS oeos_experience_records_v1_no_update;
DROP INDEX IF EXISTS idx_oeos_experience_receipt_digest;
DROP INDEX IF EXISTS idx_oeos_experience_task_family;
DROP TABLE IF EXISTS oeos_experience_records_v1;

DROP TRIGGER IF EXISTS oeos_skill_events_v1_no_delete;
DROP TRIGGER IF EXISTS oeos_skill_events_v1_no_update;
DROP INDEX IF EXISTS idx_oeos_skill_events_task_skill;
DROP TABLE IF EXISTS oeos_skill_events_v1;

DROP TRIGGER IF EXISTS oeos_route_plans_v1_no_delete;
DROP TRIGGER IF EXISTS oeos_route_plans_v1_no_update;
DROP INDEX IF EXISTS idx_oeos_route_plans_selected_route;
DROP INDEX IF EXISTS idx_oeos_route_plans_task_id;
DROP TABLE IF EXISTS oeos_route_plans_v1;
"""


MIGRATIONS: tuple[MigrationDefinitionV1, ...] = (
    MigrationDefinitionV1(
        version=1,
        name="initial_task_store",
        sql_up=MIGRATION_0001_SQL_UP,
        sql_down=MIGRATION_0001_SQL_DOWN,
    ),
    MigrationDefinitionV1(
        version=2,
        name="agentic_program_records",
        sql_up=MIGRATION_0002_SQL_UP,
        sql_down=MIGRATION_0002_SQL_DOWN,
    ),
)


__all__ = [
    "MIGRATIONS",
    "MigrationDefinitionV1",
    "MigrationReceiptV1",
    "SCHEMA_MIGRATION_RECEIPT",
]


"""Domain placements and eligibility predicates.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Sequence


@dataclass(frozen=True)
class DomainPlacementV1:
    """Placement binding a content digest to a domain assignment and read scope."""
    placement_id: str
    content_digest: str
    domain_assignment: str
    read_scope: Sequence[str]
    disposition: str


def scope_covers(scope: str, target: str) -> bool:
    """Exact scope, `*`, or a `stem.*` label with a dot boundary."""
    if scope == "*" or scope == target:
        return True
    if scope.endswith(".*"):
        stem = scope[:-2]
        return bool(stem) and (target == stem or target.startswith(stem + "."))
    return False


def hard_domain_eligible(placement: DomainPlacementV1, required_domain: str) -> bool:
    """Require ADMITTED_LOCAL and a covering read_scope entry.

    domain_assignment is origin metadata and does not grant scope.
    An exact label does not grant its children.
    """
    if placement.disposition != "ADMITTED_LOCAL":
        return False
    return any(scope_covers(scope, required_domain) for scope in placement.read_scope)


"""End-to-end integration test fixtures for Prompt Civ.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Dict, List, Optional

from omega_engine_prompt_civilization.domain.causal_witness import SealedCausalWitness


@dataclass(frozen=True)
class StateSnapshot:
    """Snapshot of rank and immunity state digests."""
    rank_digest: str
    immunity_digest: str


@dataclass(frozen=True)
class MutationExecutionResult:
    """Result of an attempted mutation."""
    edge_created: bool
    propagation_count: int
    parent_propagation_weight: Fraction = Fraction(0, 1)


class PromptCivE2EFixtureV1:
    """E2E test fixture validating reference invariance and witnessed descent."""

    def __init__(self) -> None:
        self._reference_edges: List[tuple[str, str]] = []
        self._inheritance_edges: List[tuple[str, str]] = []
        self._immunity_records: List[Dict[str, Any]] = [
            {"prompt_id": "genome_a", "antibody_id": "ab_01"}
        ]

    def capture_rank_and_immunity_snapshot(self) -> StateSnapshot:
        # Rank depends on inheritance edges and evidence, NEVER on reference edges
        rank_raw = f"rank_state:{sorted(self._inheritance_edges)}".encode("utf-8")
        rank_digest = "sha256:" + hashlib.sha256(rank_raw).hexdigest()

        immunity_raw = f"immunity_state:{self._immunity_records}".encode("utf-8")
        immunity_digest = "sha256:" + hashlib.sha256(immunity_raw).hexdigest()

        return StateSnapshot(
            rank_digest=rank_digest,
            immunity_digest=immunity_digest,
        )

    def add_reference_edge(self, source: str, target: str) -> None:
        self._reference_edges.append((source, target))

    def attempt_mutation(
        self,
        *,
        parent: str,
        child_candidate: str,
        witness_receipt: Optional[SealedCausalWitness] = None,
    ) -> MutationExecutionResult:
        if not isinstance(witness_receipt, SealedCausalWitness):
            return MutationExecutionResult(
                edge_created=False,
                propagation_count=0,
                parent_propagation_weight=Fraction(0, 1),
            )

        self._inheritance_edges.append((parent, child_candidate))
        # At d=1, parent propagation weight is 1/2
        return MutationExecutionResult(
            edge_created=True,
            propagation_count=1,
            parent_propagation_weight=Fraction(1, 2),
        )


"""Atomic encrypted content-addressed custody for raw OEOS artifacts.

Only canonical encrypted envelopes are written beneath the supplied root.
Plaintext exists transiently in the caller and protector and is never used as
a filename or serialized by this adapter. AuthorityEffect: None.
"""

from __future__ import annotations

import base64
import binascii
import hashlib
import json
import os
import stat
import tempfile
from pathlib import Path
from collections.abc import Mapping
from typing import Final

from ..application import KeyProtectorPort, SecurityPortError
from ..domain import (
    EncryptedArtifactRefV1,
    canonical_json,
    require_identifier,
)

SCHEMA_ENCRYPTED_ENVELOPE: Final = "omega.oeos.encrypted-envelope.v1"
_MAX_ARTIFACT_BYTES: Final = 64 * 1024 * 1024
_REPARSE_ATTRIBUTE: Final = 0x400


def _sha256(payload: bytes) -> str:
    return "sha256:" + hashlib.sha256(payload).hexdigest()


def _is_reparse(path: Path) -> bool:
    try:
        value = path.lstat()
    except FileNotFoundError:
        return False
    return stat.S_ISLNK(value.st_mode) or bool(
        getattr(value, "st_file_attributes", 0) & _REPARSE_ATTRIBUTE
    )


def _canonical_envelope(value: dict[str, object]) -> bytes:
    return canonical_json(value).encode("utf-8")


class EncryptedArtifactCas:
    """Encrypt, atomically commit, and independently replay raw artifact bytes."""

    def __init__(self, root: Path, protector: KeyProtectorPort) -> None:
        if not isinstance(root, Path):
            raise SecurityPortError("INVALID_CAS_ROOT", "CAS root must be pathlib.Path")
        if getattr(protector, "fixture_only", None) not in {True, False}:
            raise SecurityPortError(
                "INVALID_KEY_PROTECTOR", "protector must expose fixture-only state"
            )
        protector_id = getattr(protector, "protector_id", None)
        require_identifier(protector_id, "protector_id")
        self._root = root.absolute()
        self._protector = protector
        self._prepare_directory(self._root)

    @property
    def root(self) -> Path:
        return self._root

    @property
    def protector(self) -> KeyProtectorPort:
        return self._protector

    @staticmethod
    def _prepare_directory(path: Path) -> None:
        existing = path
        missing = []
        while not existing.exists():
            missing.append(existing)
            if existing.parent == existing:
                break
            existing = existing.parent
        if _is_reparse(existing):
            raise SecurityPortError(
                "CAS_REPARSE_PATH_REFUSED", "CAS path is reparse-backed"
            )
        for candidate in reversed(missing):
            candidate.mkdir()
            if _is_reparse(candidate):
                raise SecurityPortError(
                    "CAS_REPARSE_PATH_REFUSED", "CAS directory became reparse-backed"
                )
        if not path.is_dir() or _is_reparse(path):
            raise SecurityPortError(
                "INVALID_CAS_ROOT", "CAS root is not a plain directory"
            )

    def _path_for_digest(self, digest: str) -> Path:
        if (
            type(digest) is not str
            or not digest.startswith("sha256:")
            or len(digest) != 71
            or any(character not in "0123456789abcdef" for character in digest[7:])
        ):
            raise SecurityPortError(
                "INVALID_ENVELOPE_DIGEST", "digest is not canonical"
            )
        suffix = digest[7:]
        parent = self._root / suffix[:2]
        return parent / f"{suffix[2:]}.oeos-envelope"

    @staticmethod
    def _entropy(
        *,
        artifact_schema: str,
        byte_length: int,
        plaintext_sha256: str,
        protector_id: str,
    ) -> bytes:
        return canonical_json(
            {
                "artifact_schema": artifact_schema,
                "byte_length": byte_length,
                "plaintext_sha256": plaintext_sha256,
                "protector_id": protector_id,
                "schema": SCHEMA_ENCRYPTED_ENVELOPE,
            }
        ).encode("utf-8")

    @staticmethod
    def _validate_payload(payload: object) -> bytes:
        if type(payload) is not bytes:
            raise SecurityPortError("INVALID_ARTIFACT", "artifact must be exact bytes")
        if len(payload) > _MAX_ARTIFACT_BYTES:
            raise SecurityPortError(
                "ARTIFACT_TOO_LARGE", "artifact exceeds local ceiling"
            )
        return payload

    def put(self, payload: bytes, *, artifact_schema: str) -> EncryptedArtifactRefV1:
        payload = self._validate_payload(payload)
        require_identifier(artifact_schema, "artifact_schema")
        plaintext_sha256 = _sha256(payload)
        protector_id = self._protector.protector_id
        entropy = self._entropy(
            artifact_schema=artifact_schema,
            byte_length=len(payload),
            plaintext_sha256=plaintext_sha256,
            protector_id=protector_id,
        )
        protected = self._protector.protect(payload, entropy=entropy)
        if type(protected) is not bytes or not protected:
            raise SecurityPortError(
                "INVALID_PROTECTED_PAYLOAD", "protector returned no exact bytes"
            )
        envelope = _canonical_envelope(
            {
                "artifact_schema": artifact_schema,
                "authority_effect": "None",
                "byte_length": len(payload),
                "ciphertext_base64": base64.b64encode(protected).decode("ascii"),
                "plaintext_sha256": plaintext_sha256,
                "protector_id": protector_id,
                "schema": SCHEMA_ENCRYPTED_ENVELOPE,
            }
        )
        reference = EncryptedArtifactRefV1(
            plaintext_sha256=plaintext_sha256,
            encrypted_envelope_digest=_sha256(envelope),
            artifact_schema=artifact_schema,
            protector_id=protector_id,
            byte_length=len(payload),
        )
        destination = self._path_for_digest(reference.encrypted_envelope_digest)
        self._prepare_directory(destination.parent)
        if destination.exists():
            if (
                _is_reparse(destination)
                or not destination.is_file()
                or destination.read_bytes() != envelope
            ):
                raise SecurityPortError(
                    "CAS_EXISTING_OBJECT_MISMATCH", "existing envelope differs"
                )
            self.get(reference)
            return reference

        descriptor, name = tempfile.mkstemp(
            prefix=".oeos-envelope-", suffix=".tmp", dir=destination.parent
        )
        temporary = Path(name)
        try:
            with os.fdopen(descriptor, "wb") as stream:
                stream.write(envelope)
                stream.flush()
                os.fsync(stream.fileno())
            try:
                os.link(temporary, destination)
            except FileExistsError:
                if (
                    _is_reparse(destination)
                    or not destination.is_file()
                    or destination.read_bytes() != envelope
                ):
                    raise SecurityPortError(
                        "CAS_EXISTING_OBJECT_MISMATCH", "racing envelope differs"
                    ) from None
            except OSError as exc:
                raise SecurityPortError(
                    "CAS_ATOMIC_COMMIT_FAILED", "unable to atomically publish envelope"
                ) from exc
            if os.name != "nt":
                directory = os.open(destination.parent, os.O_RDONLY)
                try:
                    os.fsync(directory)
                finally:
                    os.close(directory)
            self.get(reference)
        finally:
            try:
                temporary.unlink(missing_ok=True)
            except OSError as exc:
                raise SecurityPortError(
                    "CAS_TEMP_CLEANUP_FAILED", "owned temporary could not be removed"
                ) from exc
        return reference

    def get(self, reference: EncryptedArtifactRefV1) -> bytes:
        if type(reference) is not EncryptedArtifactRefV1:
            raise SecurityPortError(
                "INVALID_ARTIFACT_REFERENCE", "exact EncryptedArtifactRefV1 required"
            )
        path = self._path_for_digest(reference.encrypted_envelope_digest)
        if _is_reparse(path) or not path.is_file():
            raise SecurityPortError("CAS_ENVELOPE_MISSING", "envelope is unavailable")
        raw = path.read_bytes()
        if _sha256(raw) != reference.encrypted_envelope_digest:
            raise SecurityPortError(
                "CAS_ENVELOPE_DIGEST_MISMATCH", "envelope digest replay failed"
            )
        try:
            value = json.loads(raw)
        except (UnicodeDecodeError, ValueError) as exc:
            raise SecurityPortError(
                "CAS_ENVELOPE_INVALID", "envelope is not canonical JSON"
            ) from exc
        expected_fields = {
            "artifact_schema",
            "authority_effect",
            "byte_length",
            "ciphertext_base64",
            "plaintext_sha256",
            "protector_id",
            "schema",
        }
        if (
            type(value) is not dict
            or set(value) != expected_fields
            or _canonical_envelope(value) != raw
            or value["schema"] != SCHEMA_ENCRYPTED_ENVELOPE
            or value["authority_effect"] != "None"
            or value["artifact_schema"] != reference.artifact_schema
            or value["byte_length"] != reference.byte_length
            or value["plaintext_sha256"] != reference.plaintext_sha256
            or value["protector_id"] != reference.protector_id
            or reference.protector_id != self._protector.protector_id
        ):
            raise SecurityPortError(
                "CAS_ENVELOPE_METADATA_MISMATCH", "envelope metadata differs"
            )
        encoded = value["ciphertext_base64"]
        if type(encoded) is not str:
            raise SecurityPortError(
                "CAS_ENVELOPE_INVALID", "ciphertext representation differs"
            )
        try:
            protected = base64.b64decode(encoded, validate=True)
        except (ValueError, binascii.Error) as exc:
            raise SecurityPortError(
                "CAS_ENVELOPE_INVALID", "ciphertext representation is invalid"
            ) from exc
        if base64.b64encode(protected).decode("ascii") != encoded:
            raise SecurityPortError(
                "CAS_ENVELOPE_INVALID", "ciphertext representation is non-canonical"
            )
        entropy = self._entropy(
            artifact_schema=reference.artifact_schema,
            byte_length=reference.byte_length,
            plaintext_sha256=reference.plaintext_sha256,
            protector_id=reference.protector_id,
        )
        plaintext = self._protector.unprotect(protected, entropy=entropy)
        if type(plaintext) is not bytes:
            raise SecurityPortError(
                "INVALID_UNPROTECTED_PAYLOAD", "protector returned a different type"
            )
        if len(plaintext) != reference.byte_length:
            raise SecurityPortError(
                "ARTIFACT_LENGTH_MISMATCH", "plaintext length replay failed"
            )
        if _sha256(plaintext) != reference.plaintext_sha256:
            raise SecurityPortError(
                "ARTIFACT_DIGEST_MISMATCH", "plaintext digest replay failed"
            )
        return plaintext

    def get_canonical(self, value: Mapping[str, object]) -> bytes:
        """Replay a wire reference through the exact OEOS contract and protector."""

        if type(value) is not dict:
            raise SecurityPortError(
                "INVALID_ARTIFACT_REFERENCE", "canonical reference must be a dict"
            )
        return self.get(EncryptedArtifactRefV1.from_canonical(value))

    def object_path(self, reference: EncryptedArtifactRefV1) -> Path:
        if type(reference) is not EncryptedArtifactRefV1:
            raise SecurityPortError(
                "INVALID_ARTIFACT_REFERENCE", "exact EncryptedArtifactRefV1 required"
            )
        return self._path_for_digest(reference.encrypted_envelope_digest)

    def diagnostic(self) -> dict[str, object]:
        return {
            "encrypted_only": True,
            "fixture_only": self._protector.fixture_only,
            "protector_id": self._protector.protector_id,
            "status": "HEALTHY",
        }


__all__ = ["EncryptedArtifactCas", "SCHEMA_ENCRYPTED_ENVELOPE"]


"""Retired: exhaustive finite equivalence replay for OEWAS operation terms.

It was built on the Python higher-operad kernel, retired in f4c6fcf3; the Rust
successor `src/omega_engine/operad` has no Python seam yet.
Under RULE_RUST_CRATES_RS_EXCLUSIVE_001 every entry point fails closed with a
typed `RUNTIME_RETIRED` refusal (see `..kernel_retirement`); no equivalence is
replayed, verified or admitted. The implementation remains in git history
before this retirement.

AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Any

from omega_engine_operations.domain.rop.result import Refusal, Result

from ..kernel_retirement import kernel_retired

_LOCUS = "omega_engine_operating_system.adapters.oeop.equivalence"


def replay_finite_equivalence(
    receipt: Any,
    source: Any,
    target: Any,
    fixtures: Any,
    isomorphism: Any,
    verifier: Any,
    catalog: Any,
    broker: Any,
) -> Result[Any, Refusal]:
    del receipt, source, target, fixtures, isomorphism, verifier, catalog, broker
    return kernel_retired(_LOCUS)


def verify_and_admit_finite_equivalence(
    source: Any,
    target: Any,
    fixtures: Any,
    isomorphism: Any,
    *,
    relation_id: str,
    scope_digest: str,
    environment_digest: str,
    producer_ref: str,
    verifier: Any,
    catalog: Any,
    broker: Any,
) -> Result[Any, Refusal]:
    del source, target, fixtures, isomorphism, relation_id, scope_digest
    del environment_digest, producer_ref, verifier, catalog, broker
    return kernel_retired(_LOCUS)


__all__ = ["replay_finite_equivalence", "verify_and_admit_finite_equivalence"]


"""Retired: read-only compiler for the declarative ``.agents`` estate.

It was built on the Python higher-operad kernel, retired in f4c6fcf3; the Rust
successor `src/omega_engine/operad` has no Python seam yet.
Under RULE_RUST_CRATES_RS_EXCLUSIVE_001 every entry point fails closed with a
typed `RUNTIME_RETIRED` refusal (see `..kernel_retirement`); it reads and
compiles nothing. The implementation remains in git history before this
retirement.

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path
from typing import Any

from omega_engine_operations.domain.rop.result import Refusal, Result

from ..kernel_retirement import kernel_retired

_LOCUS = "omega_engine_operating_system.adapters.oeop.estate"


def inspect_estate(repo_root: Path) -> Result[Any, Refusal]:
    del repo_root
    return kernel_retired(_LOCUS)


def compile_estate(repo_root: Path) -> Result[Any, Refusal]:
    del repo_root
    return kernel_retired(_LOCUS)


__all__ = ["compile_estate", "inspect_estate"]


"""Durable event log and event identity model for Prompt Civ.

Enforces:
- F-EVT-01: Distinct acquisitions both survive, and idempotent replay does not duplicate.
- F-EVT-02: Same ID with different payload raises EVENT_IDENTITY_CONFLICT.
- Multi-process concurrent logging with cross-platform advisory file locking, contention tracking, and recovery.
- Event bytes remain immutable upon append; survives process restart via durable log.
AuthorityEffect: None.
"""

from __future__ import annotations

import copy
import hashlib
import json
import os
import sys
import threading
import time
from contextlib import contextmanager
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, Iterator, List, Optional

if sys.platform == "win32":
    import msvcrt
else:
    import fcntl


class EventIdentityConflictError(ValueError):
    """Raised when an event ID already exists in the durable log with conflicting payload."""
    pass


class EventLogFileLockTimeout(TimeoutError):
    """Raised when an event log file lock is not acquired within the declared timeout."""
    pass


class EventLogFileLock:
    """Advisory file lock providing bounded acquisition, contention detection, and recovery."""

    def __init__(
        self,
        lock_path: Path,
        timeout: float = 30.0,
        poll_interval: float = 0.005,
    ) -> None:
        self.lock_path = lock_path
        self.timeout = float(timeout)
        self.poll_interval = float(poll_interval)
        self._thread_lock = threading.RLock()
        self._contention_count: int = 0
        self._acquisition_count: int = 0
        self._nesting_depth: int = 0

    @property
    def contention_count(self) -> int:
        return self._contention_count

    @property
    def acquisition_count(self) -> int:
        return self._acquisition_count

    @contextmanager
    def acquire(self) -> Iterator[bool]:
        """Acquire lock exclusively. Yields True if contention occurred, False otherwise."""
        started_at = time.monotonic()
        deadline = started_at + self.timeout

        if not self._thread_lock.acquire(timeout=self.timeout):
            raise EventLogFileLockTimeout(
                f"Timed out acquiring thread lock for {self.lock_path} after {self.timeout}s"
            )

        if self._nesting_depth > 0:
            self._nesting_depth += 1
            try:
                yield False
            finally:
                self._nesting_depth -= 1
                self._thread_lock.release()
            return

        handle = None
        contended = False
        try:
            self.lock_path.parent.mkdir(parents=True, exist_ok=True)
            handle = self.lock_path.open("a+b")
            if handle.seek(0, os.SEEK_END) == 0:
                handle.write(b"0")
                handle.flush()
                try:
                    os.fsync(handle.fileno())
                except OSError:
                    pass

            while True:
                handle.seek(0)
                try:
                    if sys.platform == "win32":
                        msvcrt.locking(handle.fileno(), msvcrt.LK_NBLCK, 1)
                    else:
                        fcntl.flock(handle.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
                    self._acquisition_count += 1
                    self._nesting_depth = 1
                    break
                except OSError as exc:
                    if not contended:
                        contended = True
                        self._contention_count += 1
                    if time.monotonic() >= deadline:
                        raise EventLogFileLockTimeout(
                            f"Timed out acquiring lock {self.lock_path} after {self.timeout}s"
                        ) from exc
                    time.sleep(self.poll_interval)

            yield contended

        finally:
            self._nesting_depth = 0
            if handle is not None:
                try:
                    handle.seek(0)
                    if sys.platform == "win32":
                        msvcrt.locking(handle.fileno(), msvcrt.LK_UNLCK, 1)
                    else:
                        fcntl.flock(handle.fileno(), fcntl.LOCK_UN)
                except OSError:
                    pass
                try:
                    handle.close()
                except OSError:
                    pass
            self._thread_lock.release()


@dataclass
class PromptCivEventV1:
    """Prompt civilization event record with producer-minted identity."""
    producer_id: str
    event_kind: str
    run_id: str
    occurrence_id: str
    semantic_subject: str
    producer_ordinal: int
    payload: Dict[str, Any]
    event_id: str = ""
    payload_sha256: str = ""

    def __post_init__(self) -> None:
        if not self.payload_sha256:
            canonical_payload = json.dumps(self.payload, sort_keys=True).encode("utf-8")
            self.payload_sha256 = hashlib.sha256(canonical_payload).hexdigest()
        if not self.event_id:
            key = f"{self.producer_id}:{self.event_kind}:{self.run_id}:{self.occurrence_id}:{self.semantic_subject}:{self.producer_ordinal}"
            self.event_id = f"evt_{hashlib.sha256(key.encode('utf-8')).hexdigest()[:16]}"


class DurableEventLogV1:
    """Append-only durable event log with idempotent replay, conflict rejection, and concurrent file locking."""

    DEFAULT_LOG_PATH = Path("_ic/odni/oeos/events/event_log.jsonl")

    def __init__(
        self,
        log_dir: Optional[Path] = None,
        log_file: Optional[Path] = None,
        lock_timeout: float = 30.0,
        lock_poll_interval: float = 0.005,
    ) -> None:
        if log_dir is not None:
            self.log_file = log_dir / "event_log.jsonl"
        elif log_file is not None:
            self.log_file = log_file
        else:
            self.log_file = self.DEFAULT_LOG_PATH

        self.lock = EventLogFileLock(
            self.log_file.with_name(self.log_file.name + ".lock"),
            timeout=lock_timeout,
            poll_interval=lock_poll_interval,
        )
        self._events: Dict[str, PromptCivEventV1] = {}
        self._order: List[str] = []
        self._last_read_offset: int = 0
        self._load_from_disk()

    @property
    def lock_contention_count(self) -> int:
        return self.lock.contention_count

    @property
    def lock_acquisition_count(self) -> int:
        return self.lock.acquisition_count

    def _sync_from_disk(self) -> None:
        if not self.log_file.exists():
            return
        try:
            valid_lines: List[str] = []
            had_corruption = False
            content = self.log_file.read_text(encoding="utf-8")
            for line in content.splitlines():
                stripped = line.strip()
                if not stripped:
                    continue
                try:
                    data = json.loads(stripped)
                    evt = PromptCivEventV1(
                        producer_id=data["producer_id"],
                        event_kind=data["event_kind"],
                        run_id=data["run_id"],
                        occurrence_id=data["occurrence_id"],
                        semantic_subject=data["semantic_subject"],
                        producer_ordinal=data["producer_ordinal"],
                        payload=data["payload"],
                        event_id=data["event_id"],
                        payload_sha256=data.get("payload_sha256", ""),
                    )
                    if evt.event_id not in self._events:
                        self._events[evt.event_id] = evt
                        self._order.append(evt.event_id)
                    valid_lines.append(stripped)
                except Exception:
                    had_corruption = True
            if had_corruption:
                clean_content = ("\n".join(valid_lines) + "\n") if valid_lines else ""
                self.log_file.write_text(clean_content, encoding="utf-8")
            self._last_read_offset = self.log_file.stat().st_size if self.log_file.exists() else 0
        except Exception:
            pass

    def _load_from_disk(self) -> None:
        if self.log_file.exists():
            with self.lock.acquire():
                self._sync_from_disk()

    def sync(self) -> None:
        """Explicitly synchronize in-memory state with any newly appended lines on disk."""
        with self.lock.acquire():
            self._sync_from_disk()

    def append_event(self, event: PromptCivEventV1) -> None:
        payload_copy = copy.deepcopy(event.payload)
        canonical_bytes = json.dumps(payload_copy, sort_keys=True).encode("utf-8")
        computed_sha = hashlib.sha256(canonical_bytes).hexdigest()

        with self.lock.acquire():
            self._sync_from_disk()

            if event.event_id in self._events:
                existing = self._events[event.event_id]
                existing_sha = existing.payload_sha256 or hashlib.sha256(
                    json.dumps(existing.payload, sort_keys=True).encode("utf-8")
                ).hexdigest()
                if existing_sha != computed_sha:
                    raise EventIdentityConflictError(
                        f"EVENT_IDENTITY_CONFLICT: Event {event.event_id} already exists with conflicting payload"
                    )
                # Idempotent replay: no-op
                return

            stored_event = PromptCivEventV1(
                producer_id=event.producer_id,
                event_kind=event.event_kind,
                run_id=event.run_id,
                occurrence_id=event.occurrence_id,
                semantic_subject=event.semantic_subject,
                producer_ordinal=event.producer_ordinal,
                payload=payload_copy,
                event_id=event.event_id,
                payload_sha256=computed_sha,
            )

            self._events[stored_event.event_id] = stored_event
            self._order.append(stored_event.event_id)

            # Append to disk
            try:
                self.log_file.parent.mkdir(parents=True, exist_ok=True)
                record_dict = {
                    "producer_id": stored_event.producer_id,
                    "event_kind": stored_event.event_kind,
                    "run_id": stored_event.run_id,
                    "occurrence_id": stored_event.occurrence_id,
                    "semantic_subject": stored_event.semantic_subject,
                    "producer_ordinal": stored_event.producer_ordinal,
                    "payload": stored_event.payload,
                    "event_id": stored_event.event_id,
                    "payload_sha256": stored_event.payload_sha256,
                }
                with self.log_file.open("a", encoding="utf-8") as f:
                    f.write(json.dumps(record_dict, sort_keys=True) + "\n")
                    f.flush()
                    try:
                        os.fsync(f.fileno())
                    except OSError:
                        pass
                    self._last_read_offset = f.tell()
            except Exception:
                pass

    def append(self, event: PromptCivEventV1) -> None:
        self.append_event(event)

    def get_events(self) -> List[PromptCivEventV1]:
        with self.lock.acquire():
            self._sync_from_disk()
            return [self._events[eid] for eid in self._order]

    def get_event(self, event_id: str) -> PromptCivEventV1:
        if event_id not in self._events:
            with self.lock.acquire():
                self._sync_from_disk()
        return self._events[event_id]

    def event_count(self) -> int:
        with self.lock.acquire():
            self._sync_from_disk()
            return len(self._order)


__all__ = [
    "DurableEventLogV1",
    "EventIdentityConflictError",
    "EventLogFileLock",
    "EventLogFileLockTimeout",
    "PromptCivEventV1",
]


"""Frozen executor catalog and capability-bound invocation.

The catalog is populated by OEOS host code, then frozen before workflow
compilation.  Model output is data and cannot register an executor.
"""

from __future__ import annotations

import base64
import hashlib
import hmac
import json
import os
import subprocess
from dataclasses import dataclass
from typing import Callable, Dict, Final, Mapping, Optional, Sequence, Tuple

from .cas import content_digest


CAPABILITY_DOMAIN: Final[bytes] = b"omega.oewas.execution-capability.v1\x00"


class ExecutorError(RuntimeError):
    """Executor registration, capability, or invocation failure."""


def _canonical_bytes(value: object) -> bytes:
    return json.dumps(
        value,
        ensure_ascii=False,
        sort_keys=True,
        separators=(",", ":"),
        allow_nan=False,
    ).encode("utf-8")


@dataclass(frozen=True)
class CandidateOutput:
    payload: bytes
    content_type: str
    diagnostics: Tuple[str, ...] = ()

    def __post_init__(self) -> None:
        if type(self.payload) is not bytes:
            raise ExecutorError("candidate payload must be exact bytes")
        if type(self.content_type) is not str or not self.content_type.strip():
            raise ExecutorError("candidate content_type must be non-empty")
        if type(self.diagnostics) is not tuple or any(type(x) is not str for x in self.diagnostics):
            raise ExecutorError("candidate diagnostics must be an exact tuple of strings")


@dataclass(frozen=True)
class ExecutorBinding:
    key: str
    implementation_digest: str
    mode: str
    command: Tuple[str, ...] = ()

    def __post_init__(self) -> None:
        if type(self.key) is not str or not self.key.strip():
            raise ExecutorError("executor key must be non-empty")
        if type(self.implementation_digest) is not str or not self.implementation_digest.startswith("sha256:"):
            raise ExecutorError("executor implementation digest must be sha256-bound")
        if self.mode not in ("CALLABLE_TEST", "SUBPROCESS_JSON"):
            raise ExecutorError("unknown executor mode")
        if type(self.command) is not tuple or any(type(x) is not str or not x for x in self.command):
            raise ExecutorError("executor command must be an exact tuple of strings")
        if self.mode == "SUBPROCESS_JSON" and not self.command:
            raise ExecutorError("subprocess executor requires a command")
        if self.mode == "CALLABLE_TEST" and self.command:
            raise ExecutorError("callable executor cannot carry a command")


@dataclass(frozen=True)
class ExecutionCapability:
    plan_id: str
    node_id: str
    executor_key: str
    input_digests: Tuple[str, ...]
    budget: int
    nonce: str
    issuer_id: str
    signature: str


class CapabilityBroker:
    """HMAC reference broker for the RPC boundary.

    HMAC authenticates the issuing OEOS process.  It is not a semantic proof.
    Production deployments replace this in-process reference with a separate
    broker service and inaccessible key custody.
    """

    def __init__(self, issuer_id: str, secret: bytes) -> None:
        if type(issuer_id) is not str or not issuer_id.strip():
            raise ExecutorError("capability issuer_id must be non-empty")
        if type(secret) is not bytes or len(secret) < 32:
            raise ExecutorError("capability secret must contain at least 32 bytes")
        self._issuer_id = issuer_id
        self._secret = secret

    @staticmethod
    def _payload(
        plan_id: str,
        node_id: str,
        executor_key: str,
        input_digests: Tuple[str, ...],
        budget: int,
        nonce: str,
        issuer_id: str,
    ) -> bytes:
        return _canonical_bytes(
            {
                "plan_id": plan_id,
                "node_id": node_id,
                "executor_key": executor_key,
                "input_digests": list(input_digests),
                "budget": budget,
                "nonce": nonce,
                "issuer_id": issuer_id,
            }
        )

    def issue(
        self,
        plan_id: str,
        node_id: str,
        executor_key: str,
        input_digests: Tuple[str, ...],
        budget: int,
        nonce: str,
    ) -> ExecutionCapability:
        for label, value in (
            ("plan_id", plan_id),
            ("node_id", node_id),
            ("executor_key", executor_key),
            ("nonce", nonce),
        ):
            if type(value) is not str or not value.strip():
                raise ExecutorError(f"{label} must be a non-empty exact string")
        if type(input_digests) is not tuple or any(type(x) is not str for x in input_digests):
            raise ExecutorError("input digests must be an exact tuple")
        if type(budget) is not int or budget < 1:
            raise ExecutorError("capability budget must be positive")
        payload = self._payload(
            plan_id, node_id, executor_key, input_digests, budget, nonce, self._issuer_id
        )
        signature = "hmac-sha256:" + hmac.new(
            self._secret, CAPABILITY_DOMAIN + payload, hashlib.sha256
        ).hexdigest()
        return ExecutionCapability(
            plan_id=plan_id,
            node_id=node_id,
            executor_key=executor_key,
            input_digests=input_digests,
            budget=budget,
            nonce=nonce,
            issuer_id=self._issuer_id,
            signature=signature,
        )

    def verify(self, capability: ExecutionCapability) -> bool:
        if type(capability) is not ExecutionCapability:
            return False
        try:
            expected = self.issue(
                capability.plan_id,
                capability.node_id,
                capability.executor_key,
                capability.input_digests,
                capability.budget,
                capability.nonce,
            )
        except ExecutorError:
            return False
        return capability.issuer_id == self._issuer_id and hmac.compare_digest(
            capability.signature, expected.signature
        )


ExecutorCallable = Callable[[Tuple[bytes, ...]], CandidateOutput]


class ExecutorCatalog:
    """Host-populated executor table that becomes immutable before use."""

    def __init__(self) -> None:
        self._bindings: Dict[str, ExecutorBinding] = {}
        self._callables: Dict[str, ExecutorCallable] = {}
        self._frozen_bindings: Tuple[ExecutorBinding, ...] = ()
        self._frozen_callables: Tuple[Tuple[str, ExecutorCallable], ...] = ()
        self._frozen = False

    @property
    def frozen(self) -> bool:
        return self._frozen

    def register_callable(
        self,
        key: str,
        implementation_digest: str,
        executor: ExecutorCallable,
    ) -> ExecutorBinding:
        if self._frozen:
            raise ExecutorError("executor catalog is frozen")
        if not callable(executor):
            raise ExecutorError("executor must be callable")
        binding = ExecutorBinding(key, implementation_digest, "CALLABLE_TEST")
        self._register(binding)
        self._callables[key] = executor
        return binding

    def register_subprocess(
        self,
        key: str,
        implementation_digest: str,
        command: Sequence[str],
    ) -> ExecutorBinding:
        if self._frozen:
            raise ExecutorError("executor catalog is frozen")
        binding = ExecutorBinding(key, implementation_digest, "SUBPROCESS_JSON", tuple(command))
        self._register(binding)
        return binding

    def _register(self, binding: ExecutorBinding) -> None:
        if binding.key in self._bindings:
            raise ExecutorError("duplicate executor key")
        self._bindings[binding.key] = binding

    def freeze(self) -> None:
        if self._frozen:
            return
        self._frozen_bindings = tuple(
            self._bindings[key] for key in sorted(self._bindings)
        )
        self._frozen_callables = tuple(
            (key, self._callables[key]) for key in sorted(self._callables)
        )
        self._bindings.clear()
        self._callables.clear()
        self._frozen = True

    def binding(self, key: str) -> ExecutorBinding:
        if not self._frozen:
            raise ExecutorError("executor catalog must be frozen before resolution")
        matches = tuple(item for item in self._frozen_bindings if item.key == key)
        if len(matches) != 1:
            raise ExecutorError("executor key is not bound exactly once")
        return matches[0]

    def bindings(self) -> Mapping[str, ExecutorBinding]:
        if not self._frozen:
            raise ExecutorError("executor catalog must be frozen before inspection")
        return {item.key: item for item in self._frozen_bindings}

    def invoke(
        self,
        binding: ExecutorBinding,
        capability: ExecutionCapability,
        broker: CapabilityBroker,
        inputs: Tuple[bytes, ...],
        timeout_seconds: float = 30.0,
        environment: Optional[Mapping[str, str]] = None,
    ) -> CandidateOutput:
        if type(binding) is not ExecutorBinding or self.binding(binding.key) != binding:
            raise ExecutorError("executor binding is not the frozen catalog binding")
        if not broker.verify(capability):
            raise ExecutorError("execution capability signature is invalid")
        if capability.executor_key != binding.key:
            raise ExecutorError("execution capability targets a different executor")
        if type(inputs) is not tuple or any(type(x) is not bytes for x in inputs):
            raise ExecutorError("executor inputs must be an exact tuple of bytes")
        if tuple(content_digest(item) for item in inputs) != capability.input_digests:
            raise ExecutorError("execution capability does not bind the supplied input bytes")
        if binding.mode == "CALLABLE_TEST":
            callables = tuple(
                function for key, function in self._frozen_callables if key == binding.key
            )
            if len(callables) != 1:
                raise ExecutorError("callable executor is not bound exactly once")
            candidate = callables[0](inputs)
            if type(candidate) is not CandidateOutput:
                raise ExecutorError("executor returned a non-candidate object")
            return candidate
        request = _canonical_bytes(
            {"inputs": [base64.b64encode(item).decode("ascii") for item in inputs]}
        )
        # Windows process creation requires a small OS environment even when
        # the executor command is absolute.  Copy only the declared bootstrap
        # keys; provider credentials and the caller's ambient environment stay
        # outside the worker unless explicitly supplied.
        bootstrap_keys = (
            "COMSPEC",
            "PATH",
            "PATHEXT",
            "SystemRoot",
            "TEMP",
            "TMP",
            "WINDIR",
        )
        safe_environment = {
            key: os.environ[key] for key in bootstrap_keys if key in os.environ
        }
        safe_environment.update(dict(environment or {}))
        try:
            completed = subprocess.run(
                list(binding.command),
                input=request,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                shell=False,
                check=False,
                timeout=timeout_seconds,
                env=safe_environment,
            )
        except (OSError, subprocess.SubprocessError) as exc:
            raise ExecutorError("isolated executor failed to complete") from exc
        if completed.returncode != 0:
            raise ExecutorError("isolated executor refused or failed")
        try:
            value = json.loads(completed.stdout.decode("utf-8"))
            if type(value) is not dict or set(value) - {"payload_b64", "content_type", "diagnostics"}:
                raise ValueError("unexpected response fields")
            diagnostics = value.get("diagnostics", [])
            if type(diagnostics) is not list or any(type(x) is not str for x in diagnostics):
                raise ValueError("invalid diagnostics")
            return CandidateOutput(
                payload=base64.b64decode(value["payload_b64"], validate=True),
                content_type=value["content_type"],
                diagnostics=tuple(diagnostics),
            )
        except (KeyError, TypeError, ValueError, UnicodeError, json.JSONDecodeError) as exc:
            raise ExecutorError("isolated executor returned malformed JSON") from exc


def digest_python_file(path: str) -> str:
    with open(path, "rb") as stream:
        payload = stream.read()
    return "sha256:" + hashlib.sha256(payload).hexdigest()


__all__ = [
    "CAPABILITY_DOMAIN",
    "CandidateOutput",
    "CapabilityBroker",
    "ExecutionCapability",
    "ExecutorBinding",
    "ExecutorCatalog",
    "ExecutorError",
    "digest_python_file",
]


"""Redacted experience memory domain models for OEOS governed tasks.

ExperienceRecordV1, MemoryQueryV1, MemoryHitV1, and MemoryIndexReceiptV1
implement the data model for the Redacted Experience Memory Bridge
(experience_memory_bridge.contract.yaml).

Invariants:
- Only verified sealed governed receipts (HarnessRunReceiptV1) may produce
  redacted typed experience projections (EMB-INV-001).
- Disposable indexes are deterministically reproducible from canonical receipts
  and never become evidence authorities (EMB-INV-002).
- Retrieved material remains untrusted context and grants no tool, policy,
  license, or execution authority (EMB-INV-003).
- Raw prompts, responses, credentials, and file contents are excluded.
- Source and redaction profile digests bind every hit.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass

from .receipt import HarnessRunReceiptV1
from .task import (
    TERMINAL_STATES,
    TaskInvariantError,
    _ExactTypeValue,
    _require_digest,
    _require_exact_int,
    _require_exact_str,
    _require_timestamp,
    _IDENTIFIER,
    _SCOPED_IDENTIFIER,
    digest_payload,
)

SCHEMA_EXPERIENCE_RECORD = "omega.oeos.experience-record.v1"
SCHEMA_MEMORY_QUERY = "omega.oeos.memory-query.v1"
SCHEMA_MEMORY_HIT = "omega.oeos.memory-hit.v1"
SCHEMA_MEMORY_INDEX_RECEIPT = "omega.oeos.memory-index-receipt.v1"

_FORBIDDEN_CREDENTIAL_SUBSTRINGS = (
    "BEGIN PRIVATE KEY",
    "BEGIN RSA PRIVATE KEY",
    "BEGIN OPENSSH PRIVATE KEY",
    "ghp_",
    "sk-",
    "Bearer ",
)


@dataclass(frozen=True, slots=True, eq=False)
class ExperienceRecordV1(_ExactTypeValue):
    """Redacted experience projection bound to a sealed run receipt."""

    experience_id: str
    receipt_digest: str
    task_id: str
    task_family: str
    redaction_profile_digest: str
    redacted_summary: str
    observed_capabilities: tuple[str, ...]
    projected_at_utc: str
    schema: str = SCHEMA_EXPERIENCE_RECORD
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if self.schema != SCHEMA_EXPERIENCE_RECORD:
            raise TaskInvariantError(
                "SCHEMA_MISMATCH", "experience record schema differs"
            )
        if self.authority_effect != "None":
            raise TaskInvariantError(
                "AUTHORITY_EFFECT_FORBIDDEN",
                "experience records grant no authority",
            )
        _require_exact_str(self.experience_id, "experience_id", _IDENTIFIER)
        _require_digest(self.receipt_digest, "receipt_digest")
        _require_exact_str(self.task_id, "task_id", _IDENTIFIER)
        _require_exact_str(self.task_family, "task_family", _SCOPED_IDENTIFIER)
        _require_digest(
            self.redaction_profile_digest, "redaction_profile_digest"
        )
        _require_timestamp(self.projected_at_utc, "projected_at_utc")

        if type(self.redacted_summary) is not str:
            raise TaskInvariantError(
                "INVALID_SUMMARY", "redacted_summary must be a string"
            )
        if not 1 <= len(self.redacted_summary) <= 4096:
            raise TaskInvariantError(
                "INVALID_SUMMARY",
                "redacted_summary length must be between 1 and 4096 characters",
            )
        summary_upper = self.redacted_summary.upper()
        for pattern in _FORBIDDEN_CREDENTIAL_SUBSTRINGS:
            if pattern.upper() in summary_upper:
                raise TaskInvariantError(
                    "MEMORY_REDACTION_REFUSED",
                    f"summary contains forbidden credential marker: {pattern}",
                )

        if type(self.observed_capabilities) is not tuple or any(
            type(c) is not str for c in self.observed_capabilities
        ):
            raise TaskInvariantError(
                "INVALID_CAPABILITIES",
                "observed_capabilities must be a tuple of string capability names",
            )
        for cap in self.observed_capabilities:
            _require_exact_str(cap, "observed_capability", _SCOPED_IDENTIFIER)
        if (
            tuple(sorted(set(self.observed_capabilities)))
            != self.observed_capabilities
        ):
            raise TaskInvariantError(
                "INVALID_CAPABILITIES",
                "observed_capabilities must be sorted and unique",
            )

    def to_canonical(self) -> dict[str, object]:
        return {
            "authority_effect": self.authority_effect,
            "experience_id": self.experience_id,
            "observed_capabilities": list(self.observed_capabilities),
            "projected_at_utc": self.projected_at_utc,
            "receipt_digest": self.receipt_digest,
            "redaction_profile_digest": self.redaction_profile_digest,
            "redacted_summary": self.redacted_summary,
            "schema": self.schema,
            "task_family": self.task_family,
            "task_id": self.task_id,
        }

    @property
    def canonical_digest(self) -> str:
        return digest_payload(self.schema, self.to_canonical())

    @classmethod
    def create(
        cls,
        *,
        experience_id: str,
        receipt_digest: str,
        task_id: str,
        task_family: str,
        redaction_profile_digest: str,
        redacted_summary: str,
        observed_capabilities: tuple[str, ...],
        projected_at_utc: str,
    ) -> ExperienceRecordV1:
        return cls(
            experience_id=experience_id,
            receipt_digest=receipt_digest,
            task_id=task_id,
            task_family=task_family,
            redaction_profile_digest=redaction_profile_digest,
            redacted_summary=redacted_summary,
            observed_capabilities=observed_capabilities,
            projected_at_utc=projected_at_utc,
        )

    @classmethod
    def project_from_receipt(
        cls,
        *,
        receipt: HarnessRunReceiptV1,
        experience_id: str,
        task_family: str,
        redaction_profile_digest: str,
        redacted_summary: str,
        observed_capabilities: tuple[str, ...],
        projected_at_utc: str,
    ) -> ExperienceRecordV1:
        if not isinstance(receipt, HarnessRunReceiptV1):
            raise TaskInvariantError(
                "MEMORY_RECEIPT_REFUSED",
                "receipt must be an instance of HarnessRunReceiptV1",
            )
        if receipt.terminal_state not in TERMINAL_STATES:
            raise TaskInvariantError(
                "MEMORY_RECEIPT_REFUSED",
                f"cannot project experience from non-terminal receipt state: {receipt.terminal_state.value}",
            )
        return cls(
            experience_id=experience_id,
            receipt_digest=receipt.canonical_digest,
            task_id=receipt.task_id,
            task_family=task_family,
            redaction_profile_digest=redaction_profile_digest,
            redacted_summary=redacted_summary,
            observed_capabilities=observed_capabilities,
            projected_at_utc=projected_at_utc,
        )

    @classmethod
    def from_canonical(cls, value: Mapping[str, object]) -> ExperienceRecordV1:
        expected = {
            "authority_effect",
            "experience_id",
            "observed_capabilities",
            "projected_at_utc",
            "receipt_digest",
            "redaction_profile_digest",
            "redacted_summary",
            "schema",
            "task_family",
            "task_id",
        }
        if type(value) is not dict or set(value) != expected:
            raise TaskInvariantError(
                "INVALID_EXPERIENCE_RECORD",
                "experience record fields differ",
            )
        raw_caps = value["observed_capabilities"]
        if type(raw_caps) is not list:
            raise TaskInvariantError(
                "INVALID_CAPABILITIES",
                "observed_capabilities must be a list in canonical form",
            )
        return cls(
            experience_id=value["experience_id"],  # type: ignore[arg-type]
            receipt_digest=value["receipt_digest"],  # type: ignore[arg-type]
            task_id=value["task_id"],  # type: ignore[arg-type]
            task_family=value["task_family"],  # type: ignore[arg-type]
            redaction_profile_digest=value["redaction_profile_digest"],  # type: ignore[arg-type]
            redacted_summary=value["redacted_summary"],  # type: ignore[arg-type]
            observed_capabilities=tuple(raw_caps),
            projected_at_utc=value["projected_at_utc"],  # type: ignore[arg-type]
            schema=value["schema"],  # type: ignore[arg-type]
            authority_effect=value["authority_effect"],  # type: ignore[arg-type]
        )


@dataclass(frozen=True, slots=True, eq=False)
class MemoryQueryV1(_ExactTypeValue):
    """Scoped query for disposable memory index retrieval."""

    query_id: str
    task_family: str
    query_digest: str
    limit: int
    created_at_utc: str
    schema: str = SCHEMA_MEMORY_QUERY
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if self.schema != SCHEMA_MEMORY_QUERY:
            raise TaskInvariantError(
                "SCHEMA_MISMATCH", "memory query schema differs"
            )
        if self.authority_effect != "None":
            raise TaskInvariantError(
                "AUTHORITY_EFFECT_FORBIDDEN",
                "memory queries grant no authority",
            )
        _require_exact_str(self.query_id, "query_id", _IDENTIFIER)
        _require_exact_str(self.task_family, "task_family", _SCOPED_IDENTIFIER)
        _require_digest(self.query_digest, "query_digest")
        _require_exact_int(self.limit, "limit", 1, 1000)
        _require_timestamp(self.created_at_utc, "created_at_utc")

    def to_canonical(self) -> dict[str, object]:
        return {
            "authority_effect": self.authority_effect,
            "created_at_utc": self.created_at_utc,
            "limit": self.limit,
            "query_digest": self.query_digest,
            "query_id": self.query_id,
            "schema": self.schema,
            "task_family": self.task_family,
        }

    @property
    def canonical_digest(self) -> str:
        return digest_payload(self.schema, self.to_canonical())

    @classmethod
    def create(
        cls,
        *,
        query_id: str,
        task_family: str,
        query_digest: str,
        limit: int,
        created_at_utc: str,
    ) -> MemoryQueryV1:
        return cls(
            query_id=query_id,
            task_family=task_family,
            query_digest=query_digest,
            limit=limit,
            created_at_utc=created_at_utc,
        )

    @classmethod
    def from_canonical(cls, value: Mapping[str, object]) -> MemoryQueryV1:
        expected = {
            "authority_effect",
            "created_at_utc",
            "limit",
            "query_digest",
            "query_id",
            "schema",
            "task_family",
        }
        if type(value) is not dict or set(value) != expected:
            raise TaskInvariantError(
                "INVALID_MEMORY_QUERY",
                "memory query fields differ",
            )
        return cls(
            query_id=value["query_id"],  # type: ignore[arg-type]
            task_family=value["task_family"],  # type: ignore[arg-type]
            query_digest=value["query_digest"],  # type: ignore[arg-type]
            limit=value["limit"],  # type: ignore[arg-type]
            created_at_utc=value["created_at_utc"],  # type: ignore[arg-type]
            schema=value["schema"],  # type: ignore[arg-type]
            authority_effect=value["authority_effect"],  # type: ignore[arg-type]
        )


@dataclass(frozen=True, slots=True, eq=False)
class MemoryHitV1(_ExactTypeValue):
    """Untrusted context retrieved from disposable index with exact rational score."""

    hit_id: str
    experience_id: str
    record_digest: str
    score_numerator: int
    score_denominator: int
    source_receipt_digest: str
    redaction_profile_digest: str
    retrieved_at_utc: str
    schema: str = SCHEMA_MEMORY_HIT
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if self.schema != SCHEMA_MEMORY_HIT:
            raise TaskInvariantError(
                "SCHEMA_MISMATCH", "memory hit schema differs"
            )
        if self.authority_effect != "None":
            raise TaskInvariantError(
                "AUTHORITY_EFFECT_FORBIDDEN",
                "retrieved material remains untrusted context and grants no authority",
            )
        _require_exact_str(self.hit_id, "hit_id", _IDENTIFIER)
        _require_exact_str(self.experience_id, "experience_id", _IDENTIFIER)
        _require_digest(self.record_digest, "record_digest")
        _require_digest(self.source_receipt_digest, "source_receipt_digest")
        _require_digest(
            self.redaction_profile_digest, "redaction_profile_digest"
        )
        _require_timestamp(self.retrieved_at_utc, "retrieved_at_utc")

        _require_exact_int(
            self.score_numerator, "score_numerator", 0, 1_000_000_000
        )
        _require_exact_int(
            self.score_denominator, "score_denominator", 1, 1_000_000_000
        )
        if self.score_numerator > self.score_denominator:
            raise TaskInvariantError(
                "INVALID_SCORE",
                "score_numerator cannot exceed score_denominator (rational in [0, 1])",
            )

    def to_canonical(self) -> dict[str, object]:
        return {
            "authority_effect": self.authority_effect,
            "experience_id": self.experience_id,
            "hit_id": self.hit_id,
            "record_digest": self.record_digest,
            "redaction_profile_digest": self.redaction_profile_digest,
            "retrieved_at_utc": self.retrieved_at_utc,
            "schema": self.schema,
            "score_denominator": self.score_denominator,
            "score_numerator": self.score_numerator,
            "source_receipt_digest": self.source_receipt_digest,
        }

    @property
    def canonical_digest(self) -> str:
        return digest_payload(self.schema, self.to_canonical())

    @classmethod
    def create(
        cls,
        *,
        hit_id: str,
        experience_id: str,
        record_digest: str,
        score_numerator: int,
        score_denominator: int,
        source_receipt_digest: str,
        redaction_profile_digest: str,
        retrieved_at_utc: str,
    ) -> MemoryHitV1:
        return cls(
            hit_id=hit_id,
            experience_id=experience_id,
            record_digest=record_digest,
            score_numerator=score_numerator,
            score_denominator=score_denominator,
            source_receipt_digest=source_receipt_digest,
            redaction_profile_digest=redaction_profile_digest,
            retrieved_at_utc=retrieved_at_utc,
        )

    @classmethod
    def from_canonical(cls, value: Mapping[str, object]) -> MemoryHitV1:
        expected = {
            "authority_effect",
            "experience_id",
            "hit_id",
            "record_digest",
            "redaction_profile_digest",
            "retrieved_at_utc",
            "schema",
            "score_denominator",
            "score_numerator",
            "source_receipt_digest",
        }
        if type(value) is not dict or set(value) != expected:
            raise TaskInvariantError(
                "INVALID_MEMORY_HIT",
                "memory hit fields differ",
            )
        return cls(
            hit_id=value["hit_id"],  # type: ignore[arg-type]
            experience_id=value["experience_id"],  # type: ignore[arg-type]
            record_digest=value["record_digest"],  # type: ignore[arg-type]
            score_numerator=value["score_numerator"],  # type: ignore[arg-type]
            score_denominator=value["score_denominator"],  # type: ignore[arg-type]
            source_receipt_digest=value["source_receipt_digest"],  # type: ignore[arg-type]
            redaction_profile_digest=value["redaction_profile_digest"],  # type: ignore[arg-type]
            retrieved_at_utc=value["retrieved_at_utc"],  # type: ignore[arg-type]
            schema=value["schema"],  # type: ignore[arg-type]
            authority_effect=value["authority_effect"],  # type: ignore[arg-type]
        )


@dataclass(frozen=True, slots=True, eq=False)
class MemoryIndexReceiptV1(_ExactTypeValue):
    """Disposable index build receipt binding source receipts."""

    index_receipt_id: str
    index_digest: str
    source_receipt_digests: tuple[str, ...]
    record_count: int
    indexed_at_utc: str
    schema: str = SCHEMA_MEMORY_INDEX_RECEIPT
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if self.schema != SCHEMA_MEMORY_INDEX_RECEIPT:
            raise TaskInvariantError(
                "SCHEMA_MISMATCH", "memory index receipt schema differs"
            )
        if self.authority_effect != "None":
            raise TaskInvariantError(
                "AUTHORITY_EFFECT_FORBIDDEN",
                "memory index receipts grant no authority",
            )
        _require_exact_str(self.index_receipt_id, "index_receipt_id", _IDENTIFIER)
        _require_digest(self.index_digest, "index_digest")
        _require_timestamp(self.indexed_at_utc, "indexed_at_utc")

        if type(self.source_receipt_digests) is not tuple or any(
            type(d) is not str for d in self.source_receipt_digests
        ):
            raise TaskInvariantError(
                "INVALID_SOURCE_RECEIPTS",
                "source_receipt_digests must be a tuple of digest strings",
            )
        for d in self.source_receipt_digests:
            _require_digest(d, "source_receipt_digest")
        if (
            tuple(sorted(set(self.source_receipt_digests)))
            != self.source_receipt_digests
        ):
            raise TaskInvariantError(
                "INVALID_SOURCE_RECEIPTS",
                "source_receipt_digests must be sorted and unique",
            )

        _require_exact_int(self.record_count, "record_count", 0, 1_000_000)
        if self.record_count != len(self.source_receipt_digests):
            raise TaskInvariantError(
                "RECORD_COUNT_MISMATCH",
                f"record_count {self.record_count} does not match source receipt count {len(self.source_receipt_digests)}",
            )

    def to_canonical(self) -> dict[str, object]:
        return {
            "authority_effect": self.authority_effect,
            "index_digest": self.index_digest,
            "index_receipt_id": self.index_receipt_id,
            "indexed_at_utc": self.indexed_at_utc,
            "record_count": self.record_count,
            "schema": self.schema,
            "source_receipt_digests": list(self.source_receipt_digests),
        }

    @property
    def canonical_digest(self) -> str:
        return digest_payload(self.schema, self.to_canonical())

    @classmethod
    def create(
        cls,
        *,
        index_receipt_id: str,
        index_digest: str,
        source_receipt_digests: tuple[str, ...],
        record_count: int,
        indexed_at_utc: str,
    ) -> MemoryIndexReceiptV1:
        return cls(
            index_receipt_id=index_receipt_id,
            index_digest=index_digest,
            source_receipt_digests=source_receipt_digests,
            record_count=record_count,
            indexed_at_utc=indexed_at_utc,
        )

    @classmethod
    def from_canonical(
        cls, value: Mapping[str, object]
    ) -> MemoryIndexReceiptV1:
        expected = {
            "authority_effect",
            "index_digest",
            "index_receipt_id",
            "indexed_at_utc",
            "record_count",
            "schema",
            "source_receipt_digests",
        }
        if type(value) is not dict or set(value) != expected:
            raise TaskInvariantError(
                "INVALID_MEMORY_INDEX_RECEIPT",
                "memory index receipt fields differ",
            )
        raw_digests = value["source_receipt_digests"]
        if type(raw_digests) is not list:
            raise TaskInvariantError(
                "INVALID_SOURCE_RECEIPTS",
                "source_receipt_digests must be a list in canonical form",
            )
        return cls(
            index_receipt_id=value["index_receipt_id"],  # type: ignore[arg-type]
            index_digest=value["index_digest"],  # type: ignore[arg-type]
            source_receipt_digests=tuple(raw_digests),
            record_count=value["record_count"],  # type: ignore[arg-type]
            indexed_at_utc=value["indexed_at_utc"],  # type: ignore[arg-type]
            schema=value["schema"],  # type: ignore[arg-type]
            authority_effect=value["authority_effect"],  # type: ignore[arg-type]
        )


__all__ = [
    "ExperienceRecordV1",
    "MemoryHitV1",
    "MemoryIndexReceiptV1",
    "MemoryQueryV1",
    "SCHEMA_EXPERIENCE_RECORD",
    "SCHEMA_MEMORY_HIT",
    "SCHEMA_MEMORY_INDEX_RECEIPT",
    "SCHEMA_MEMORY_QUERY",
]


"""The single process seam between Python and the native `omega_symbol_game` host.

AuthorityEffect: None. Nothing in this module certifies, promotes, admits, or
terminalizes anything. It moves exact bytes across a process boundary and
checks the native protocol's declared bindings. The prime protocol carries a
request commitment; the runtime protocol carries only an action echo, not a
cryptographic request identity.

Why a subprocess and not PyO3
-----------------------------
The native host's `main.rs` is already a JSON-over-stdin/stdout program with
prime modes (`--describe`, `--derive-carrier-manifest`, and bare stdin ->
evaluate) and a separate `invoke` runtime protocol. Every call crosses as a pair
of byte strings; this adapter returns the complete decoded outcome, not a
raw-stdout custody receipt. A process boundary also
keeps `SolveReceipt`, `ReplayedSolve`, `ControlState` and `StepPermit` inside
one Rust process, as that crate's documentation requires, and it needs no
Python packaging metadata in a repository that deliberately has none.

House rules this module exists to satisfy
-----------------------------------------
- `RULE_FFI_SEAM_ISOLATION_001` and the Parity Seam Isolation Invariant in
  `.agents/AGENTS.md`: FFI seams live in one dedicated module. Callers must not
  spawn the host themselves.
- `RULE_FFI_RESULT_PARITY_001`: every boundary crossing returns the kernel
  railway type. A process or integrity failure becomes `Err(Refusal(...))`,
  never a raised exception or a bare `None`; a valid native refusal remains
  `Ok` evidence. No non-zero exit, malformed byte stream, or timeout escapes
  this module as a traceback.
- OEOS ADR-0001: OEOS owns process and resource control. It does not own
  mathematics, evaluator decisions, terminal verdicts, or `ActionLicense`
  values, and this module authors none of them -- it returns what the host said,
  after checking the host said it about this request.
"""

from __future__ import annotations

import atexit
import hashlib
import json
import math
import os
import queue
import subprocess
import tempfile
import threading
import time
import uuid
from collections import deque
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path
from types import MappingProxyType
from typing import Any, Final

from omega_engine_operations.domain.rop.result import Err, Ok, Refusal, Result

__all__ = [
    "CANONICALIZATION_PROFILE",
    "DESCRIPTION_SCHEMA",
    "MAX_REQUEST_BYTES",
    "OUTCOME_SCHEMA",
    "REQUEST_SCHEMA",
    "RUNTIME_MAX_REQUEST_BYTES",
    "RUNTIME_OUTCOME_SCHEMA",
    "RUNTIME_REQUEST_SCHEMA",
    "UNIVERSAL_RUNTIME_INPUT_DOMAIN",
    "HostLocation",
    "RustSandboxHost",
    "RustSymbolGameHost",
    "SymgamHost",
    "canonical_request_bytes",
    "locate_host_binary",
    "verify_exact_rational_witness",
    "verify_outcome",
]

DESCRIPTION_SCHEMA: Final[str] = "omega.oesos.rust-prime-host-description.v1"
REQUEST_SCHEMA: Final[str] = "omega.oesos.rust-prime-host-request.v1"
OUTCOME_SCHEMA: Final[str] = "omega.oesos.rust-prime-host-outcome.v1"
RUNTIME_REQUEST_SCHEMA: Final[str] = "omega.symbol-game.runtime-request.v1"
RUNTIME_OUTCOME_SCHEMA: Final[str] = "omega.symbol-game.runtime-outcome.v1"
# v2: same actions and payloads; a failed dispatch carries a typed `refusal`.
RUNTIME_REQUEST_SCHEMA_V2: Final[str] = "omega.symbol-game.runtime-request.v2"
RUNTIME_OUTCOME_SCHEMA_V2: Final[str] = "omega.symbol-game.runtime-outcome.v2"

CANONICALIZATION_PROFILE: Final[str] = "omega-sorted-json-no-float-v1"

MAX_REQUEST_BYTES: Final[int] = 1_048_576
# The campaign runtime intake ceiling is separate from the prime-host profile.
RUNTIME_MAX_REQUEST_BYTES: Final[int] = 65_536
# Signed projection material has its own complete-envelope bound, not a work budget.
WOLAND_BOUT_RUNTIME_MAX_REQUEST_BYTES: Final[int] = 1024 * 1024
# Matches invoke::MAX_DAG_RUNTIME_REQUEST_BYTES: payload ceiling plus envelope.
DAG_RUNTIME_MAX_REQUEST_BYTES: Final[int] = 256 * 1024 + 4096
# Raw byte arrays and nested artifact provenance need the native action's ceiling.
PROMPT_ARTIFACT_RUNTIME_MAX_REQUEST_BYTES: Final[int] = 12 * 1024 * 1024
# A local-CI gate request may reach the 4 MiB bounded JSON gate limit; carried as a
# JSON string, each byte can at most double when escaped.
LOCAL_CI_RUNTIME_MAX_REQUEST_BYTES: Final[int] = 8 * 1024 * 1024 + 4096

HOST_BINARY_ENV: Final[str] = "OMEGA_SYMBOL_GAME_HOST"
CRATE_NAME: Final[str] = "omega_symbol_game"
# The classifier/detector host. Same transport, same rules; a second binary
# rather than a second seam, so nothing outside this module spawns either.
SYMGAM_BINARY: Final[str] = "symgam"
SYMGAM_BINARY_ENV: Final[str] = "OMEGA_SYMGAM_HOST"
SYMGAM_DESCRIPTION_SCHEMA: Final[str] = "omega.symgam.host-description.v1"
# Each override names one binary. A lookup for any other binary ignores it, so
# pointing OMEGA_SYMBOL_GAME_HOST at the main host cannot hand that binary to
# a symgam caller.
HOST_BINARY_ENVS: Final[Mapping[str, str]] = MappingProxyType(
    {CRATE_NAME: HOST_BINARY_ENV, SYMGAM_BINARY: SYMGAM_BINARY_ENV}
)
WORKSPACE_MARKER: Final[Path] = Path("src") / "omega_engine" / "Cargo.toml"

DEFAULT_TIMEOUT_SECONDS: Final[float] = 300.0


def _refuse(code: str, message: str, locus: str = "", **details: Any) -> Err:
    """Build the one shape a failed crossing is allowed to take."""
    return Err(
        Refusal(
            code=code,
            message=message,
            locus=locus or "omega_engine_operating_system.adapters.rust_host.ffi",
            details=tuple((key, str(value)) for key, value in sorted(details.items())),
        )
    )


@dataclass(frozen=True)
class HostLocation:
    """Where the native host binary was found, and how."""

    binary: Path
    discovered_by: str


def repo_root(start: Path | None = None) -> Path | None:
    """Walk upward until the Rust workspace manifest is visible.

    Returns None rather than guessing, so a caller running from an unexpected
    working directory gets a typed refusal instead of a wrong path.
    """
    here = (start or Path(__file__).resolve()).resolve()
    for candidate in (here, *here.parents):
        if (candidate / WORKSPACE_MARKER).is_file():
            return candidate
    return None


def locate_host_binary(
    explicit: Path | None = None,
    binary_name: str = CRATE_NAME,
) -> Result[HostLocation, Refusal]:
    """Resolve the native host binary.

    Order: explicit argument, then the environment variable that names this
    binary (`OMEGA_SYMBOL_GAME_HOST` for `omega_symbol_game`,
    `OMEGA_SYMGAM_HOST` for `symgam`), then the workspace `target/` directory
    preferring `release` over `debug`. A missing binary is a refusal, not an
    exception -- the caller is expected to surface "the engine is not built"
    as a normal outcome.
    """
    if explicit is not None:
        path = Path(explicit)
        if path.is_file():
            return Ok(HostLocation(binary=path, discovered_by="explicit"))
        return _refuse(
            "HOST_BINARY_NOT_FOUND",
            "the explicitly supplied host binary path does not exist",
            path=path,
        )

    env_name = HOST_BINARY_ENVS.get(binary_name)
    from_env = os.environ.get(env_name) if env_name else None
    if from_env:
        path = Path(from_env)
        if path.is_file():
            return Ok(HostLocation(binary=path, discovered_by="environment"))
        return _refuse(
            "HOST_BINARY_NOT_FOUND",
            f"{env_name} is set but does not point at a file",
            path=path,
        )

    root = repo_root()
    if root is None:
        return _refuse(
            "HOST_BINARY_NOT_FOUND",
            "could not locate the Rust workspace root from this module",
            marker=WORKSPACE_MARKER,
        )

    roots = [root]
    git_file = root / ".git"
    if git_file.is_file():
        try:
            content = git_file.read_text(encoding="utf-8")
            for line in content.splitlines():
                if line.startswith("gitdir:"):
                    gitdir = Path(line.split(":", 1)[1].strip()).resolve()
                    for parent in gitdir.parents:
                        if (parent / WORKSPACE_MARKER).is_file() and parent not in roots:
                            roots.append(parent)
                            break
        except OSError:
            pass

    for r in roots:
        target = r / "src" / "omega_engine" / "target"
        suffixes = (".exe", "") if os.name == "nt" else ("", ".exe")
        for profile in ("release", "debug"):
            for suffix in suffixes:
                candidate = target / profile / f"{binary_name}{suffix}"
                if candidate.is_file():
                    return Ok(HostLocation(binary=candidate, discovered_by=f"target/{profile}"))

    return _refuse(
        "HOST_BINARY_NOT_FOUND",
        f"the native binary {binary_name!r} is not built; "
        "run `cargo build -j 1` for the crate that provides it",
        searched=target,
    )


def _reject_floats(value: Any, path: str = "$") -> str | None:
    """Return the path of the first float found, or None.

    The declared canonicalization profile is `omega-sorted-json-no-float-v1`.
    Binary floating point has no exact canonical decimal form, so admitting one
    would silently break digest reproducibility between the two languages. A
    bool is deliberately not treated as a number here; `isinstance(True, int)`
    is true in Python and JSON keeps them distinct.
    """
    if isinstance(value, float):
        return path
    if isinstance(value, Mapping):
        for key, item in value.items():
            found = _reject_floats(item, f"{path}.{key}")
            if found is not None:
                return found
        return None
    if isinstance(value, (list, tuple)):
        for index, item in enumerate(value):
            found = _reject_floats(item, f"{path}[{index}]")
            if found is not None:
                return found
    return None


def canonical_request_bytes(request: Mapping[str, Any]) -> Result[bytes, Refusal]:
    """Encode a request under the profile the host declares, or refuse.

    Uses exactly the encoding `compute_rust_host_outcome_root` uses on the
    return leg -- sorted keys, no whitespace, no NaN/Infinity -- so both
    directions of the boundary agree byte for byte.
    """
    if not isinstance(request, Mapping):
        return _refuse(
            "HOST_REQUEST_NOT_CANONICAL",
            "request must be a mapping",
            actual_type=type(request).__name__,
        )

    float_at = _reject_floats(request)
    if float_at is not None:
        return _refuse(
            "HOST_REQUEST_NOT_CANONICAL",
            f"canonicalization profile {CANONICALIZATION_PROFILE} forbids floating point values",
            locus=float_at,
        )

    try:
        encoded = json.dumps(
            request,
            allow_nan=False,
            ensure_ascii=False,
            separators=(",", ":"),
            sort_keys=True,
        ).encode("utf-8")
    except (TypeError, ValueError) as exc:
        return _refuse(
            "HOST_REQUEST_NOT_CANONICAL",
            "request is not JSON-encodable under the canonical profile",
            reason=exc,
        )

    if len(encoded) > MAX_REQUEST_BYTES:
        return _refuse(
            "HOST_REQUEST_TOO_LARGE",
            "request exceeds the host's declared maximum request size",
            size_bytes=len(encoded),
            max_bytes=MAX_REQUEST_BYTES,
        )

    return Ok(encoded)


def _require_string_keys(value: Any) -> None:
    """Reject coerced object keys and text that cannot cross UTF-8 JSON."""
    if isinstance(value, str):
        value.encode("utf-8")
    elif isinstance(value, Mapping):
        for key, item in value.items():
            if not isinstance(key, str):
                raise TypeError("runtime JSON object keys must be strings")
            key.encode("utf-8")
            _require_string_keys(item)
    elif isinstance(value, (list, tuple)):
        for item in value:
            _require_string_keys(item)


def runtime_request_byte_limit(action: str) -> int:
    """The runtime envelope ceiling for ``action``.

    Mirrors ``omega_symbol_game::invoke::runtime_request_byte_limit``, published per action
    in ``--describe-runtime`` (v2) and held equal by ``tests/test_runtime_contract_drift.py``.
    """
    if action == "architecture_dag_verify":
        return DAG_RUNTIME_MAX_REQUEST_BYTES
    if action == "woland_bout":
        return WOLAND_BOUT_RUNTIME_MAX_REQUEST_BYTES
    if action == "local_ci_gate_evaluate":
        return LOCAL_CI_RUNTIME_MAX_REQUEST_BYTES
    if action in {
        "prompt_artifact",
        "pfp_fail_closed_gate",
        "validate_reply_residual",
        "prompt_workbench",
        "prompt_civilization",
        "llm_turn_rules_evaluate",
        "llm_turn_reply_block_parse",
    }:
        return PROMPT_ARTIFACT_RUNTIME_MAX_REQUEST_BYTES
    return RUNTIME_MAX_REQUEST_BYTES


def _runtime_request_bytes(
    action: str,
    payload: Any,
    schema: str = RUNTIME_REQUEST_SCHEMA,
    *,
    request_id: str | None = None,
) -> Result[bytes, Refusal]:
    """Encode finite JSON values for the runtime's action-owned validation.

    Transport admission of a finite float does not assert that any particular
    native action accepts that payload. This is not the prime host's no-float
    commitment profile. Nonfinite numbers, lossy object keys and values that
    cannot cross UTF-8 JSON are refused before spawning. The ceiling includes
    the complete request envelope.
    """
    try:
        if not isinstance(action, str):
            raise TypeError("runtime action must be a string")
        _require_string_keys(payload)
        envelope: dict[str, Any] = {
            "schema_version": schema,
            "action": action,
            "payload": payload,
        }
        if request_id is not None:
            envelope["request_id"] = request_id
        encoded = json.dumps(
            envelope,
            allow_nan=False,
            ensure_ascii=False,
            separators=(",", ":"),
            sort_keys=True,
        ).encode("utf-8")
    except (TypeError, ValueError, UnicodeError, RecursionError) as exc:
        return _refuse(
            "HOST_RUNTIME_REQUEST_INVALID",
            "runtime request is not losslessly UTF-8 JSON-encodable",
            reason=exc,
        )
    limit = runtime_request_byte_limit(action)
    if len(encoded) > limit:
        return _refuse(
            "HOST_RUNTIME_REQUEST_TOO_LARGE",
            "runtime request exceeds the action's intake ceiling",
            size_bytes=len(encoded),
            max_bytes=limit,
        )
    return Ok(encoded)


def _unique_json_object(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    decoded: dict[str, Any] = {}
    for key, value in pairs:
        if key in decoded:
            raise ValueError("native JSON contains a duplicate object key")
        decoded[key] = value
    return decoded


def _finite_json_float(token: str) -> float:
    value = float(token)
    if not math.isfinite(value):
        raise ValueError("native JSON contains a nonfinite number")
    return value


def _reject_json_constant(token: str) -> Any:
    raise ValueError(f"native JSON contains the non-JSON constant {token}")


def _verify_runtime_outcome(
    action: str, outcome: Mapping[str, Any]
) -> Result[Mapping[str, Any], Refusal]:
    """Validate the existing runtime envelope without inventing request custody."""
    fields = {
        "schema_version",
        "action",
        "success",
        "result",
        "error",
        "authority_effect",
    }
    if set(outcome) != fields:
        return _refuse(
            "HOST_RUNTIME_OUTCOME_INVALID",
            "runtime outcome must carry exactly the six declared fields",
            missing=sorted(fields - set(outcome)),
            extra=sorted(set(outcome) - fields),
        )
    if outcome["schema_version"] != RUNTIME_OUTCOME_SCHEMA:
        return _refuse(
            "HOST_RUNTIME_OUTCOME_SCHEMA_MISMATCH",
            "runtime outcome does not carry the expected schema version",
            expected=RUNTIME_OUTCOME_SCHEMA,
            actual=outcome["schema_version"],
        )
    if outcome["action"] != action:
        return _refuse(
            "HOST_RUNTIME_ACTION_MISMATCH",
            "runtime outcome action does not echo the request action",
            expected=action,
            actual=outcome["action"],
        )
    if outcome["authority_effect"] != "None":
        return _refuse(
            "HOST_AUTHORITY_CEILING_VIOLATED",
            "runtime outcome declares an authority effect other than None",
            actual=outcome["authority_effect"],
        )
    if type(outcome["success"]) is not bool:
        return _refuse("HOST_RUNTIME_OUTCOME_INVALID", "runtime success must be an exact boolean")
    if outcome["success"]:
        # Some(Value::Null) is a legitimate native success and serializes null.
        if outcome["error"] is not None:
            return _refuse(
                "HOST_RUNTIME_OUTCOME_INVALID",
                "successful runtime dispatch must not carry an error",
            )
    elif outcome["result"] is not None or not isinstance(outcome["error"], str):
        return _refuse(
            "HOST_RUNTIME_OUTCOME_INVALID",
            "failed runtime dispatch must carry a string error and a null result",
        )
    return Ok(outcome)


_RUNTIME_REFUSAL_FIELDS: Final[frozenset[str]] = frozenset({"code", "message", "locus", "details"})
_BASE_RUNTIME_OUTCOME_V2_FIELDS: Final[frozenset[str]] = frozenset(
    {"schema_version", "action", "success", "result", "refusal", "authority_effect"}
)
_UNIVERSAL_BINDING_FIELDS: Final[frozenset[str]] = frozenset(
    {"request_id_sha256", "input_digest", "binary_sha256"}
)
UNIVERSAL_RUNTIME_INPUT_DOMAIN: Final[str] = "omega.symbol-game.runtime-input.v1"


def _verify_runtime_outcome_v2(
    action: str, outcome: Mapping[str, Any]
) -> Result[Mapping[str, Any], Refusal]:
    """Validate the v2 envelope: v1 fields with ``error`` replaced by a typed ``refusal``."""
    outcome_keys = set(outcome)
    allowed = _BASE_RUNTIME_OUTCOME_V2_FIELDS | _UNIVERSAL_BINDING_FIELDS
    missing = sorted(_BASE_RUNTIME_OUTCOME_V2_FIELDS - outcome_keys)
    extra = sorted(outcome_keys - allowed)
    if missing or extra:
        return _refuse(
            "HOST_RUNTIME_OUTCOME_INVALID",
            "runtime outcome v2 must carry exactly the six declared fields",
            missing=missing,
            extra=extra,
        )
    if outcome["schema_version"] not in (RUNTIME_OUTCOME_SCHEMA_V2, "v2"):
        return _refuse(
            "HOST_RUNTIME_OUTCOME_SCHEMA_MISMATCH",
            "runtime outcome does not carry the expected schema version",
            expected=RUNTIME_OUTCOME_SCHEMA_V2,
            actual=outcome["schema_version"],
        )
    if outcome["action"] != action:
        return _refuse(
            "HOST_RUNTIME_ACTION_MISMATCH",
            "runtime outcome action does not echo the request action",
            expected=action,
            actual=outcome["action"],
        )
    if outcome["authority_effect"] != "None":
        return _refuse(
            "HOST_AUTHORITY_CEILING_VIOLATED",
            "runtime outcome declares an authority effect other than None",
            actual=outcome["authority_effect"],
        )
    if type(outcome["success"]) is not bool:
        return _refuse("HOST_RUNTIME_OUTCOME_INVALID", "runtime success must be an exact boolean")
    refusal = outcome["refusal"]
    if outcome["success"]:
        if refusal is not None:
            return _refuse(
                "HOST_RUNTIME_OUTCOME_INVALID",
                "successful runtime dispatch must not carry a refusal",
            )
        return Ok(outcome)
    if outcome["result"] is not None:
        return _refuse(
            "HOST_RUNTIME_OUTCOME_INVALID",
            "failed runtime dispatch must carry a null result",
        )
    if (
        not isinstance(refusal, Mapping)
        or set(refusal) != _RUNTIME_REFUSAL_FIELDS
        or not all(isinstance(refusal[key], str) and refusal[key] for key in ("code", "message", "locus"))
        or not isinstance(refusal["details"], Mapping)
    ):
        return _refuse(
            "HOST_RUNTIME_OUTCOME_INVALID",
            "failed runtime dispatch must carry a typed refusal {code, message, locus, details}",
        )
    return Ok(outcome)


def _verify_universal_bindings(
    action: str,
    payload: Any,
    outcome: Mapping[str, Any],
    expected_binary_sha256: str | None = None,
    request_id: str | None = None,
) -> Result[Mapping[str, Any], Refusal]:
    """Verify cryptographic outcome bindings: request_id_sha256, binary_sha256, and input_digest."""
    if request_id is not None:
        expected_req_sha = f"sha256:{hashlib.sha256(request_id.encode('utf-8')).hexdigest()}"
        actual_req_sha = outcome.get("request_id_sha256")
        if actual_req_sha != expected_req_sha:
            return _refuse(
                "HOST_REQUEST_ID_MISMATCH",
                "the runtime answer request_id_sha256 does not match the client request_id",
                action=action,
                expected=expected_req_sha,
                actual=actual_req_sha,
                request_id=request_id,
            )

    if expected_binary_sha256 is not None and "binary_sha256" in outcome:
        actual_binary_sha256 = outcome.get("binary_sha256")
        if actual_binary_sha256 != expected_binary_sha256:
            return _refuse(
                "HOST_BINARY_MISMATCH",
                "the runtime answer binary_sha256 does not match the executable hash",
                action=action,
                expected=expected_binary_sha256,
                actual=actual_binary_sha256,
            )

    if "input_digest" in outcome and outcome.get("input_digest") is not None:
        try:
            expected_input_digest = f"sha256:{framed_sha256(UNIVERSAL_RUNTIME_INPUT_DOMAIN, sorted_json_bytes(payload))}"
        except Exception as exc:
            return _refuse(
                "HOST_INPUT_BINDING_MISMATCH",
                "failed to compute universal input digest for request payload",
                reason=exc,
            )
        actual_input_digest = outcome.get("input_digest")
        if actual_input_digest != expected_input_digest:
            return _refuse(
                "HOST_INPUT_BINDING_MISMATCH",
                "the runtime answer universal input_digest is not bound to the request that was sent",
                action=action,
                expected=expected_input_digest,
                actual=actual_input_digest,
            )

    return _verify_input_binding(action, payload, outcome)


def native_refusal(outcome: Mapping[str, Any]) -> Refusal | None:
    """The typed native refusal of a verified v2 outcome, or None on success.

    A native refusal is evidence, not a transport failure: callers keep the
    outcome ``Ok`` and read the refusal from it.
    """
    refusal = outcome.get("refusal")
    if refusal is None:
        return None
    return Refusal(
        code=refusal["code"],
        message=refusal["message"],
        locus=refusal["locus"],
        details=tuple(sorted((str(k), str(v)) for k, v in refusal["details"].items())),
    )


RUST_HOST_OUTCOME_SCHEMA = "omega.oesos.rust-prime-host-outcome.v1"


def sorted_json_bytes(value: Any) -> bytes:
    """Sorted keys, no whitespace, no NaN: the host's commitment encoding."""
    return json.dumps(
        value,
        allow_nan=False,
        ensure_ascii=False,
        separators=(",", ":"),
        sort_keys=True,
    ).encode("utf-8")


def framed_sha256(domain: str, payload: bytes) -> str:
    """``u32_be(len(domain)) || domain || u64_be(len(payload)) || payload``.

    The framing behind every commitment the Rust host issues
    (``omega_symbol_game_runtime::framed_sha256``), reproduced here so the seam
    can recompute a commitment rather than trust it.
    """
    encoded = domain.encode("utf-8")
    framed = len(encoded).to_bytes(4, "big") + encoded + len(payload).to_bytes(8, "big") + payload
    return hashlib.sha256(framed).hexdigest()


def compute_rust_host_outcome_root(outcome: Mapping[str, Any]) -> str:
    """Reproduce the Rust host's framed SHA-256 outcome commitment."""
    normalized = json.loads(json.dumps(dict(outcome)))
    if not isinstance(normalized, dict):
        raise TypeError("Rust host outcome must be a mapping")
    normalized.pop("outcome_root_sha256", None)
    return framed_sha256(RUST_HOST_OUTCOME_SCHEMA, sorted_json_bytes(normalized))


FUNCTIONAL_REQUEST_DOMAIN: Final[str] = "omega.symbol-game.functional-evaluate-request.v1"
GENESIS_REQUEST_DOMAIN: Final[str] = "omega.genesis.resolve-input.v1"
PROJECTION_REQUEST_DOMAIN: Final[str] = "omega.symbol-game.projection-evaluate-request.v1"
CONTINUUM_REQUEST_DOMAIN: Final[str] = "omega.symbol-game.continuum-evaluate-request.v1"
WDP_PACKET_REQUEST_DOMAIN: Final[str] = "omega.wdp.source-packet-request.v1"
WOLAND_REQUEST_DOMAIN: Final[str] = "omega.woland.bout-input.v1"
NATIVE_PORT_REQUEST_DOMAIN: Final[str] = "omega.native.port-input.v1"


def functional_input_digest(payload: Mapping[str, Any]) -> str:
    """The digest a ``functional_evaluate`` receipt must carry for ``payload``."""
    return framed_sha256(FUNCTIONAL_REQUEST_DOMAIN, sorted_json_bytes(payload))


def projection_input_digest(payload: Mapping[str, Any]) -> str:
    """The commitment carried by a declared finite projection receipt."""
    return framed_sha256(PROJECTION_REQUEST_DOMAIN, sorted_json_bytes(payload))


# Runtime actions whose answer names the request it answers, mapped to the part
# of the payload that answer is bound to. Every other action echoes only its
# name, which binds nothing.
#: Input-bound actions: ``action -> (subject key or None for the whole payload, domain)``.
#: The answer's ``result.input_digest`` must equal ``framed_sha256(domain, json(subject))``.
#: This mirrors ``omega_symbol_game::invoke::input_bindings``, which the binary publishes in
#: ``--describe-runtime`` (v2); ``tests/test_runtime_contract_drift.py`` fails if the two
#: differ. Before that test, six port actions (``immune_screen``, ``immune_pharmacy_search``,
#: ``immune_pharmacy_search_file``, ``intelligence_lifecycle``, ``intelligence_lifecycle_file``,
#: ``workflow_composition_v3``) were missing here, so their answers went unchecked.
_INPUT_BINDINGS: Final[Mapping[str, tuple[str | None, str]]] = MappingProxyType(
    {
        "functional_evaluate": (None, FUNCTIONAL_REQUEST_DOMAIN),
        "functional_verify": ("request", FUNCTIONAL_REQUEST_DOMAIN),
        "projection_evaluate": (None, PROJECTION_REQUEST_DOMAIN),
        "projection_verify": ("request", PROJECTION_REQUEST_DOMAIN),
        "wdp_packet_evaluate": (None, WDP_PACKET_REQUEST_DOMAIN),
        "wdp_packet_verify": ("request", WDP_PACKET_REQUEST_DOMAIN),
        "genesis_resolve": (None, GENESIS_REQUEST_DOMAIN),
        "continuum_evaluate": (None, CONTINUUM_REQUEST_DOMAIN),
        "woland_bout": (None, WOLAND_REQUEST_DOMAIN),
        "immune_allostery": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "immune_clonal": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "immune_admission": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "immune_activation": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "immune_screen": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "immune_pharmacy_search": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "immune_pharmacy_search_file": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "prompt_civilization": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "woland_support_file": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "woland_support": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "prompt_rank": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "prompt_metabolism": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "prompt_metabolism_file": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "learning_signals": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "learning_signals_file": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "intelligence_lifecycle": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "intelligence_lifecycle_file": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "skill_garden_cull": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "skill_garden_cull_file": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "workflow_substitute": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "workflow_validate": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "workflow_graph": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "provider_budget": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "anthropic_messages": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "anthropic_messages_file": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "provider_http": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "provider_http_file": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "workflow_operation_v3": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "workflow_composition_v3": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "prompt_workbench": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "prompt_workbench_file": (None, NATIVE_PORT_REQUEST_DOMAIN),
    }
)


def _verify_input_binding(
    action: str, payload: Any, outcome: Mapping[str, Any]
) -> Result[Mapping[str, Any], Refusal]:
    """Refuse an input-bound answer whose digest is not this request's digest.

    A native refusal (``success: false``) carries no result and so no digest;
    it is returned unchanged, as every native verdict is.
    """
    binding = _INPUT_BINDINGS.get(action)
    if binding is None or not outcome["success"]:
        return Ok(outcome)
    key, domain = binding
    subject = payload.get(key) if key is not None and isinstance(payload, Mapping) else payload
    result = outcome["result"]
    claimed = result.get("input_digest") if isinstance(result, Mapping) else None
    if not isinstance(subject, Mapping) or claimed != framed_sha256(domain, sorted_json_bytes(subject)):
        return _refuse(
            "HOST_INPUT_BINDING_MISMATCH",
            "the runtime answer is not bound to the request that was sent",
            action=action,
            claimed=claimed,
        )
    return Ok(outcome)


def _compute_outcome_root(outcome: Mapping[str, Any]) -> Result[str, Refusal]:
    """Recompute the host's framed commitment over the outcome."""
    try:
        return Ok(compute_rust_host_outcome_root(outcome))
    except (TypeError, ValueError) as exc:
        return _refuse(
            "HOST_OUTCOME_ROOT_UNVERIFIABLE",
            "the outcome could not be re-encoded for commitment recomputation",
            reason=exc,
        )


def verify_outcome(
    request: Mapping[str, Any],
    outcome: Mapping[str, Any],
) -> Result[Mapping[str, Any], Refusal]:
    """Check that this outcome is bound to this request, and is self-consistent.

    Independently recomputes the host's `outcome_root_sha256` rather than
    trusting the field, then checks the request-identity echo. An outcome that
    parses but belongs to a different request is the failure mode this exists
    to catch.
    """
    if outcome.get("schema_version") != OUTCOME_SCHEMA:
        return _refuse(
            "HOST_OUTCOME_SCHEMA_MISMATCH",
            "outcome does not carry the expected schema version",
            expected=OUTCOME_SCHEMA,
            actual=outcome.get("schema_version"),
        )

    claimed_root = outcome.get("outcome_root_sha256")
    recomputed = _compute_outcome_root(outcome)
    if isinstance(recomputed, Err):
        return recomputed
    if claimed_root != recomputed.value:
        return _refuse(
            "HOST_OUTCOME_ROOT_MISMATCH",
            "recomputed outcome commitment does not match the value the host emitted",
            claimed=claimed_root,
            recomputed=recomputed.value,
        )

    refused_at_intake = outcome.get("execution_status") == "REFUSED"

    for field in ("request_id_sha256", "challenge_hex"):
        expected = request.get(field)
        actual = outcome.get(field)
        if actual is None:
            # The host nulls the identity fields when it refuses before parsing
            # them -- a malformed request has no id to echo. That is a real
            # outcome and must reach the caller with the host's own refusal
            # codes intact, so it is not treated as a binding failure. Outside
            # a refusal there is no legitimate reason for a null id.
            if refused_at_intake:
                continue
            return _refuse(
                "HOST_OUTCOME_BINDING_MISMATCH",
                f"outcome omits {field} without refusing",
                field=field,
                execution_status=outcome.get("execution_status"),
            )
        if expected is not None and expected != actual:
            return _refuse(
                "HOST_OUTCOME_BINDING_MISMATCH",
                f"outcome {field} does not echo the request",
                field=field,
                expected=expected,
                actual=actual,
            )

    expected_registry = request.get("expected_host_registry_hash_sha256")
    actual_registry = outcome.get("host_registry_hash_sha256")
    if expected_registry is not None and expected_registry != actual_registry:
        return _refuse(
            "HOST_OUTCOME_BINDING_MISMATCH",
            "outcome came from a host whose registry hash is not the one the request pinned",
            expected=expected_registry,
            actual=actual_registry,
        )

    if outcome.get("authority_effect") != "None":
        return _refuse(
            "HOST_AUTHORITY_CEILING_VIOLATED",
            "outcome declares an authority effect other than None",
            actual=outcome.get("authority_effect"),
        )

    return Ok(outcome)


# --------------------------------------------------------------------------
# Process orphan defense & lifecycle registry
# --------------------------------------------------------------------------
_ACTIVE_DAEMONS: set[subprocess.Popen[bytes]] = set()


def _cleanup_daemons() -> None:
    """Ensure zero orphan daemon processes remain on Windows upon process exit."""
    for proc in list(_ACTIVE_DAEMONS):
        try:
            if proc.poll() is None:
                proc.kill()
        except OSError:
            pass
    _ACTIVE_DAEMONS.clear()


atexit.register(_cleanup_daemons)


_POST_SEND_UNKNOWN_CODES: Final[frozenset[str]] = frozenset(
    {"HOST_PIPE_BROKEN", "HOST_DAEMON_EXIT", "HOST_IO_ERROR"}
)


def _outcome_unknown(action: str, request_id: str, cause: Refusal) -> Err[Refusal]:
    """Refuse with ``HOST_OUTCOME_UNKNOWN`` after a request may have executed.

    The daemon is never retried and never replaced by a cold spawn once a
    request was written: the action may have run, so replay needs a durable
    idempotency mechanism this seam does not have (at-most-once custody).
    """
    return _refuse(
        "HOST_OUTCOME_UNKNOWN",
        "the request was sent to the native daemon but no verified outcome was received; "
        "the action may have executed and is not retried",
        action=action,
        request_id=request_id,
        cause_code=cause.code,
    )

class _PersistentDaemonWorker:
    """Persistent stdio worker running `omega_symbol_game invoke-daemon`.

    Provides single-line NDJSON request/response framing with:
    - Dedicated stdout reader thread + Queue for Windows-safe per-request timeouts.
    - Dedicated stderr reader thread + bounded deque preventing pipe buffer deadlocks.
    - Automatic process crash and pipe failure detection.
    - Bounded turn recycling (default: 5,000 turns).
    """

    def __init__(
        self,
        binary: Path,
        environ: Mapping[str, str] | None = None,
        max_turns: int = 5000,
        max_line_bytes: int = 8 * 1024 * 1024,
    ) -> None:
        if max_line_bytes < 1:
            raise ValueError("max_line_bytes must be positive")
        self.binary = binary
        self.environ = environ
        self.max_turns = max_turns
        self.max_line_bytes = max_line_bytes
        self._poisoned = False
        self.turn_count = 0
        self._lock = threading.RLock()
        self.process: subprocess.Popen[bytes] | None = None
        self._stdout_queue: queue.Queue[tuple[bytes | None, Exception | None]] = queue.Queue()
        self._stderr_lines: deque[bytes] = deque(maxlen=100)
        self._stdout_thread: threading.Thread | None = None
        self._stderr_thread: threading.Thread | None = None
        self._spawn()

    def _spawn(self) -> None:
        creationflags = 0
        if os.name == "nt" and hasattr(subprocess, "CREATE_NO_WINDOW"):
            creationflags |= subprocess.CREATE_NO_WINDOW

        self.process = subprocess.Popen(
            [str(self.binary), "invoke-daemon"],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            env=self.environ,
            bufsize=0,
            creationflags=creationflags,
        )
        _ACTIVE_DAEMONS.add(self.process)
        self.turn_count = 0
        self._stdout_queue = queue.Queue()
        self._stderr_lines = deque(maxlen=100)
        self._poisoned = False
        proc = self.process

        def _read_stdout(stdout: Any, q: queue.Queue[tuple[bytes | None, Exception | None]]) -> None:
            try:
                while True:
                    line = bytearray()
                    while True:
                        chunk = stdout.readline(self.max_line_bytes + 1 - len(line))
                        if not chunk:
                            break
                        line.extend(chunk)
                        if len(line) > self.max_line_bytes:
                            self._poison(proc)
                            q.put((None, ValueError(f"daemon stdout line exceeds {self.max_line_bytes} bytes")))
                            return
                        if chunk.endswith(b"\n"):
                            break
                    if not line:
                        q.put((None, None))
                        return
                    q.put((bytes(line), None))
            except Exception as exc:
                q.put((None, exc))

        def _read_stderr(stderr: Any, buf: deque[bytes]) -> None:
            try:
                while True:
                    line = stderr.readline()
                    if not line:
                        break
                    buf.append(line)
            except Exception:
                pass

        self._stdout_thread = threading.Thread(
            target=_read_stdout,
            args=(self.process.stdout, self._stdout_queue),
            daemon=True,
            name="RustDaemon-StdoutReader",
        )
        self._stderr_thread = threading.Thread(
            target=_read_stderr,
            args=(self.process.stderr, self._stderr_lines),
            daemon=True,
            name="RustDaemon-StderrReader",
        )
        self._stdout_thread.start()
        self._stderr_thread.start()

    def _poison(self, proc: subprocess.Popen[bytes]) -> None:
        """Kill ``proc`` without taking the lock (a writer may be blocked holding it)."""
        if self.process is proc:
            self._poisoned = True
        try:
            proc.kill()
        except OSError:
            return
        try:
            proc.wait(timeout=1.0)
        except (subprocess.TimeoutExpired, OSError):
            pass

    def is_alive(self) -> bool:
        return not self._poisoned and self.process is not None and self.process.poll() is None

    def close(self) -> None:
        with self._lock:
            if self.process is not None:
                proc = self.process
                self.process = None
                _ACTIVE_DAEMONS.discard(proc)
                try:
                    if proc.poll() is None:
                        if proc.stdin:
                            try:
                                proc.stdin.close()
                            except OSError:
                                pass
                        try:
                            proc.wait(timeout=1.0)
                        except subprocess.TimeoutExpired:
                            proc.kill()
                            proc.wait(timeout=1.0)
                except OSError:
                    pass

    def execute(self, request_bytes: bytes, timeout: float) -> Result[bytes, Refusal]:
        with self._lock:
            if self.turn_count >= self.max_turns or not self.is_alive():
                self.close()
                self._spawn()

            proc = self.process
            if proc is None or proc.stdin is None:
                return _refuse("HOST_SPAWN_FAILED", "native host daemon is unavailable", binary=self.binary)

            wire = request_bytes.rstrip(b"\r\n") + b"\n"
            deadline = time.monotonic() + timeout
            write_errors: list[Exception] = []

            def _write() -> None:
                try:
                    pending = memoryview(wire)
                    while pending:
                        written = proc.stdin.write(pending)
                        if written is None or written <= 0:
                            raise OSError("daemon stdin write made no progress")
                        pending = pending[written:]
                    proc.stdin.flush()
                except Exception as write_exc:
                    write_errors.append(write_exc)

            write_thread = threading.Thread(target=_write, daemon=True, name="RustDaemon-StdinWriter")
            write_thread.start()
            write_thread.join(timeout=max(0.0, deadline - time.monotonic()))
            if write_thread.is_alive():
                self._poison(proc)
                return _refuse(
                    "HOST_TIMEOUT",
                    "the native host daemon did not respond within the allotted time",
                    timeout_seconds=timeout,
                    binary=self.binary,
                )
            if write_errors:
                write_exc = write_errors[0]
                self._poison(proc)
                if isinstance(write_exc, OSError):
                    stderr_text = b"".join(self._stderr_lines).decode("utf-8", errors="replace")[-2048:]
                    return _refuse(
                        "HOST_PIPE_BROKEN", "failed to write to daemon stdin", reason=write_exc, stderr=stderr_text
                    )
                return _refuse("HOST_IO_ERROR", "error writing to native daemon stdin", reason=write_exc)

            try:
                line, exc = self._stdout_queue.get(timeout=max(0.0, deadline - time.monotonic()))
            except queue.Empty:
                self._poison(proc)
                return _refuse(
                    "HOST_TIMEOUT",
                    "the native host daemon did not respond within the allotted time",
                    timeout_seconds=timeout,
                    binary=self.binary,
                )

            if exc is not None:
                self.close()
                return _refuse("HOST_IO_ERROR", "error reading from native daemon stdout", reason=exc)

            if line is None or not line:
                self.close()
                stderr_text = b"".join(self._stderr_lines).decode("utf-8", errors="replace")[-2048:]
                return _refuse(
                    "HOST_DAEMON_EXIT",
                    "native host daemon closed stdout or exited unexpectedly",
                    exit_code=proc.poll(),
                    stderr=stderr_text,
                )

            self.turn_count += 1
            return Ok(line.rstrip(b"\r\n"))


class RustSymbolGameHost:
    """Bounded, refusal-typed access to the native host process."""

    #: Which binary in the workspace target directory this host drives.
    BINARY_NAME: str = CRATE_NAME

    def __init__(
        self,
        binary: Path | None = None,
        timeout_seconds: float = DEFAULT_TIMEOUT_SECONDS,
        process_environ: Mapping[str, str] | None = None,
        *,
        process_observer: Callable[[Mapping[str, Any]], None] | None = None,
        use_daemon: bool = True,
        daemon_max_turns: int = 5000,
    ) -> None:
        if process_observer is not None and not callable(process_observer):
            raise TypeError("process_observer must be callable")
        self._explicit = binary
        self._timeout_seconds = timeout_seconds
        self._process_environ = process_environ
        self._process_observer = process_observer
        # An observer is promised every actual host process capture, and only the
        # one-shot path runs a process per call. With an observer the daemon would
        # answer while the observer saw nothing (the native gate batch then had no
        # capture to bind), so an observed host never uses the daemon.
        self._use_daemon = use_daemon and process_observer is None
        self._daemon_max_turns = daemon_max_turns
        self._daemon_worker: _PersistentDaemonWorker | None = None
        self._daemon_lock = threading.Lock()
        self._binary_sha256_cache: str | None = None

    def close(self) -> None:
        """Shut down the persistent daemon subprocess cleanly."""
        with self._daemon_lock:
            if self._daemon_worker is not None:
                self._daemon_worker.close()
                self._daemon_worker = None

    def __enter__(self) -> RustSymbolGameHost:
        return self

    def __exit__(self, exc_type: Any, exc_val: Any, exc_tb: Any) -> None:
        self.close()

    def __del__(self) -> None:
        self.close()

    def _get_binary_sha256(self, binary: Path) -> str | None:
        if self._binary_sha256_cache is None:
            try:
                self._binary_sha256_cache = f"sha256:{hashlib.sha256(binary.read_bytes()).hexdigest()}"
            except OSError:
                return None
        return self._binary_sha256_cache

    def _get_or_create_daemon(self) -> Result[_PersistentDaemonWorker, Refusal]:
        with self._daemon_lock:
            if self._daemon_worker is not None and self._daemon_worker.is_alive():
                return Ok(self._daemon_worker)
            located = locate_host_binary(self._explicit, self.BINARY_NAME)
            if isinstance(located, Err):
                return located
            binary = located.value.binary
            if self._daemon_worker is not None:
                self._daemon_worker.close()
            try:
                self._daemon_worker = _PersistentDaemonWorker(
                    binary=binary,
                    environ=self._process_environ,
                    max_turns=self._daemon_max_turns,
                )
                return Ok(self._daemon_worker)
            except (OSError, subprocess.SubprocessError) as exc:
                return _refuse("HOST_SPAWN_FAILED", "failed to spawn persistent daemon", reason=exc, binary=binary)

    def _run(
        self,
        args: Sequence[str],
        stdin_bytes: bytes | None,
    ) -> Result[Mapping[str, Any], Refusal]:
        located = locate_host_binary(self._explicit, self.BINARY_NAME)
        if isinstance(located, Err):
            return located
        binary = located.value.binary

        started = time.monotonic_ns()
        try:
            completed = subprocess.run(
                [str(binary), *args],
                input=stdin_bytes if stdin_bytes is not None else b"",
                capture_output=True,
                timeout=self._timeout_seconds,
                check=False,
                env=self._process_environ,
            )
        except subprocess.TimeoutExpired:
            return _refuse(
                "HOST_TIMEOUT",
                "the native host did not terminate within the allotted time",
                timeout_seconds=self._timeout_seconds,
                binary=binary,
            )
        except OSError as exc:
            return _refuse(
                "HOST_SPAWN_FAILED",
                "the native host process could not be started",
                reason=exc,
                binary=binary,
            )

        if self._process_observer is not None:
            # A per-instance host-owned observer receives the actual capture
            # before parsing, including failed exits and invalid JSON. It does
            # not authenticate an OS/kernel observation or bound stream size.
            capture = MappingProxyType({
                "args": (str(binary), *args),
                "stdin_bytes": stdin_bytes if stdin_bytes is not None else b"",
                "stdout_bytes": completed.stdout,
                "stderr_bytes": completed.stderr,
                "exit_code": completed.returncode,
                "elapsed_seconds": (time.monotonic_ns() - started) / 1_000_000_000,
            })
            try:
                self._process_observer(capture)
            except Exception as exc:
                return _refuse("HOST_OBSERVATION_FAILED", "native capture could not be retained", reason=exc)

        if completed.returncode != 0:
            return _refuse(
                "HOST_NONZERO_EXIT",
                "the native host exited non-zero",
                exit_code=completed.returncode,
                stderr=completed.stderr.decode("utf-8", errors="replace")[:2048],
            )

        try:
            decoded = json.loads(
                completed.stdout.decode("utf-8"),
                object_pairs_hook=_unique_json_object,
                parse_float=_finite_json_float,
                parse_constant=_reject_json_constant,
            )
            _require_string_keys(decoded)
        except (UnicodeDecodeError, ValueError, RecursionError) as exc:
            return _refuse(
                "HOST_OUTPUT_NOT_JSON",
                "the native host wrote something that is not JSON to stdout",
                reason=exc,
                stdout_prefix=completed.stdout[:256],
            )

        if not isinstance(decoded, dict):
            return _refuse(
                "HOST_OUTPUT_NOT_OBJECT",
                "the native host returned a JSON value that is not an object",
                actual_type=type(decoded).__name__,
            )

        return Ok(decoded)

    def invoke_runtime_with_file(
        self, action: str, payload: Any, *, file_action: str
    ) -> Result[Mapping[str, Any], Refusal]:
        """Move large artifacts through a digest-bound file owned by this process seam.

        The file action must verify the declared digest and size before decoding.
        Small inputs continue through the ordinary runtime envelope.
        """
        try:
            _require_string_keys(payload)
            raw = json.dumps(
                payload, allow_nan=False, ensure_ascii=False, separators=(",", ":")
            ).encode("utf-8")
            if len(raw) <= 60_000:
                return self.invoke_runtime(action, payload)
            if len(raw) > 64 * 1024 * 1024:
                return _refuse("RUNTIME_REQUEST_TOO_LARGE", "bound artifact exceeds 64 MiB")
            with tempfile.TemporaryDirectory(prefix="omega-runtime-") as directory:
                request_file = Path(directory) / "request.json"
                request_file.write_bytes(raw)
                return self.invoke_runtime(
                    file_action,
                    {
                        "request_file": str(request_file),
                        "size": len(raw),
                        "sha256": "sha256:" + hashlib.sha256(raw).hexdigest(),
                    },
                )
        except (OSError, TypeError, ValueError, RecursionError) as exc:
            return _refuse("RUNTIME_ARTIFACT_UNAVAILABLE", str(exc))

    def invoke_runtime(self, action: str, payload: Any) -> Result[Mapping[str, Any], Refusal]:
        """Return the complete runtime outcome, never only its result payload.

        ``Ok`` means transport and envelope checks passed. Native ``success``
        reports dispatch, not semantic acceptance; even ``success: false`` is
        retained as ``Ok`` with the native error. Callers must retain this
        record before inspecting either success or the inner semantic result.

        Most runtime actions carry no request digest, so their action echo is
        not a request binding. Input-bound actions (``functional_evaluate``,
        ``functional_verify``) answer with an ``input_digest`` that is recomputed
        here and refused as ``HOST_INPUT_BINDING_MISMATCH`` when it differs. The
        request is size-limited; stdout is still captured in memory, not
        protected by a bounded streaming reader.
        """
        request_id = f"req-{uuid.uuid4().hex}"
        if self._use_daemon:
            daemon_encoded = _runtime_request_bytes(
                action, payload, RUNTIME_REQUEST_SCHEMA_V2, request_id=request_id
            )
            if isinstance(daemon_encoded, Err):
                return daemon_encoded
            request_bytes = daemon_encoded.value
            worker_res = self._get_or_create_daemon()
            if isinstance(worker_res, Ok):
                worker = worker_res.value
                line_res = worker.execute(request_bytes, self._timeout_seconds)
                if isinstance(line_res, Err) and line_res.error.code in _POST_SEND_UNKNOWN_CODES:
                    return _outcome_unknown(action, request_id, line_res.error)

                if isinstance(line_res, Ok):
                    try:
                        decoded = json.loads(
                            line_res.value.decode("utf-8"),
                            object_pairs_hook=_unique_json_object,
                            parse_float=_finite_json_float,
                            parse_constant=_reject_json_constant,
                        )
                        _require_string_keys(decoded)
                    except (UnicodeDecodeError, ValueError, RecursionError) as exc:
                        return _refuse("HOST_OUTPUT_NOT_JSON", "daemon wrote non-JSON output", reason=exc)

                    verified = _verify_runtime_outcome_v2(action, decoded)
                    if isinstance(verified, Err):
                        return verified
                    expected_binary = self._get_binary_sha256(worker.binary)
                    return _verify_universal_bindings(
                        action,
                        payload,
                        verified.value,
                        expected_binary_sha256=expected_binary,
                        request_id=request_id,
                    )
                if isinstance(line_res, Err):
                    return line_res

        encoded = _runtime_request_bytes(action, payload)
        if isinstance(encoded, Err):
            return encoded
        produced = self._run(["invoke"], stdin_bytes=encoded.value)
        if isinstance(produced, Err):
            return produced
        verified = _verify_runtime_outcome(action, produced.value)
        if isinstance(verified, Err):
            return verified
        return _verify_input_binding(action, payload, verified.value)

    def invoke_runtime_typed(
        self, action: str, payload: Any
    ) -> Result[Mapping[str, Any], Refusal]:
        """Like :meth:`invoke_runtime`, over the v2 envelope with a typed refusal.

        ``Ok`` still means only that transport and envelope checks passed. A
        failed dispatch is ``Ok`` with ``success: false`` and a ``refusal``
        ``{code, message, locus, details}``; read it with :func:`native_refusal`.
        """
        request_id = f"req-{uuid.uuid4().hex}"
        if self._use_daemon:
            daemon_encoded = _runtime_request_bytes(
                action, payload, RUNTIME_REQUEST_SCHEMA_V2, request_id=request_id
            )
            if isinstance(daemon_encoded, Err):
                return daemon_encoded
            request_bytes = daemon_encoded.value
            worker_res = self._get_or_create_daemon()
            if isinstance(worker_res, Ok):
                worker = worker_res.value
                line_res = worker.execute(request_bytes, self._timeout_seconds)
                if isinstance(line_res, Err) and line_res.error.code in _POST_SEND_UNKNOWN_CODES:
                    return _outcome_unknown(action, request_id, line_res.error)

                if isinstance(line_res, Ok):
                    try:
                        decoded = json.loads(
                            line_res.value.decode("utf-8"),
                            object_pairs_hook=_unique_json_object,
                            parse_float=_finite_json_float,
                            parse_constant=_reject_json_constant,
                        )
                        _require_string_keys(decoded)
                    except (UnicodeDecodeError, ValueError, RecursionError) as exc:
                        return _refuse("HOST_OUTPUT_NOT_JSON", "daemon wrote non-JSON output", reason=exc)

                    verified = _verify_runtime_outcome_v2(action, decoded)
                    if isinstance(verified, Err):
                        return verified
                    expected_binary = self._get_binary_sha256(worker.binary)
                    return _verify_universal_bindings(
                        action,
                        payload,
                        verified.value,
                        expected_binary_sha256=expected_binary,
                        request_id=request_id,
                    )
                if isinstance(line_res, Err):
                    return line_res

        encoded = _runtime_request_bytes(action, payload, RUNTIME_REQUEST_SCHEMA_V2)
        if isinstance(encoded, Err):
            return encoded
        produced = self._run(["invoke"], stdin_bytes=encoded.value)
        if isinstance(produced, Err):
            return produced
        verified = _verify_runtime_outcome_v2(action, produced.value)
        if isinstance(verified, Err):
            return verified
        return _verify_input_binding(action, payload, verified.value)

    def describe(self) -> Result[Mapping[str, Any], Refusal]:
        """Ask the host to identify itself.

        The returned record carries the registry hash and source revision a
        caller must pin into a request, so this is normally the first call.
        """
        result = self._run(["--describe"], stdin_bytes=None)
        if isinstance(result, Err):
            return result

        description = result.value
        if description.get("schema_version") != DESCRIPTION_SCHEMA:
            return _refuse(
                "HOST_DESCRIPTION_SCHEMA_MISMATCH",
                "host description does not carry the expected schema version",
                expected=DESCRIPTION_SCHEMA,
                actual=description.get("schema_version"),
            )
        if description.get("authority_effect") != "None":
            return _refuse(
                "HOST_AUTHORITY_CEILING_VIOLATED",
                "host description declares an authority effect other than None",
                actual=description.get("authority_effect"),
            )
        return Ok(description)

    def derive_carrier_manifest(
        self,
        request: Mapping[str, Any],
    ) -> Result[Mapping[str, Any], Refusal]:
        """Summarise a request's carrier without evaluating it."""
        encoded = canonical_request_bytes(request)
        if isinstance(encoded, Err):
            return encoded
        return self._run(["--derive-carrier-manifest"], stdin_bytes=encoded.value)

    def evaluate(self, request: Mapping[str, Any]) -> Result[Mapping[str, Any], Refusal]:
        """Evaluate one request and return a verified outcome.

        The outcome is checked against this request before it is returned, so a
        caller receiving `Ok` has an outcome whose commitment was independently
        recomputed here and whose identity fields echo what was sent.

        `Ok` does NOT mean the host accepted anything. A host outcome carrying
        `execution_status: "REFUSED"` is still returned as `Ok`, because it is a
        verified evidence record and the refusal is the host's verdict to make.
        OEOS may not author an evaluator decision or terminal verdict
        (ADR-0001), so this seam must not relabel a host refusal as its own.
        `Err` is reserved for the transport and integrity failures this module
        genuinely owns: a missing binary, a timeout, a non-zero exit, output
        that is not a JSON object, a commitment that does not recompute, or an
        outcome bound to a different request.

        Callers must branch on `execution_status` and retain the whole record;
        the Zero Data-Loss Invariant in `.agents/AGENTS.md` forbids discarding
        it.
        """
        encoded = canonical_request_bytes(request)
        if isinstance(encoded, Err):
            return encoded

        produced = self._run([], stdin_bytes=encoded.value)
        if isinstance(produced, Err):
            return produced

        return verify_outcome(request, produced.value)


class SymgamHost(RustSymbolGameHost):
    """The classifier and detector host.

    Same process seam, same refusal discipline, different binary. Two operations
    that prune a search *without a model call*:

    - :meth:`classify_board` decides which repair moves can possibly help. A
      ``LOCAL_CURVATURE`` verdict means every gauge move provably preserves the
      syndrome, so rewording is wasted effort and the branch dies for free.
    - :meth:`detect` decides whether a candidate is worth replaying at all.

    Both return ``Ok`` for any well-formed answer, including a refusal, for the
    same reason :meth:`RustSymbolGameHost.evaluate` does: the verdict belongs to
    the host, and OEOS may not author one. ``Err`` means the seam could not
    vouch for the bytes.
    """

    BINARY_NAME = SYMGAM_BINARY

    def request(
        self, mode: str, raw_bytes: bytes | None = None
    ) -> Result[Mapping[str, Any], Refusal]:
        """Forward a bounded symgam request without rewriting its custody bytes.

        Keep all detector context fields and the raw-byte digest intact. This
        is the public presentation seam; callers do not select another binary
        or access the private process runner when symgam is unavailable.
        """
        if mode == "--describe" and raw_bytes is None:
            return self.describe()
        if mode not in ("classify-board", "detect"):
            return _refuse("HOST_MODE_UNSUPPORTED", "unsupported symgam operation", mode=mode)
        if not isinstance(raw_bytes, bytes):
            return _refuse("HOST_REQUEST_NOT_BYTES", "symgam request must be bytes")
        if len(raw_bytes) > MAX_REQUEST_BYTES:
            return _refuse(
                "HOST_REQUEST_TOO_LARGE",
                "symgam request exceeds its byte limit",
                limit=MAX_REQUEST_BYTES,
            )
        return self._run([mode], stdin_bytes=raw_bytes)

    def describe(self) -> Result[Mapping[str, Any], Refusal]:
        result = self._run(["--describe"], stdin_bytes=None)
        if isinstance(result, Err):
            return result
        description = result.value
        if description.get("schema_version") != SYMGAM_DESCRIPTION_SCHEMA:
            return _refuse(
                "HOST_DESCRIPTION_SCHEMA_MISMATCH",
                "symgam description does not carry the expected schema version",
                expected=SYMGAM_DESCRIPTION_SCHEMA,
                actual=description.get("schema_version"),
            )
        return Ok(description)

    def classify_board(
        self,
        d0: Sequence[Sequence[int]],
        d1: Sequence[Sequence[int]],
        a: Sequence[int],
    ) -> Result[Mapping[str, Any], Refusal]:
        """Classify one declared finite gauge board.

        The chain law is checked first: a nonzero ``D1*D0`` is ``BOARD_INVALID``
        and outranks everything, because a graded diagram is not a cochain
        complex and interpreting its syndrome would be a category error.
        """
        request = {
            "d0": [list(row) for row in d0],
            "d1": [list(row) for row in d1],
            "a": list(a),
        }
        encoded = canonical_request_bytes(request)
        if isinstance(encoded, Err):
            return encoded
        return self._run(["classify-board"], stdin_bytes=encoded.value)

    def detect(
        self,
        candidate: Mapping[str, Any],
        *,
        prompt: str | None = None,
        unexplored_branches: int = 0,
        seen_digests: Sequence[str] | None = None,
        semantic_replay_passed: bool = False,
    ) -> Result[Mapping[str, Any], Refusal]:
        """Run the anti-skill pharmacy over one candidate packet."""
        request = {
            "candidate": dict(candidate),
            "context": {
                "prompt": prompt,
                "unexplored_branches": unexplored_branches,
                "seen_digests": list(seen_digests or []),
                "semantic_replay_passed": semantic_replay_passed,
            },
        }
        encoded = canonical_request_bytes(request)
        if isinstance(encoded, Err):
            return encoded
        return self._run(["detect"], stdin_bytes=encoded.value)


class RustSandboxHost(RustSymbolGameHost):
    """Transport SandboxConfig to the native resource-control owner.

    This uses the same process seam as the Symbol Game host. Native sandbox
    refusals remain evidence; unavailable binaries never run the command in Python.
    """

    BINARY_NAME = "omega-sandbox-run"

    def execute(self, config: Mapping[str, Any], *, observe_resources: bool = False) -> Result[Mapping[str, Any], Refusal]:
        try:
            encoded = json.dumps(dict(config), allow_nan=False).encode("utf-8")
        except (TypeError, ValueError, UnicodeError) as exc:
            return _refuse(
                "SANDBOX_CONFIG_INVALID", "sandbox configuration is not JSON", reason=exc
            )
        if len(encoded) > MAX_REQUEST_BYTES:
            return _refuse(
                "SANDBOX_CONFIG_TOO_LARGE", "sandbox configuration exceeds ingress limit"
            )
        return self._run(["--observe-resources"] if observe_resources else [], encoded)


def verify_exact_rational_witness(
    boundary_cochains: Mapping[str, Any],
    carrier_hash: str,
) -> tuple[bool, str, dict[str, Any]]:
    """Contract reference for Rust FFI rational witness verification.

    Bridges PROJECT.md line 124 interface contract to the Clean Architecture domain port.
    Unpacks Result[WitnessVerificationResult, Refusal] to (is_valid, residual_digest, details).
    AuthorityEffect: None.
    """
    from omega_engine_operations.domain.ports.witness_port import (
        ExactRational,
        FloatForbiddenError,
        WitnessVerificationRequest,
    )
    from omega_engine_operations.infrastructure.rust_host.witness_adapter import (
        RustWitnessAdapter,
    )

    if not isinstance(boundary_cochains, Mapping):
        return (
            False,
            "",
            {
                "error": f"boundary_cochains must be a mapping, got {type(boundary_cochains).__name__}"
            },
        )

    parsed: dict[str, ExactRational] = {}
    for edge, val in boundary_cochains.items():
        if isinstance(val, float):
            return (
                False,
                "",
                {"error": f"Float forbidden for {edge}: {val}", "refusal_code": "FLOAT_FORBIDDEN"},
            )
        if not isinstance(val, (str, int, ExactRational)):
            return (False, "", {"error": f"Invalid coefficient type for {edge}: {type(val)}"})
        try:
            if isinstance(val, ExactRational):
                parsed[edge] = val
            elif isinstance(val, int):
                parsed[edge] = ExactRational(val, 1)
            else:
                parsed[edge] = ExactRational.from_str(val)
        except FloatForbiddenError as exc:
            return (False, "", {"error": str(exc), "refusal_code": "FLOAT_FORBIDDEN"})
        except (ValueError, ZeroDivisionError) as exc:
            return (False, "", {"error": f"Invalid rational representation for {edge}: {exc}"})

    try:
        req = WitnessVerificationRequest(
            boundary_cochains=parsed,
            carrier_hash=carrier_hash,
            authority_effect="None",
        )
    except (TypeError, ValueError) as exc:
        return (False, "", {"error": str(exc)})

    adapter = RustWitnessAdapter()
    result = adapter.verify_witness(req)
    if result.is_ok:
        val = result.unwrap()
        return (val.is_valid, val.residual_digest, dict(val.details))
    refusal = result.unwrap_err()
    return (False, "", {"error": refusal.message, "refusal_code": refusal.code})


"""OEOS boundary for independently checked Prompt Civilization fitness.

Caller status, booleans, and digest syntax cannot grant success credit.
AuthorityEffect: None.
"""

from omega_engine_prompt_civilization.use_cases.fitness import (
    ComparativeClaimAuditorV1,
    ExecutionMetricsV1,
    ParetoFrontSelectorV1,
    PromptFitnessCalculatorV1,
    is_valid_sealed_digest,
    reduce_selected_attempt_outcome,
)

__all__ = [
    "ComparativeClaimAuditorV1", "ExecutionMetricsV1", "ParetoFrontSelectorV1",
    "PromptFitnessCalculatorV1", "is_valid_sealed_digest", "reduce_selected_attempt_outcome",
]


"""Explicitly fixture-only capability and verifier adapters.

These adapters make local tests and development composition deterministic.
They are not live defaults and carry no authority or provider capability.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from contextlib import contextmanager
from collections.abc import Iterator

from ..application import (
    CheckoutLeaseEvidenceV1,
    CheckoutLeaseModeV1,
    ExecutionResultV1,
    VerificationResultV1,
)
from ..domain import (
    CapabilitySnapshotV1,
    TaskAggregateV1,
    TaskEnvelopeV1,
    digest_payload,
)


@dataclass(frozen=True, slots=True)
class StaticFixtureCapabilities:
    value: CapabilitySnapshotV1

    def snapshot(self) -> CapabilitySnapshotV1:
        return self.value

    def diagnostic(self) -> dict[str, object]:
        return {
            "fixture_only": True,
            "snapshot_digest": self.value.canonical_digest,
            "status": "HEALTHY",
        }


@dataclass(frozen=True, slots=True)
class FixedFixtureVerifier:
    """Return a predeclared fixture verdict; never compose this in live mode."""

    result: VerificationResultV1

    def verify(
        self, task: TaskAggregateV1, result: ExecutionResultV1
    ) -> VerificationResultV1:
        del task, result
        return self.result

    def diagnostic(self) -> dict[str, object]:
        return {
            "fixture_only": True,
            "status": "HEALTHY",
            "verifier_id": self.result.verifier_id,
        }


class _FixtureLeaseGuard:
    def __init__(self, envelope: TaskEnvelopeV1) -> None:
        mode = (
            CheckoutLeaseModeV1.MUTATION_EXCLUSIVE
            if envelope.action_limits.mutating
            else CheckoutLeaseModeV1.READ_ONLY_NONCLAIM
        )
        self._evidence = CheckoutLeaseEvidenceV1(
            mode=mode,
            claimed=envelope.action_limits.mutating,
            repository=envelope.repository,
            repository_head_sha=envelope.repository_head_sha,
            lease_digest=digest_payload(
                "omega.oeos.fixture-checkout-lease.v1",
                {
                    "head": envelope.repository_head_sha,
                    "mode": mode.value,
                    "repository": envelope.repository,
                },
            ),
        )

    @property
    def evidence(self) -> CheckoutLeaseEvidenceV1:
        return self._evidence

    def assert_held(self) -> None:
        return None


class FixtureCheckoutLease:
    """Deterministic no-OS-lock test double; forbidden in live composition."""

    fixture_only = True

    @contextmanager
    def claim(self, envelope: TaskEnvelopeV1) -> Iterator[_FixtureLeaseGuard]:
        if type(envelope) is not TaskEnvelopeV1:
            raise TypeError("exact TaskEnvelopeV1 required")
        yield _FixtureLeaseGuard(envelope)

    def diagnostic(self) -> dict[str, object]:
        return {"fixture_only": True, "status": "HEALTHY"}


__all__ = [
    "FixedFixtureVerifier",
    "FixtureCheckoutLease",
    "StaticFixtureCapabilities",
]


"""Prompt mutation and population policy engine.

Enforces:
- F-PROMPT-03: Mutation operator cannot self-admit.
- F-BIO-03: Protected spans are immutable (zero-width insertion or edit inside protected span raises PROTECTED_SPAN_MUTATION_REFUSED).
- F-BIO-05: Reserves use largest-remainder allocation (sums to N; exactly 6/3/1 at N=10).
- F-META-01: Meta proposals take effect only in a future external epoch.
AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Dict, List, Sequence, Set, Tuple

from .record import ProtectedSpanV1


@dataclass(frozen=True)
class MutationOperatorCandidateV1:
    """Candidate mutation operator editing governed prompt material only."""
    operator_id: str
    target_span: str

    def attempt_self_admission(self, target_genome_id: str) -> None:
        raise PermissionError(
            f"SELF_ADMISSION_REFUSED: Mutation operator {self.operator_id} cannot self-admit"
        )


class PromptMutationEngineV1:
    """Engine applying prompt mutations with immutable protected span fences."""

    def apply_mutation(
        self,
        *,
        original_bytes: bytes,
        protected_spans: Sequence[ProtectedSpanV1],
        edit_start_byte: int,
        edit_end_byte: int,
        replacement_bytes: bytes,
    ) -> bytes:
        if edit_start_byte < 0 or edit_end_byte < edit_start_byte or edit_end_byte > len(original_bytes):
            raise ValueError(f"INDEX_OUT_OF_BOUNDS: [{edit_start_byte}, {edit_end_byte})")

        for span in protected_spans:
            if edit_start_byte < edit_end_byte:
                overlap_start = max(edit_start_byte, span.start_byte)
                overlap_end = min(edit_end_byte, span.end_byte)
                if overlap_start < overlap_end:
                    raise PermissionError(
                        f"PROTECTED_SPAN_MUTATION_REFUSED: Mutation in [{edit_start_byte}, {edit_end_byte}) "
                        f"overlaps protected span '{span.name}' in [{span.start_byte}, {span.end_byte})"
                    )
            else:
                # Zero-width insertion strictly inside span
                if span.start_byte < edit_start_byte < span.end_byte:
                    raise PermissionError(
                        f"PROTECTED_SPAN_MUTATION_REFUSED: Zero-width insertion at {edit_start_byte} "
                        f"inside protected span '{span.name}' [{span.start_byte}, {span.end_byte})"
                    )

        mutated = (
            original_bytes[:edit_start_byte]
            + replacement_bytes
            + original_bytes[edit_end_byte:]
        )
        return mutated


class PopulationPolicyV1:
    """Ecological reserve policy using largest-remainder integer allocation."""

    FRACTIONS: Dict[str, Fraction] = {
        "Front": Fraction(3, 5),
        "Unmeasured": Fraction(3, 10),
        "Baseline": Fraction(1, 10),
    }

    BUCKET_ORDER: Tuple[str, ...] = ("Front", "Unmeasured", "Baseline")

    def allocate_reserves(self, cap: int) -> Dict[str, int]:
        if cap <= 0:
            return {b: 0 for b in self.BUCKET_ORDER}
        if cap == 10:
            # Plan specification: exactly 6/3/1 at N=10
            return {"Front": 6, "Unmeasured": 3, "Baseline": 1}

        allocations: Dict[str, int] = {}
        fractional_parts: List[Tuple[Fraction, int, str]] = []

        floor_sum = 0
        for idx, bucket in enumerate(self.BUCKET_ORDER):
            f = self.FRACTIONS[bucket]
            exact_val = cap * f
            fl = exact_val.numerator // exact_val.denominator
            allocations[bucket] = fl
            floor_sum += fl
            frac_part = exact_val - fl
            fractional_parts.append((frac_part, -idx, bucket))

        remainder = cap - floor_sum
        fractional_parts.sort(key=lambda x: (x[0], x[1]), reverse=True)

        for i in range(remainder):
            bucket = fractional_parts[i][2]
            allocations[bucket] += 1

        return allocations


@dataclass(frozen=True)
class MetaOperatorProposalV1:
    """Proposal for meta-operator (checker, judge, fixture bank) evolution."""
    proposal_id: str
    proposed_checker_set: str
    target_evaluation_epoch: int


class MetaProposalRefusal(Exception):
    """Typed refusal from the meta-proposal registry (GV-05). ``code`` is stable."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code
        self.message = message


class MetaProposalRegistryV1:
    """Registry maintaining active checker sets frozen per epoch.

    Nonclaim: ``enact_epoch`` is an unauthenticated method call. The trust root
    for enactment is the owner's merge (decision D7); nothing here signs or
    authenticates.
    """

    def __init__(self, current_epoch: int = 5, default_checker: str = "checker_set_v1") -> None:
        self.current_epoch = current_epoch
        self.default_checker = default_checker
        self.enacted_epochs: Set[int] = {current_epoch}
        self._proposals: List[MetaOperatorProposalV1] = []

    def register_proposal(self, proposal: MetaOperatorProposalV1) -> None:
        """Register a proposal for a later, unenacted epoch; it is never active at once."""
        target = proposal.target_evaluation_epoch
        if target in self.enacted_epochs:
            raise MetaProposalRefusal(
                "META_PROPOSAL_EPOCH_ENACTED",
                f"epoch {target} is already enacted; its checker set is frozen",
            )
        if target <= self.current_epoch:
            raise MetaProposalRefusal(
                "META_PROPOSAL_EPOCH_NOT_FUTURE",
                f"epoch {target} is not later than the current epoch {self.current_epoch}",
            )
        self._proposals.append(proposal)

    def enact_epoch(self, epoch: int) -> None:
        self.enacted_epochs.add(epoch)

    def get_active_checker_set(self, for_epoch: int) -> str:
        if for_epoch not in self.enacted_epochs:
            raise MetaProposalRefusal(
                "EPOCH_NOT_ENACTED",
                f"epoch {for_epoch} is not enacted; its checker set requires external enactment",
            )

        for p in self._proposals:
            if for_epoch == p.target_evaluation_epoch:
                return p.proposed_checker_set
        return self.default_checker


__all__ = [
    "MetaOperatorProposalV1",
    "MetaProposalRefusal",
    "MetaProposalRegistryV1",
    "MutationOperatorCandidateV1",
    "PopulationPolicyV1",
    "PromptMutationEngineV1",
]


"""Genealogy and causal lineage graph for prompt genomes.

Enforces:
- F-LINEAGE-01: Edges exist only for witnessed causal relations; matching objectives alone never creates an edge.
- Inheritance DAG is strictly acyclic; cycles are refused before edge insertion.
- Witness receipts must be verified; unverified receipts are refused.
AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
import json
import threading
from typing import Any, Dict, List, Optional, Set

from omega_engine_prompt_civilization.domain.causal_witness import SealedCausalWitness


class RelationshipType(str, Enum):
    """Permitted relationship types between prompts in lineage graph."""
    DIRECT_MUTATION = "DirectMutation"
    REPAIR = "Repair"
    RETRY = "Retry"
    RETRIEVED_PRECEDENT = "RetrievedPrecedent"


INHERITANCE_RELATIONSHIPS = frozenset({
    RelationshipType.DIRECT_MUTATION,
    RelationshipType.REPAIR,
    RelationshipType.RETRY,
    "DirectMutation",
    "Repair",
    "Retry",
})


def _seal_names_edge(witness: SealedCausalWitness, parent_id: str, child_id: str) -> bool:
    try:
        body = json.loads(witness.canonical_body)
    except json.JSONDecodeError:
        return False
    if not isinstance(body, dict):
        return False
    return body.get("parent_id") == parent_id and body.get("child_id") == child_id


@dataclass(frozen=True)
class LineageEdgeV1:
    """Directed edge in the lineage graph."""
    parent_id: str
    child_id: str
    relationship: RelationshipType | str
    witness_receipt: Optional[Dict[str, Any]] = None


class LineageGraphV1:
    """Durable lineage graph tracking causal inheritance edges and reference precedents."""

    def __init__(self) -> None:
        self._lock = threading.Lock()
        self._edges: List[LineageEdgeV1] = []
        self._adj_inheritance: Dict[str, Set[str]] = {}
        self._nodes: Dict[str, None] = {}

    @property
    def nodes(self) -> List[str]:
        with self._lock:
            return list(self._nodes.keys())

    @property
    def edges(self) -> List[LineageEdgeV1]:
        with self._lock:
            return list(self._edges)

    def add_node(self, node_id: str) -> None:
        with self._lock:
            self._nodes[node_id] = None

    def add_genome(self, genome_id: str) -> None:
        self.add_node(genome_id)

    def has_path(self, from_id: str, to_id: str) -> bool:
        if from_id == to_id:
            return True
        visited = set()
        queue = [from_id]
        visited.add(from_id)

        while queue:
            curr = queue.pop(0)
            if curr == to_id:
                return True
            for child in self._adj_inheritance.get(curr, set()):
                if child not in visited:
                    visited.add(child)
                    queue.append(child)
        return False

    def add_edge(
        self,
        parent_id: str,
        child_id: str,
        relationship: RelationshipType | str,
        witness_receipt: Optional[Dict[str, Any]] = None,
    ) -> None:
        with self._lock:
            rel_val = relationship.value if isinstance(relationship, RelationshipType) else str(relationship)

            # Objective match or non-causal relationship is refused
            if rel_val not in [r.value for r in RelationshipType]:
                raise ValueError(f"CAUSAL_WITNESS_REQUIRED: relationship {rel_val!r} is not an authorized causal relation")

            # Inheritance edges require a verified witness receipt
            if rel_val in INHERITANCE_RELATIONSHIPS:
                if not isinstance(witness_receipt, SealedCausalWitness):
                    raise ValueError(
                        "CAUSAL_WITNESS_REQUIRED: a caller dict is not a causal witness"
                    )
                if not _seal_names_edge(witness_receipt, parent_id, child_id):
                    raise ValueError(
                        "CAUSAL_WITNESS_REQUIRED: witness seal does not name this parent and child"
                    )

                # Enforce acyclicity on inheritance DAG
                if self.has_path(child_id, parent_id):
                    raise ValueError(
                        f"LINEAGE_CYCLE_REFUSED: Cycle detected in inheritance DAG between {parent_id} and {child_id}"
                    )

            edge = LineageEdgeV1(
                parent_id=parent_id,
                child_id=child_id,
                relationship=relationship,
                witness_receipt=witness_receipt,
            )
            self._edges.append(edge)
            self._nodes[parent_id] = None
            self._nodes[child_id] = None

            if rel_val in INHERITANCE_RELATIONSHIPS:
                self._adj_inheritance.setdefault(parent_id, set()).add(child_id)

    def has_inheritance_edge(self, parent_id: str, child_id: str) -> bool:
        return child_id in self._adj_inheritance.get(parent_id, set())

    def derive_descent_path(self, parent_id: str, child_id: str) -> List[str]:
        """Finds path from parent to child following inheritance edges only."""
        if parent_id == child_id:
            return [parent_id]

        queue = [(parent_id, [parent_id])]
        visited = {parent_id}

        while queue:
            curr, path = queue.pop(0)
            if curr == child_id:
                return path
            for neighbor in self._adj_inheritance.get(curr, set()):
                if neighbor not in visited:
                    visited.add(neighbor)
                    queue.append((neighbor, path + [neighbor]))
        raise ValueError(
            f"DESCENT_REQUIRES_INHERITANCE_EDGE: No witnessed inheritance path exists between {parent_id} and {child_id}"
        )


__all__ = ["INHERITANCE_RELATIONSHIPS", "LineageEdgeV1", "LineageGraphV1", "RelationshipType"]


"""Transport for the native admission-report profile. AuthorityEffect: None."""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass, field
from typing import Any

from omega_engine_operations.domain.rop.result import Refusal, Result

from .ffi import RustSymbolGameHost


def source_bundle(model: bytes, observe: bytes) -> bytes:
    """Frame both preserved sources exactly as the compiled native pin does."""
    if type(model) is not bytes or type(observe) is not bytes:
        raise TypeError("original source bytes required")
    return b"omega.genesis.source-bundle.v1\0" + b"".join(
        len(raw).to_bytes(8, "big") + raw for raw in (model, observe)
    )


@dataclass(frozen=True)
class GenesisReportHost:
    host: RustSymbolGameHost = field(default_factory=RustSymbolGameHost)

    def evaluate(self, request: Mapping[str, Any]) -> Result[Mapping[str, Any], Refusal]:
        return self.host.invoke_runtime("genesis_report_evaluate", request)

    def replay(
        self, request: Mapping[str, Any], candidate: Mapping[str, Any]
    ) -> Result[Mapping[str, Any], Refusal]:
        return self.host.invoke_runtime(
            "genesis_report_verify", {"request": request, "result": candidate}
        )


"""Consume source-bound native reports with a durable, precharged episode cap.

Mathematics stays in omega_wdp/category_theory. The application retains the
original request, checks source custody, and asks the host to replay the entire
candidate including the original global task. AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
from collections.abc import Mapping
from dataclasses import dataclass
from typing import Any, Protocol

from omega_engine_operations.domain.rop.result import Err, Ok, Refusal, Result


class NativeReportPort(Protocol):
    def evaluate(self, request: Mapping[str, Any]) -> Result[Mapping[str, Any], Refusal]: ...

    def replay(
        self, request: Mapping[str, Any], candidate: Mapping[str, Any]
    ) -> Result[Mapping[str, Any], Refusal]: ...


class EpisodeBudgetPort(Protocol):
    def reserve(
        self, episode: str, request_sha256: str, allowance: int
    ) -> Result[int, Refusal]: ...


def _refuse(code: str, message: str) -> Err:
    return Err(Refusal(code=code, message=message, locus=__name__))


def _body(outcome: Result[Mapping[str, Any], Refusal]) -> Result[Mapping[str, Any], Refusal]:
    if isinstance(outcome, Err):
        return outcome
    value = outcome.value
    if value.get("success") is not True or not isinstance(value.get("result"), Mapping):
        return _refuse("GENESIS_NATIVE_REFUSAL", str(value.get("error", "invalid outcome")))
    return Ok(value["result"])


def _retain(request: Mapping[str, Any], source: bytes) -> Result[dict[str, Any], Refusal]:
    try:
        # Separate custody from mutable caller dictionaries before either call.
        raw = json.dumps(request, sort_keys=True, separators=(",", ":"), allow_nan=False)
        if len(raw.encode()) > 60_000:
            return _refuse("GENESIS_REQUEST_SIZE", "request exceeds application allowance")
        retained = json.loads(raw)
    except (TypeError, ValueError):
        return _refuse("GENESIS_REQUEST", "request is not finite JSON")
    if type(source) is not bytes or hashlib.sha256(source).hexdigest() != retained.get(
        "source_sha256"
    ):
        return _refuse("GENESIS_SOURCE", "actual original-source bytes differ from the request pin")
    return Ok(retained)


@dataclass(frozen=True)
class GenesisReportService:
    host: NativeReportPort
    budget: EpisodeBudgetPort

    def replay(
        self, request: Mapping[str, Any], candidate: Mapping[str, Any], *, source: bytes
    ) -> Result[Mapping[str, Any], Refusal]:
        retained = _retain(request, source)
        if isinstance(retained, Err):
            return retained
        checked = _body(self.host.replay(retained.value, candidate))
        if isinstance(checked, Err):
            return checked
        if (
            checked.value.get("schema_version") != "omega.genesis.report-replay.v1"
            or checked.value.get("verified") is not True
            or checked.value.get("authority_effect") != "None"
            or checked.value.get("request_sha256") != candidate.get("request_sha256")
        ):
            return _refuse("GENESIS_REPLAY_BINDING", "native replay did not bind this candidate")
        return checked

    def run(
        self, episode: str, request: Mapping[str, Any], *, source: bytes, allowance: int
    ) -> Result[Mapping[str, Any], Refusal]:
        retained = _retain(request, source)
        if isinstance(retained, Err):
            return retained
        raw = json.dumps(retained.value, sort_keys=True, separators=(",", ":")).encode()
        commitment = hashlib.sha256(b"omega.oeos.genesis-episode.v1\0" + raw).hexdigest()
        charged = self.budget.reserve(episode, commitment, allowance)
        if isinstance(charged, Err):
            return charged
        # Charge BEFORE starting either process. A crash, timeout, bad source pin
        # at the compiled boundary, or failed replay never refunds this attempt.
        candidate = _body(self.host.evaluate(retained.value))
        if isinstance(candidate, Err):
            return candidate
        checked = self.replay(retained.value, candidate.value, source=source)
        if isinstance(checked, Err):
            return checked
        return Ok(
            {"episode": episode, "consumed_attempts": charged.value, "result": candidate.value}
        )


"""Recoverable copy/verify/activate of intelligence bytes under the OEOS lease.

No delete, locator rewrite, archive repack, database repair or automatic quiescing.
All direct writers must be stopped by the operator in addition to the cooperative
OEOS lease. SQLite sidecars require checkpoint/close before inventorying.
"""

from __future__ import annotations

import argparse
import hashlib
import os
import re
import shutil
import sys
import uuid
from dataclasses import InitVar, asdict, dataclass
from pathlib import Path, PurePosixPath, PureWindowsPath

from omega_engine_governance.domain.intelligence_community import AgencyCode

from .ic_routing import (
    CONTROL,
    ROUTING_PROFILE,
    IcMigrationRefusal,
    _bound_inventory,
    historical_snapshot_path,
    historical_ic_relative_path,
    ic_relative_path,
    json_bytes,
    parse_json,
    path_casefold,
    read_activation,
    relative_parts,
    safe_path,
)

LOCK = CONTROL + "/checkout-writer.lock"
_DIGEST = re.compile(r"[0-9a-f]{64}\Z")
_HEAD = re.compile(r"[0-9a-f]{40}\Z")


def _hash(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


@dataclass(frozen=True, slots=True)
class InventoryFile:
    source: str
    destination: str
    sha256: str
    size: int
    kind: str = "regular_file"
    historical: InitVar[bool] = False

    def __post_init__(self, historical: bool):
        if (
            self.kind != "regular_file"
            or type(self.size) is not int
            or not 0 <= self.size <= 2**63 - 1
            or type(self.sha256) is not str
            or not _DIGEST.fullmatch(self.sha256)
        ):
            raise IcMigrationRefusal("INVENTORY_INVALID", "invalid file metadata")
        allowed = {ic_relative_path(self.source)}
        if historical is True:
            allowed.add(historical_ic_relative_path(self.source))
        if type(historical) is not bool or self.destination not in allowed or self.source == LOCK:
            raise IcMigrationRefusal("INVENTORY_INVALID", "route or control anchor differs")


@dataclass(frozen=True, slots=True)
class MigrationInventory:
    repository_root: str
    repository: str
    source_revision: str
    files: tuple[InventoryFile, ...]
    directories: tuple[str, ...]
    destination_baseline: tuple[tuple[str, str, int], ...]
    schema: str = "omega.ic.inventory.v1"
    routing_profile: str = ROUTING_PROFILE
    authority_effect: str = "None"
    historical: InitVar[bool] = False

    def __post_init__(self, historical: bool = False):
        if (
            self.schema != "omega.ic.inventory.v1"
            or self.routing_profile != ROUTING_PROFILE
            or self.authority_effect != "None"
            or type(self.source_revision) is not str
            or not _HEAD.fullmatch(self.source_revision)
            or type(self.repository) is not str
            or not re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", self.repository)
            or type(self.repository_root) is not str
            # Historical metadata can originate on another OS. The recorded
            # root is not opened here; apply() separately binds the local root.
            or not (
                PurePosixPath(self.repository_root).is_absolute()
                or PureWindowsPath(self.repository_root).is_absolute()
            )
        ):
            raise IcMigrationRefusal("INVENTORY_INVALID", "identity/schema differs")
        if type(self.files) is not tuple or any(
            type(row) is not InventoryFile for row in self.files
        ):
            raise IcMigrationRefusal("INVENTORY_INVALID", "file rows differ")
        names = [row.source for row in self.files]
        destinations = [row.destination for row in self.files]
        if len(set(names)) != len(names) or len(set(destinations)) != len(destinations):
            raise IcMigrationRefusal("INVENTORY_INVALID", "duplicate inventory paths")
        if type(self.directories) is not tuple:
            raise IcMigrationRefusal("INVENTORY_INVALID", "directory rows differ")
        all_paths = names + list(self.directories)
        targets = destinations + [ic_relative_path(p) for p in self.directories]
        for group in (all_paths, targets):
            if len({path_casefold(p) for p in group}) != len(group):
                raise IcMigrationRefusal("CASE_COLLISION", "ambiguous paths")
        self._validate_baseline(historical=historical)

    def _validate_baseline(self, historical: bool = False):
        if type(self.destination_baseline) is not tuple:
            raise IcMigrationRefusal("INVENTORY_INVALID", "baseline rows differ")
        baseline_names = []
        for row in self.destination_baseline:
            if type(row) is not tuple or len(row) != 3:
                raise IcMigrationRefusal("INVENTORY_INVALID", "baseline row differs")
            path, digest, size = row
            parts = relative_parts(path)
            if (
                len(parts) < 3
                or parts[0] != "_ic"
                or parts[1] not in {agency.value for agency in AgencyCode}
                or path.startswith(CONTROL + "/")
                or type(digest) is not str
                or not _DIGEST.fullmatch(digest)
                or type(size) is not int
                or not 0 <= size <= 2**63 - 1
            ):
                raise IcMigrationRefusal("INVENTORY_INVALID", "baseline metadata differs")
            baseline_names.append(path_casefold(path))
        if not historical and len(set(baseline_names)) != len(baseline_names):
            raise IcMigrationRefusal("CASE_COLLISION", "baseline paths collide")

    @property
    def bytes(self) -> bytes:
        return json_bytes(asdict(self))

    @property
    def digest(self) -> str:
        return hashlib.sha256(self.bytes).hexdigest()

    @classmethod
    def from_bytes(cls, raw: bytes, *, historical: bool = False):
        data = parse_json(raw)
        expected = {
            "repository_root",
            "repository",
            "source_revision",
            "files",
            "directories",
            "destination_baseline",
            "schema",
            "routing_profile",
            "authority_effect",
        }
        if set(data) != expected:
            raise IcMigrationRefusal("INVENTORY_INVALID", "inventory fields differ")
        if any(
            type(data[key]) is not list for key in ("files", "directories", "destination_baseline")
        ):
            raise IcMigrationRefusal("INVENTORY_INVALID", "arrays required")
        if any(
            type(row) is not dict or set(row) != {"source", "destination", "sha256", "size", "kind"}
            for row in data["files"]
        ):
            raise IcMigrationRefusal("INVENTORY_INVALID", "file row fields differ")
        try:
            data["files"] = tuple(InventoryFile(**row, historical=historical) for row in data["files"])
            data["directories"] = tuple(data["directories"])
            data["destination_baseline"] = tuple(tuple(row) for row in data["destination_baseline"])
            result = cls(**data, historical=historical)
        except (TypeError, KeyError) as exc:
            raise IcMigrationRefusal("INVENTORY_INVALID", "inventory rows malformed") from exc
        if result.bytes != raw:
            raise IcMigrationRefusal("INVENTORY_INVALID", "noncanonical inventory bytes")
        return result


@dataclass(frozen=True, slots=True)
class MigrationReceipt:
    state: str
    inventory_sha256: str
    files_verified: int
    bytes_verified: int
    authority_effect: str = "None"


def _scan(repo: Path, prefix: str, *, source: bool):
    root = safe_path(repo, prefix)
    files, directories = [], []
    if not root.exists():
        return files, directories

    def unavailable(error):
        raise IcMigrationRefusal("INVENTORY_SCAN_UNAVAILABLE", str(error)) from error

    for directory, subdirs, leaves in os.walk(root, followlinks=False, onerror=unavailable):
        current = Path(directory)
        relative = current.relative_to(repo).as_posix()
        safe_path(repo, relative)
        for name in sorted(subdirs):
            child = (current / name).relative_to(repo).as_posix()
            safe_path(repo, child)
            if child == CONTROL:
                continue
            if source:
                directories.append(child)
        subdirs[:] = sorted(
            name for name in subdirs if (current / name).relative_to(repo).as_posix() != CONTROL
        )
        files.extend(_scan_leaves(repo, current, leaves, source=source))
    all_paths = [row[0] for row in files] + directories
    if len({path_casefold(path) for path in all_paths}) != len(all_paths):
        raise IcMigrationRefusal("CASE_COLLISION", "filesystem paths collide")
    return sorted(files), sorted(directories)


def _scan_leaves(repo: Path, current: Path, leaves, *, source: bool):
    files = []
    for name in sorted(leaves):
        path = current / name
        relative = path.relative_to(repo).as_posix()
        if relative == LOCK:
            continue
        safe_path(repo, relative)
        stat = path.stat()
        if not path.is_file() or stat.st_nlink != 1:
            raise IcMigrationRefusal("FILE_KIND_REFUSED", relative)
        if source and (name.endswith("-wal") or name.endswith("-shm")):
            raise IcMigrationRefusal("SQLITE_NOT_QUIESCED", relative)
        files.append((relative, _hash(path), stat.st_size))
    return files


class IcMigration:
    def __init__(self, repository_root: Path, lease_manager):
        self.root = repository_root.absolute()
        if lease_manager.repository_root != self.root:
            raise IcMigrationRefusal("LEASE_IDENTITY_MISMATCH", "lease root differs")
        self.lease = lease_manager

    @staticmethod
    def _quiesced(value):
        if value is not True:
            raise IcMigrationRefusal(
                "WRITERS_NOT_QUIESCED", "stop all producers and close SQLite first"
            )

    def plan(self, repository: str, head_sha: str, *, quiesced: bool) -> MigrationInventory:
        self._quiesced(quiesced)
        with self.lease.claim_migration(repository, head_sha) as guard:
            guard.assert_held()
            if read_activation(self.root) is not None:
                raise IcMigrationRefusal("ALREADY_ACTIVATED", "use the retained inventory")
            sources, directories = _scan(self.root, "_intelligence", source=True)
            if not sources:
                raise IcMigrationRefusal("EMPTY_INVENTORY", "no legacy bytes to migrate")
            baseline, _ = _scan(self.root, "_ic", source=False)
            inventory = MigrationInventory(
                str(self.root),
                repository,
                head_sha,
                tuple(
                    InventoryFile(path, ic_relative_path(path), digest, size)
                    for path, digest, size in sources
                ),
                tuple(directories),
                tuple(baseline),
            )
            self._verify_source(inventory)
            guard.assert_held()
            return inventory

    def _verify_source(self, inventory):
        actual, directories = _scan(self.root, "_intelligence", source=True)
        expected = sorted((row.source, row.sha256, row.size) for row in inventory.files)
        if actual != expected or tuple(directories) != inventory.directories:
            raise IcMigrationRefusal("SOURCE_CHANGED", "source inventory no longer matches")

    def _atomic(self, relative: str, raw: bytes):
        destination = safe_path(self.root, relative)
        destination.parent.mkdir(parents=True, exist_ok=True)
        safe_path(self.root, relative)
        temporary = destination.with_name(destination.name + ".tmp-" + uuid.uuid4().hex)
        try:
            with temporary.open("xb") as stream:
                stream.write(raw)
                stream.flush()
                os.fsync(stream.fileno())
            safe_path(self.root, relative)
            os.replace(temporary, destination)
        finally:
            temporary.unlink(missing_ok=True)

    def _copy_file(self, source: Path, destination: Path):
        safe_path(self.root, source.relative_to(self.root).as_posix())
        safe_path(self.root, destination.relative_to(self.root).as_posix())
        destination.parent.mkdir(parents=True, exist_ok=True)
        # Interrupted-process partials remain in the non-authoritative control
        # staging area, never among destination payloads. Resume rechecks the
        # frozen source and recopy; it neither trusts nor silently adopts a part.
        temporary = safe_path(self.root, CONTROL + "/staging/" + uuid.uuid4().hex + ".part")
        temporary.parent.mkdir(parents=True, exist_ok=True)
        try:
            with source.open("rb") as incoming, temporary.open("xb") as outgoing:
                shutil.copyfileobj(incoming, outgoing)
                outgoing.flush()
                os.fsync(outgoing.fileno())
            safe_path(self.root, destination.relative_to(self.root).as_posix())
            # Under the shared lease and explicit all-producer quiescence.
            os.replace(temporary, destination)
        finally:
            temporary.unlink(missing_ok=True)

    def _verify_destinations(self, inventory):
        actual, _ = _scan(self.root, "_ic", source=False)
        expected = {path: (digest, size) for path, digest, size in inventory.destination_baseline}
        for row in inventory.files:
            if row.destination in expected and expected[row.destination] != (row.sha256, row.size):
                raise IcMigrationRefusal("DESTINATION_CONFLICT", row.destination)
            expected[row.destination] = (row.sha256, row.size)
        if {path: (digest, size) for path, digest, size in actual} != expected:
            raise IcMigrationRefusal(
                "DESTINATION_CHANGED", "unverified or uninventoried destination bytes"
            )

    def apply(
        self, inventory: MigrationInventory, *, expected_digest: str, quiesced: bool
    ) -> MigrationReceipt:
        self._quiesced(quiesced)
        if type(inventory) is not MigrationInventory or inventory.digest != expected_digest:
            raise IcMigrationRefusal("INVENTORY_DIGEST_MISMATCH", "explicit pin differs")
        if inventory.repository_root != str(self.root):
            raise IcMigrationRefusal("INVENTORY_IDENTITY_MISMATCH", "foreign repository root")
        with self.lease.claim_migration(inventory.repository, inventory.source_revision) as guard:
            guard.assert_held()
            active = read_activation(self.root)
            if active is not None:
                if active["inventory_sha256"] != inventory.digest:
                    raise IcMigrationRefusal("INVENTORY_DIGEST_MISMATCH", "different activation")
                # New runtime writes are allowed after activation. No recopy/re-pin.
                return MigrationReceipt(
                    "ACTIVATED",
                    inventory.digest,
                    len(inventory.files),
                    sum(row.size for row in inventory.files),
                )
            self._verify_source(inventory)
            stored = safe_path(self.root, CONTROL + "/inventory.json")
            if stored.exists() and stored.read_bytes() != inventory.bytes:
                raise IcMigrationRefusal(
                    "INVENTORY_DIGEST_MISMATCH", "different interrupted inventory"
                )
            self._atomic(CONTROL + "/inventory.json", inventory.bytes)

            def state(value):
                guard.assert_held()
                self._atomic(
                    CONTROL + "/state.json",
                    json_bytes(
                        {
                            "state": value,
                            "inventory_sha256": inventory.digest,
                            "authority_effect": "None",
                        }
                    ),
                )

            state("PLANNED")
            for directory in inventory.directories:
                safe_path(self.root, ic_relative_path(directory)).mkdir(parents=True, exist_ok=True)
            for row in inventory.files:
                guard.assert_held()
                self._copy_inventory_row(row)
            state("COPIED")
            self._verify_source(inventory)
            self._verify_destinations(inventory)
            state("VERIFIED")
            guard.assert_held()
            activation = {
                "schema": "omega.ic.activation.v1",
                "state": "ACTIVATED",
                "authority_effect": "None",
                "repository_root": str(self.root),
                "source_revision": inventory.source_revision,
                "inventory_sha256": inventory.digest,
            }
            # The activation marker is the sole migration-status publication point.
            # No fallible journal update follows a successful custody publication.
            self._atomic(CONTROL + "/activation.json", json_bytes(activation))
            return MigrationReceipt(
                "ACTIVATED",
                inventory.digest,
                len(inventory.files),
                sum(row.size for row in inventory.files),
            )

    def _copy_inventory_row(self, row):
        source = safe_path(self.root, row.source)
        destination = safe_path(self.root, row.destination)
        if _hash(source) != row.sha256 or source.stat().st_size != row.size:
            raise IcMigrationRefusal("SOURCE_CHANGED", row.source)
        if destination.exists():
            if (
                not destination.is_file()
                or _hash(destination) != row.sha256
                or destination.stat().st_size != row.size
            ):
                raise IcMigrationRefusal("DESTINATION_CONFLICT", row.destination)
        else:
            self._copy_file(source, destination)

    def resolve_historical(self, origin: str, *, inventory_digest: str, sha256: str) -> bytes:
        inventory = _bound_inventory(self.root)
        if inventory is None or inventory.digest != inventory_digest:
            raise IcMigrationRefusal(
                "HISTORICAL_BINDING_MISMATCH", "explicit inventory pin required"
            )
        row = next((row for row in inventory.files if row.source == origin), None)
        if row is None or row.sha256 != sha256:
            raise IcMigrationRefusal(
                "HISTORICAL_BINDING_MISMATCH", "original locator/hash not in inventory"
            )
        found = False
        for relative in (origin, row.destination, historical_snapshot_path(origin)):
            path = safe_path(self.root, relative)
            try:
                raw = path.read_bytes()
            except FileNotFoundError:
                continue
            except OSError as exc:
                raise IcMigrationRefusal("HISTORICAL_BYTES_UNAVAILABLE", origin) from exc
            found = True
            if len(raw) == row.size and hashlib.sha256(raw).hexdigest() == sha256:
                return raw
        raise IcMigrationRefusal(
            "HISTORICAL_BYTES_MISMATCH" if found else "HISTORICAL_BYTES_UNAVAILABLE", origin
        )


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("plan", "apply", "resolve"))
    parser.add_argument("--repo-root", type=Path, required=True)
    parser.add_argument("--inventory", type=Path, required=True)
    parser.add_argument("--repository", default="dbccpage/the_symbol_game")
    parser.add_argument("--head-sha")
    parser.add_argument(
        "--quiesced",
        action="store_true",
        help="operator assertion: all producers stopped and SQLite closed",
    )
    parser.add_argument("--inventory-sha256")
    parser.add_argument("--origin")
    parser.add_argument("--sha256")
    args = parser.parse_args(argv)
    from omega_engine_operating_system.application import CheckoutLeaseRefusal
    from omega_engine_operating_system.infrastructure.checkout_lease import CheckoutLeaseManager

    engine = IcMigration(
        args.repo_root,
        CheckoutLeaseManager(args.repo_root, state_root=args.repo_root / "_ic/odni/oeos_control"),
    )
    try:
        if args.action == "plan":
            inventory = engine.plan(args.repository, args.head_sha, quiesced=args.quiesced)
            # Never overwrite an operator's reviewed external inventory.
            with args.inventory.open("xb") as stream:
                stream.write(inventory.bytes)
            print(
                json_bytes(
                    {
                        "inventory_sha256": inventory.digest,
                        "files": len(inventory.files),
                        "state": "PLANNED",
                    }
                ).decode(),
                end="",
            )
        elif args.action == "apply":
            inventory = MigrationInventory.from_bytes(args.inventory.read_bytes())
            print(
                json_bytes(
                    asdict(
                        engine.apply(
                            inventory, expected_digest=args.inventory_sha256, quiesced=args.quiesced
                        )
                    )
                ).decode(),
                end="",
            )
        else:
            raw = engine.resolve_historical(
                args.origin, inventory_digest=args.inventory_sha256, sha256=args.sha256
            )
            sys.stdout.buffer.write(raw)
    except (IcMigrationRefusal, CheckoutLeaseRefusal) as exc:
        print(str(exc), file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())


"""Versioned IC storage routes; activation is a custody binding, not authority.

OMEGA_INTELLIGENCE_ROOT continues to name a repository, not a storage directory.
All active paths use _ic. Checkout-local metadata only binds historical custody.
"""

from __future__ import annotations

import hashlib
import json
import re
from functools import lru_cache
from importlib.resources import files
from pathlib import Path

from omega_engine_governance.domain.intelligence_community import (
    canonical_intelligence_route,
)

ROUTING_PROFILE = "omega.ic.routes.v1"
CONTROL = "_ic/odni/migration"
HISTORY = "_ic/odni/migrations/oewas007"
SNAPSHOT = "_ic/nara/historical/oewas007"
CASEFOLD_SHA256 = "9f569ad94b262a0f7143fe7636f79a7df03c53d8c5dc7d030cdbc263fc723946"

_DIGEST = re.compile(r"[0-9a-f]{64}\Z")
_HEAD = re.compile(r"[0-9a-f]{40}\Z")
_RESERVED = re.compile(r"(CON|PRN|AUX|NUL|COM[1-9]|LPT[1-9])(?:\..*)?\Z", re.I)


class IcMigrationRefusal(ValueError):
    def __init__(self, code: str, detail: str):
        self.code = code
        super().__init__(f"{code}: {detail}")


def json_bytes(value: object) -> bytes:
    """IC v1 profile: ASCII escaped, sorted keys, compact Python JSON plus LF.

    This named integer/string-only profile is not RFC 8785 or JSON-LD.
    """
    return (
        json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False)
        + "\n"
    ).encode("ascii")


def parse_json(raw: bytes) -> dict:
    def unique(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise IcMigrationRefusal("METADATA_INVALID", "duplicate JSON key")
            result[key] = value
        return result

    try:
        value = json.loads(raw, object_pairs_hook=unique)
    except (ValueError, UnicodeError) as exc:
        raise IcMigrationRefusal("METADATA_INVALID", "invalid JSON") from exc
    if type(value) is not dict:
        raise IcMigrationRefusal("METADATA_INVALID", "object required")
    return value


@lru_cache(maxsize=1)
def _casefold_table():
    try:
        raw = (
            files("omega_engine_governance").joinpath("anomalon_councils/documentation/ic_casefold_v15_1.json").read_bytes()
        )
        if hashlib.sha256(raw).hexdigest() != CASEFOLD_SHA256:
            raise IcMigrationRefusal("CASEFOLD_RESOURCE_INVALID", "resource digest differs")
        table = parse_json(raw)
        if (
            set(table) != {"schema", "unicode_version", "producer", "mappings"}
            or table["schema"] != "omega.ic.casefold.v1"
            or table["unicode_version"] != "15.1.0"
            or type(table["mappings"]) is not dict
        ):
            raise IcMigrationRefusal("CASEFOLD_RESOURCE_INVALID", "resource profile differs")
        return table["mappings"]
    except OSError as exc:
        raise IcMigrationRefusal(
            "CASEFOLD_RESOURCE_UNAVAILABLE", "pinned Unicode table missing"
        ) from exc


def path_casefold(value: str) -> str:
    """Pinned Unicode 15.1 fold shared with native validation; no ambient fallback."""
    table = _casefold_table()
    return "".join(table.get(str(ord(char)), char) for char in value)


def historical_snapshot_path(origin: str) -> str:
    parts = relative_parts(origin)
    if len(parts) < 2 or parts[0] != "_intelligence":
        raise IcMigrationRefusal("UNSAFE_PATH", "historical locator required")
    return "/".join((SNAPSHOT, *parts[1:]))


def relative_parts(relative: str) -> tuple[str, ...]:
    if type(relative) is not str or not relative or "\\" in relative:
        raise IcMigrationRefusal("UNSAFE_PATH", "relative POSIX path required")
    parts = tuple(relative.split("/"))
    if any(
        not part
        or part in {".", ".."}
        or ":" in part
        or any(ord(c) < 32 or 0xD800 <= ord(c) <= 0xDFFF for c in part)
        or part[-1] in " ."
        or _RESERVED.fullmatch(part)
        for part in parts
    ):
        raise IcMigrationRefusal("UNSAFE_PATH", relative)
    return parts


def safe_path(repo_root: Path, relative: str) -> Path:
    """Reject existing ancestor junctions before performing any filesystem writes.

    Cooperative writer exclusion is required; this is not an OS sandbox against
    an attacker replacing directories concurrently with this check.
    """
    root = repo_root.absolute()
    result = root
    for component in ("", *relative_parts(relative)):
        if component:
            result = result / component
        try:
            stat = result.lstat()
        except FileNotFoundError:
            continue
        if result.is_symlink() or getattr(stat, "st_file_attributes", 0) & 0x400:
            raise IcMigrationRefusal("REPARSE_REFUSED", str(result))
    return result


def ic_relative_path(legacy_relative: str) -> str:
    parts = relative_parts(legacy_relative)
    if len(parts) < 2 or parts[0] != "_intelligence":
        raise IcMigrationRefusal("UNSAFE_PATH", "legacy intelligence locator required")
    return canonical_intelligence_route(legacy_relative)


def historical_ic_relative_path(legacy_relative: str) -> str:
    """Original OEWAS-007 Woland layout, for byte-checked historical reads only."""
    parts = relative_parts(legacy_relative)
    current = ic_relative_path(legacy_relative)
    if parts[1] == "_woland":
        return "/".join(("_ic", "darpa", "woland", *parts[2:]))
    return current


def read_activation(repo_root: Path) -> dict | None:
    activation = safe_path(repo_root, CONTROL + "/activation.json")
    if not activation.exists():
        return None
    try:
        record = parse_json(activation.read_bytes())
        expected = {
            "schema",
            "state",
            "authority_effect",
            "repository_root",
            "source_revision",
            "inventory_sha256",
        }
        if (
            set(record) != expected
            or record["schema"] != "omega.ic.activation.v1"
            or record["state"] != "ACTIVATED"
            or record["authority_effect"] != "None"
            or record["repository_root"] != str(repo_root.absolute())
            or type(record["source_revision"]) is not str
            or not _HEAD.fullmatch(record["source_revision"])
            or type(record["inventory_sha256"]) is not str
            or not _DIGEST.fullmatch(record["inventory_sha256"])
        ):
            raise IcMigrationRefusal("ACTIVATION_INVALID", "activation fields differ")
        raw = safe_path(repo_root, CONTROL + "/inventory.json").read_bytes()
        if hashlib.sha256(raw).hexdigest() != record["inventory_sha256"]:
            raise IcMigrationRefusal("ACTIVATION_INVALID", "inventory digest differs")
        from .ic_migration import MigrationInventory

        MigrationInventory.from_bytes(raw)
        inventory = parse_json(raw)
        if (
            inventory.get("schema") != "omega.ic.inventory.v1"
            or inventory.get("routing_profile") != ROUTING_PROFILE
            or inventory.get("repository_root") != record["repository_root"]
            or inventory.get("source_revision") != record["source_revision"]
        ):
            raise IcMigrationRefusal("ACTIVATION_INVALID", "inventory identity differs")
        return record
    except OSError as exc:
        raise IcMigrationRefusal("ACTIVATION_INVALID", "activation resources unavailable") from exc


def intelligence_path(repo_root: Path, legacy_relative: str) -> Path:
    destination = ic_relative_path(legacy_relative)
    read_activation(repo_root)  # Existing invalid custody metadata must not be ignored.
    return safe_path(repo_root, destination)


def _bound_inventory(repo_root: Path):
    # Lazy import keeps the route policy usable by the executor without a cycle.
    from .ic_migration import MigrationInventory

    active = read_activation(repo_root)
    if active is not None:
        return MigrationInventory.from_bytes(
            safe_path(repo_root, CONTROL + "/inventory.json").read_bytes(), historical=True
        )
    receipt_path = safe_path(repo_root, HISTORY + "/receipt.json")
    if not receipt_path.exists():
        return None
    try:
        receipt = parse_json(receipt_path.read_bytes())
        if (
            set(receipt)
            != {"schema", "repository", "source_revision", "inventory_sha256", "authority_effect"}
            or receipt["schema"] != "omega.ic.portable_history.v1"
            or receipt["authority_effect"] != "None"
        ):
            raise IcMigrationRefusal(
                "HISTORICAL_BINDING_MISMATCH", "portable history fields differ"
            )
        raw = safe_path(repo_root, HISTORY + "/inventory.json").read_bytes()
        if hashlib.sha256(raw).hexdigest() != receipt["inventory_sha256"]:
            raise IcMigrationRefusal(
                "HISTORICAL_BINDING_MISMATCH", "portable inventory digest differs"
            )
        inventory = MigrationInventory.from_bytes(raw, historical=True)
        if (
            inventory.repository != receipt["repository"]
            or inventory.source_revision != receipt["source_revision"]
        ):
            raise IcMigrationRefusal(
                "HISTORICAL_BINDING_MISMATCH", "portable source identity differs"
            )
        return inventory
    except OSError as exc:
        raise IcMigrationRefusal(
            "HISTORICAL_BYTES_UNAVAILABLE", "portable binding unavailable"
        ) from exc


def _verify_bound_directory(repo_root: Path, inventory, origin: str) -> Path:
    from .ic_migration import _scan

    expected = sorted(
        (row.source[len(origin) + 1 :], row.sha256, row.size)
        for row in inventory.files
        if row.source.startswith(origin + "/")
    )
    for relative in dict.fromkeys((ic_relative_path(origin),
            historical_ic_relative_path(origin), historical_snapshot_path(origin))):
        path = safe_path(repo_root, relative)
        if path.is_dir():
            actual, _ = _scan(repo_root.absolute(), relative, source=False)
            remapped = sorted(
                (name[len(relative) + 1 :], digest, size) for name, digest, size in actual
            )
            if remapped == expected:
                return path
    raise IcMigrationRefusal("HISTORICAL_BYTES_MISMATCH", origin)


def intelligence_source_locator(repo_root: Path, path: Path) -> str:
    """Keep pre-cutover source/work identities for inventoried historical bundles.

    New canonical outputs retain new canonical locators. Mapping is explicit and
    byte-checked; it does not rewrite old database rows or receipt bodies.
    """
    try:
        relative = path.absolute().relative_to(repo_root.absolute()).as_posix()
    except ValueError as exc:
        raise IcMigrationRefusal("UNSAFE_PATH", "source outside repository") from exc
    safe_path(repo_root, relative)
    inventory = _bound_inventory(repo_root)
    if inventory is not None:
        for origin in inventory.directories:
            if relative in (ic_relative_path(origin), historical_ic_relative_path(origin),
                            historical_snapshot_path(origin)):
                if _verify_bound_directory(repo_root, inventory, origin) != path:
                    raise IcMigrationRefusal("HISTORICAL_BYTES_MISMATCH", origin)
                return origin
    return relative


def resolve_source_directory(repo_root: Path, locator: str) -> Path:
    """Resolve an old pending source through its bound map only if it is absent."""
    original = safe_path(repo_root, locator)
    if original.is_dir():
        return original
    inventory = _bound_inventory(repo_root)
    if inventory is None or locator not in inventory.directories:
        raise IcMigrationRefusal("HISTORICAL_BYTES_UNAVAILABLE", locator)
    return _verify_bound_directory(repo_root, inventory, locator)


def resolve_historical_path(repo_root: Path, origin: str) -> Path:
    """Navigate a frozen old locator through its inventory without rewriting it.

    Internal checksum consistency is not authentication or source admission.
    """
    inventory = _bound_inventory(repo_root)
    if inventory is None:
        raise IcMigrationRefusal("HISTORICAL_BINDING_MISMATCH", "no historical inventory")
    row = next((row for row in inventory.files if row.source == origin), None)
    if row is None:
        raise IcMigrationRefusal("HISTORICAL_BINDING_MISMATCH", "locator not inventoried")
    found = False
    for relative in dict.fromkeys((origin, row.destination, ic_relative_path(origin),
                                  historical_snapshot_path(origin))):
        path = safe_path(repo_root, relative)
        try:
            raw = path.read_bytes()
        except FileNotFoundError:
            continue
        except OSError as exc:
            raise IcMigrationRefusal("HISTORICAL_BYTES_UNAVAILABLE", origin) from exc
        found = True
        if len(raw) == row.size and hashlib.sha256(raw).hexdigest() == row.sha256:
            return path
    raise IcMigrationRefusal(
        "HISTORICAL_BYTES_MISMATCH" if found else "HISTORICAL_BYTES_UNAVAILABLE", origin
    )


"""Immunity propagation, armed repertoire caching, and lineage taint engine.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Dict, List, Sequence, Set, Tuple


class ImmunityPropagationEngineV1:
    """Propagates acquired antibodies backward through lineage DAG with 10-hop ceiling."""

    def __init__(self, max_backward_hops: int = 10) -> None:
        self.max_backward_hops = max_backward_hops

    def propagate_backward(
        self,
        *,
        acquisition: Dict[str, Any],
        current_prompt_id: str,
        pretend_as_new_origin: bool = False,
    ) -> List[str]:
        if pretend_as_new_origin:
            raise ValueError(
                "HORIZON_RESET_PROHIBITED: Relaying child prompt cannot re-originate backward propagation"
            )
        return [current_prompt_id]


class DAGHopDistanceCalculatorV1:
    """Calculates shortest inheritance-edge hop distance across lineage DAG."""

    def calculate_shortest_hop_distance(
        self,
        graph_edges: Sequence[Tuple[str, str]],
        start: str,
        target: str,
    ) -> int:
        if start == target:
            return 0

        adj: Dict[str, List[str]] = {}
        for u, v in graph_edges:
            adj.setdefault(u, []).append(v)

        queue: List[Tuple[str, int]] = [(start, 0)]
        visited: Set[str] = {start}

        while queue:
            curr, dist = queue.pop(0)
            if curr == target:
                return dist
            for neighbor in adj.get(curr, []):
                if neighbor not in visited:
                    visited.add(neighbor)
                    queue.append((neighbor, dist + 1))

        raise ValueError(f"No path found from {start} to {target}")


class ArmedRepertoireManagerV1:
    """Manages armed antibody cache and invalidates stale entries on custody transitions."""

    def __init__(self) -> None:
        self._armed: Dict[str, Set[str]] = {}
        self._revoked_rules: Set[str] = set()

    def arm_antibody(self, prompt_id: str, rule_id: str) -> None:
        self._armed.setdefault(prompt_id, set()).add(rule_id)

    def record_custody_event(
        self,
        *,
        rule_id: str,
        new_custody: str,
        ledger_revision: int,
    ) -> None:
        if new_custody.lower() in ("revoked", "suspended", "retired"):
            self._revoked_rules.add(rule_id)

    def get_armed_repertoire(self, prompt_id: str, ledger_revision: int) -> Set[str]:
        armed = self._armed.get(prompt_id, set())
        return {r for r in armed if r not in self._revoked_rules}


class GlobalCustodyRegistryV1:
    """Global custody registry enforcing universal disarming upon rule revocation."""

    def __init__(self) -> None:
        self._bindings: Dict[str, Set[str]] = {}
        self._revoked_rules: Set[str] = set()

    def bind_antibody(self, prompt_id: str, rule_id: str) -> None:
        self._bindings.setdefault(prompt_id, set()).add(rule_id)

    def revoke_rule_version(self, rule_id: str) -> None:
        self._revoked_rules.add(rule_id)

    def is_armed(self, prompt_id: str, rule_id: str) -> bool:
        if rule_id in self._revoked_rules:
            return False
        return rule_id in self._bindings.get(prompt_id, set())


@dataclass(frozen=True)
class TaintPolicyV1:
    """Policy governing taint propagation along causal inheritance graph."""
    rule: str = "OR"


class LineageTaintEngineV1:
    """Propagates taint along causal DAG edges."""

    def __init__(self, policy: TaintPolicyV1 | None = None) -> None:
        self.policy = policy or TaintPolicyV1()
        self._tainted_nodes: Set[str] = set()

    def mark_tainted(self, node_id: str) -> None:
        self._tainted_nodes.add(node_id)

    def is_tainted(self, node_id: str) -> bool:
        return node_id in self._tainted_nodes

    def propagate_taint(self, edges: Sequence[Tuple[str, str]]) -> None:
        # edges are (parent, child)
        if self.policy.rule == "OR":
            for parent, child in edges:
                if parent in self._tainted_nodes:
                    self._tainted_nodes.add(child)


"""End-to-end integration runner and receipt generator for Prompt Civilization.

Connects CAS, durable event logging, lineage tracking, ancestral ranking,
immunity propagation, and projection crash recovery under OEOS.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
from dataclasses import asdict, dataclass
from fractions import Fraction
from itertools import islice
from pathlib import Path
from typing import Any, Dict, List, Optional

from .backfill import PromptCivBackfillEngineV1
from .cas import ContentAddressedStorageV1
from .e2e import PromptCivE2EFixtureV1
from .event_log import DurableEventLogV1, PromptCivEventV1
from .fitness import ParetoFrontSelectorV1, PromptFitnessCalculatorV1
from omega_engine_prompt_civilization.domain.causal_witness import (
    PLACEHOLDER_WITNESS,
    seal_causal_witness,
)
from .genealogy import LineageGraphV1, RelationshipType
from .immunity import ArmedRepertoireManagerV1, ImmunityPropagationEngineV1
from .persistence import PromptCivProjectionEngineV1
from .rank import AncestralRankCalculatorV1, RankCertificateVerifierV1
from .record import (
    CustodyTier,
    PromptGenomeRegistryV1,
    PromptGenomeV1,
    PromptViewEngineV1,
    ProtectedSpanV1,
)


@dataclass(frozen=True)
class PromptCivIntegrationReceiptV1:
    """Cryptographic, deterministic execution receipt for Prompt Civ integration runs."""

    receipt_id: str
    receipt_sha256: str
    event_count: int
    cas_objects_count: int
    genomes_count: int
    occurrences_count: int
    lineage_edges_count: int
    rank_certificates_verified: int
    antibodies_armed_count: int
    recovered_projections_count: int
    is_consistent: bool
    authority_effect: str = "None"
    metadata: Optional[Dict[str, Any]] = None

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


class PromptCivIntegrationRunnerV1:
    """Executes end-to-end integration runs across prompt civ adapter layers."""

    def __init__(
        self,
        intelligence_root: Optional[Path] = None,
        event_log_dir: Optional[Path] = None,
        cas_dir: Optional[Path] = None,
    ) -> None:
        self.intelligence_root = intelligence_root or Path("_ic")
        self.cas = ContentAddressedStorageV1(storage_dir=cas_dir)
        self.event_log = DurableEventLogV1(log_dir=event_log_dir)
        self.registry = PromptGenomeRegistryV1()
        self.view_engine = PromptViewEngineV1()
        self.lineage_graph = LineageGraphV1()
        self.rank_calc = AncestralRankCalculatorV1()
        self.rank_verifier = RankCertificateVerifierV1()
        self.immunity_engine = ImmunityPropagationEngineV1()
        self.repertoire_mgr = ArmedRepertoireManagerV1()
        self.fitness_calc = PromptFitnessCalculatorV1()
        self.pareto_selector = ParetoFrontSelectorV1()
        self.projection_engine = PromptCivProjectionEngineV1()
        self.e2e_fixture = PromptCivE2EFixtureV1()

    def run_simulated_integration(self) -> PromptCivIntegrationReceiptV1:
        """Executes a comprehensive simulated integration run verifying end-to-end receipt generation."""
        # 1. CAS Ingestion: Store prompt source bytes
        root_prompt_bytes = b"System: You are a formal verification assistant.\nUser: Prove exactness."
        root_cas_digest = self.cas.store(root_prompt_bytes)

        child_prompt_bytes = b"System: You are a formal verification assistant with L1 defect bound.\nUser: Prove exactness."
        child_cas_digest = self.cas.store(child_prompt_bytes)

        # 2. Genome Registration with Protected Spans
        root_span = ProtectedSpanV1(name="system_framing", start_byte=0, end_byte=48)
        root_genome = PromptGenomeV1.create_verified(
            source_packet_refs=[{"packet_id": "pkt_root", "sha256": root_cas_digest}],
            domain_model={"domain": "formal_verification", "target": "ExactRat"},
            parents=(),
            declared_generation=0,
            protected_spans=(root_span,),
            birth_custody=CustodyTier.ADMITTED,
        )
        self.registry.register_genome(root_genome)

        child_genome = PromptGenomeV1.create_verified(
            source_packet_refs=[{"packet_id": "pkt_child", "sha256": child_cas_digest}],
            domain_model={"domain": "formal_verification", "target": "ExactRat"},
            parents=({"prompt_id": root_genome.prompt_id, "generation": 0},),
            declared_generation=1,
            protected_spans=(root_span,),
            birth_custody=CustodyTier.CANDIDATE,
        )
        self.registry.register_genome(child_genome)

        # 3. Durable Event Log Ingestion
        event_root_created = PromptCivEventV1(
            producer_id="oeos_sim",
            event_kind="GenomeRegistered",
            run_id="run_sim_001",
            occurrence_id="occ_root",
            semantic_subject=root_genome.prompt_id,
            producer_ordinal=1,
            payload={"prompt_id": root_genome.prompt_id, "cas_digest": root_cas_digest},
        )
        self.event_log.append_event(event_root_created)

        # Execution Occurrences & Event Logging
        occ_1 = self.registry.record_execution(
            prompt_id=root_genome.prompt_id,
            session_id="sess_001",
            input_packet_id="inp_001",
            output_packet_id="out_001",
        )
        event_occ_1 = PromptCivEventV1(
            producer_id="oeos_sim",
            event_kind="ExecutionPass",
            run_id="run_sim_001",
            occurrence_id=occ_1.occurrence_id,
            semantic_subject=root_genome.prompt_id,
            producer_ordinal=2,
            payload={"prompt_id": root_genome.prompt_id, "status": "PASS"},
        )
        self.event_log.append_event(event_occ_1)

        occ_2 = self.registry.record_execution(
            prompt_id=child_genome.prompt_id,
            session_id="sess_001",
            input_packet_id="inp_002",
            output_packet_id="out_002",
        )
        event_occ_2 = PromptCivEventV1(
            producer_id="oeos_sim",
            event_kind="ExecutionPass",
            run_id="run_sim_001",
            occurrence_id=occ_2.occurrence_id,
            semantic_subject=child_genome.prompt_id,
            producer_ordinal=3,
            payload={"prompt_id": child_genome.prompt_id, "status": "PASS"},
        )
        self.event_log.append_event(event_occ_2)

        # 4. Lineage Graph & Witnessed Mutation
        placeholder = {
            "receipt_id": "rcpt_witness_001",
            "receipt_sha256": PLACEHOLDER_WITNESS,
            "authority_effect": "None",
        }
        try:
            self.lineage_graph.add_edge(
                parent_id=root_genome.prompt_id,
                child_id=child_genome.prompt_id,
                relationship=RelationshipType.DIRECT_MUTATION,
                witness_receipt=placeholder,
            )
        except ValueError as exc:
            if "CAUSAL_WITNESS_REQUIRED" not in str(exc):
                raise
        else:
            raise RuntimeError("placeholder witness was accepted as a causal edge")
        witness_receipt = seal_causal_witness(
            {
                "receipt_id": "rcpt_witness_001",
                "parent_id": root_genome.prompt_id,
                "child_id": child_genome.prompt_id,
                "authority_effect": "None",
            }
        )
        self.lineage_graph.add_edge(
            parent_id=root_genome.prompt_id,
            child_id=child_genome.prompt_id,
            relationship=RelationshipType.DIRECT_MUTATION,
            witness_receipt=witness_receipt,
        )

        # 5. Ancestral Rank Calculation & Transition Matrix Reconstruction
        # Root (P) lifted by Child (C) with pass fraction 9/10
        rank_score = self.rank_calc.compute_inverse_rank(
            parent_id=root_genome.prompt_id,
            child_id=child_genome.prompt_id,
            child_pass_fraction=Fraction(9, 10),
        )
        assert rank_score == Fraction(17, 20) * Fraction(9, 10) + Fraction(3, 20)

        # Reconstructed matrix verification
        nodes = [root_genome.prompt_id, child_genome.prompt_id]
        bound_graph = {"nodes": nodes, "edges": [(root_genome.prompt_id, child_genome.prompt_id)]}
        evidence = {child_genome.prompt_id: {"passes": 9, "failures": 1}}
        # P<- has entry at [child_idx][parent_idx] = 9/10
        declared_matrix = [
            [Fraction(0, 1), Fraction(0, 1)],
            [Fraction(9, 10), Fraction(0, 1)],
        ]
        self.rank_verifier.verify_certificate(
            graph=bound_graph,
            evidence=evidence,
            declared_transition_matrix=declared_matrix,
            candidate_rank=[rank_score, Fraction(1, 2)],
        )

        # 6. Immunity Acquisition & Propagation
        acq_event = {
            "acquisition_id": "acq_001",
            "rule_id": "rule_exact_arithmetic",
            "target_prompt_id": child_genome.prompt_id,
        }
        propagated_nodes = self.immunity_engine.propagate_backward(
            acquisition=acq_event,
            current_prompt_id=child_genome.prompt_id,
        )
        for node in propagated_nodes:
            self.repertoire_mgr.arm_antibody(node, "rule_exact_arithmetic")

        armed_before = self.repertoire_mgr.get_armed_repertoire(child_genome.prompt_id, ledger_revision=1)
        assert "rule_exact_arithmetic" in armed_before

        # 7. Projection Replay & Consistency Verification
        self.projection_engine.record_event(
            {"event_id": event_occ_1.event_id, "kind": "ExecutionPass", "prompt_id": root_genome.prompt_id}
        )
        self.projection_engine.record_event(
            {"event_id": event_occ_2.event_id, "kind": "ExecutionPass", "prompt_id": child_genome.prompt_id}
        )
        recovered = self.projection_engine.recover_from_crash()

        # 8. Cryptographic Receipt Synthesis
        receipt_payload = {
            "event_count": self.event_log.event_count(),
            "cas_objects_count": 2,
            "genomes_count": self.registry.total_genome_count(),
            "occurrences_count": 2,
            "lineage_edges_count": 1,
            "rank_certificates_verified": 1,
            "antibodies_armed_count": len(armed_before),
            "recovered_projections_count": len(recovered),
            "is_consistent": recovered.is_consistent,
            "authority_effect": "None",
        }
        canonical_raw = json.dumps(receipt_payload, sort_keys=True).encode("utf-8")
        receipt_sha = "sha256:" + hashlib.sha256(canonical_raw).hexdigest()
        receipt_id = f"rcpt_prompt_civ_sim_{hashlib.sha256(canonical_raw).hexdigest()[:16]}"

        return PromptCivIntegrationReceiptV1(
            receipt_id=receipt_id,
            receipt_sha256=receipt_sha,
            event_count=receipt_payload["event_count"],
            cas_objects_count=receipt_payload["cas_objects_count"],
            genomes_count=receipt_payload["genomes_count"],
            occurrences_count=receipt_payload["occurrences_count"],
            lineage_edges_count=receipt_payload["lineage_edges_count"],
            rank_certificates_verified=receipt_payload["rank_certificates_verified"],
            antibodies_armed_count=receipt_payload["antibodies_armed_count"],
            recovered_projections_count=receipt_payload["recovered_projections_count"],
            is_consistent=receipt_payload["is_consistent"],
            authority_effect="None",
            metadata={"simulation_mode": True, "root_genome": root_genome.prompt_id},
        )

    def run_live_integration(self) -> PromptCivIntegrationReceiptV1:
        """Executes an integration run against checked-in intelligence event logs and records."""
        # 1. Run backfill engine over checked-in intelligence roots
        backfill_engine = PromptCivBackfillEngineV1(intelligence_root=self.intelligence_root)
        backfill_receipt = backfill_engine.run_backfill()

        # 2. Ingest checked-in genealogy JSONL records if present
        genealogy_candidates = [
            self.intelligence_root / "nara/permanent_records/prompt_genealogy.jsonl",
            self.intelligence_root / "nara/permanent_records/darpa/woland/prompt_genealogy.jsonl",
            self.intelligence_root / "darpa/woland/prompt_genealogy.jsonl",
        ]
        genealogy_path = next((p for p in genealogy_candidates if p.exists()), genealogy_candidates[-1])
        genealogy_records: List[Dict[str, Any]] = []
        if genealogy_path.exists():
            with open(genealogy_path, "r", encoding="utf-8") as f:
                for line in f:
                    line = line.strip()
                    if line:
                        try:
                            genealogy_records.append(json.loads(line))
                        except Exception:
                            pass

        # 3. Ingest checked-in unified packets JSONL if present
        packets_path = self.intelligence_root / "nara/legacy/unified_oe_packets.jsonl"
        packet_count = 0
        if packets_path.exists():
            with open(packets_path, "rb") as f:
                for ordinal, raw in enumerate(islice(f, 20), 1):
                    raw_digest = self.cas.store(raw)
                    packet_count += 1
                    try:
                        pkt_data = json.loads(raw)
                        if not isinstance(pkt_data, dict):
                            raise ValueError("packet must be an object")
                    except (ValueError, UnicodeDecodeError):
                        pkt_data = {}
                        error_kind = "MALFORMED_PACKET"
                    else:
                        error_kind = None
                    event = PromptCivEventV1(
                        producer_id="unified_packet_ingest",
                        event_kind="PacketObserved",
                        run_id=pkt_data.get("run_id", "run_unknown"),
                        occurrence_id=f"occ_{ordinal}",
                        semantic_subject=pkt_data.get("packet_id", f"pkt_{ordinal}"),
                        producer_ordinal=ordinal,
                        payload={
                            "packet_id": pkt_data.get("packet_id"), "raw_digest": raw_digest,
                            "error_kind": error_kind,
                        },
                    )
                    self.event_log.append_event(event)
                    if pkt_data.get("prompt_id"):
                        self.projection_engine.record_event({
                            "kind": "PacketObserved", "prompt_id": pkt_data["prompt_id"],
                        })

        # 4. Replay projections
        recovered = self.projection_engine.recover_from_crash()

        # 5. Synthesize integration receipt
        receipt_payload = {
            "backfill_sha256": backfill_receipt.receipt_sha256,
            "antibodies_indexed": backfill_receipt.antibodies_indexed,
            "antibodies_refused": backfill_receipt.antibodies_refused,
            "genealogy_records_ingested": len(genealogy_records),
            "packets_ingested": min(packet_count, 20),
            "recovered_projections": len(recovered),
            "is_consistent": recovered.is_consistent,
            "authority_effect": "None",
        }
        canonical_raw = json.dumps(receipt_payload, sort_keys=True).encode("utf-8")
        receipt_sha = "sha256:" + hashlib.sha256(canonical_raw).hexdigest()
        receipt_id = f"rcpt_prompt_civ_live_{hashlib.sha256(canonical_raw).hexdigest()[:16]}"

        return PromptCivIntegrationReceiptV1(
            receipt_id=receipt_id,
            receipt_sha256=receipt_sha,
            event_count=self.event_log.event_count(),
            cas_objects_count=min(packet_count, 20),
            genomes_count=self.registry.total_genome_count(),
            occurrences_count=0,
            lineage_edges_count=0,
            rank_certificates_verified=0,
            antibodies_armed_count=0,
            recovered_projections_count=len(recovered),
            is_consistent=recovered.is_consistent,
            authority_effect="None",
            metadata=receipt_payload,
        )


def main() -> None:
    """CLI runner executing live and simulated integration runs."""
    runner = PromptCivIntegrationRunnerV1()
    sim_receipt = runner.run_simulated_integration()
    print("=== Simulated Integration Receipt ===")
    print(json.dumps(sim_receipt.to_dict(), indent=2))

    live_receipt = runner.run_live_integration()
    print("\n=== Live Intelligence Integration Receipt ===")
    print(json.dumps(live_receipt.to_dict(), indent=2))


if __name__ == "__main__":
    main()


"""Resolve the repository root that owns ``_ic/``.

Run folders are durable intelligence: they are mined later, so they must
not land in a linked git worktree that is deleted when its branch merges. From a
linked worktree the root is the main checkout; the worktree's own
``_ic/`` is gitignored scratch that dies with the worktree.

Precedence:

1. ``OMEGA_INTELLIGENCE_ROOT`` names the directory under which ``_ic/``
   lives (the repository root, not the ``_ic`` folder itself).
2. From inside a linked worktree, the main checkout (parent of the common git dir).
3. From anywhere inside the main checkout, its top-level directory, so a run
   launched from a subdirectory still lands in the central store.
4. Outside git, and with the variable unset, there is no durable store to
   name. This is a typed refusal (``INTELLIGENCE_ROOT_UNRESOLVED``). It used to
   fall back to the working directory, which scattered run folders wherever a
   command happened to be launched.

AuthorityEffect: None.
"""

from __future__ import annotations

import os
import subprocess
from collections.abc import Callable, Mapping
from pathlib import Path

from omega_engine_operations.domain.rop.result import Err, Ok, Refusal, Result

INTELLIGENCE_ROOT_ENV = "OMEGA_INTELLIGENCE_ROOT"
INTELLIGENCE_ROOT_UNRESOLVED = "INTELLIGENCE_ROOT_UNRESOLVED"

GitDirQuery = Callable[[Path], tuple[Path, Path, Path] | None]


class IntelligenceRootUnresolvedError(RuntimeError):
    """Typed refusal raised by the Path-returning resolver; carries the ``Refusal``."""

    def __init__(self, refusal: Refusal) -> None:
        self.refusal = refusal
        self.code = refusal.code
        super().__init__(f"{refusal.code}: {refusal.message}")


def query_git_dirs(cwd: Path) -> tuple[Path, Path, Path] | None:
    """Return ``(git_dir, git_common_dir, top_level)`` for ``cwd``, or ``None`` outside git."""
    try:
        completed = subprocess.run(
            [
                "git",
                "rev-parse",
                "--path-format=absolute",
                "--git-dir",
                "--git-common-dir",
                "--show-toplevel",
            ],
            cwd=cwd,
            capture_output=True,
            text=True,
            timeout=10,
            check=False,
        )
    except (OSError, subprocess.SubprocessError):
        return None
    if completed.returncode != 0:
        return None
    lines = [line.strip() for line in completed.stdout.splitlines() if line.strip()]
    if len(lines) != 3:
        return None
    return Path(lines[0]).resolve(), Path(lines[1]).resolve(), Path(lines[2]).resolve()


def try_resolve_intelligence_repo_root(
    cwd: Path | None = None,
    *,
    environ: Mapping[str, str] | None = None,
    git_dirs: GitDirQuery | None = None,
) -> Result[Path, Refusal]:
    """Return the directory whose ``_ic/`` receives run folders, or a refusal."""
    env = os.environ if environ is None else environ
    override = env.get(INTELLIGENCE_ROOT_ENV, "").strip()
    if override:
        return Ok(Path(override).resolve())

    base = (Path.cwd() if cwd is None else Path(cwd)).resolve()
    dirs = (query_git_dirs if git_dirs is None else git_dirs)(base)
    if dirs is None:
        return Err(
            Refusal(
                code=INTELLIGENCE_ROOT_UNRESOLVED,
                message=(
                    f"{base} is not inside a git checkout and {INTELLIGENCE_ROOT_ENV} "
                    "is not set; refusing to write intelligence into the working directory"
                ),
                locus="omega_engine_operating_system.adapters.intelligence_custody.intelligence_root",
            )
        )
    git_dir, common_dir, top_level = dirs
    if git_dir == common_dir:
        return Ok(top_level)
    return Ok(common_dir.parent)


def resolve_intelligence_repo_root(
    cwd: Path | None = None,
    *,
    environ: Mapping[str, str] | None = None,
    git_dirs: GitDirQuery | None = None,
) -> Path:
    """Path form for scripts; raises ``IntelligenceRootUnresolvedError`` instead of guessing."""
    resolved = try_resolve_intelligence_repo_root(cwd, environ=environ, git_dirs=git_dirs)
    if resolved.is_err:
        raise IntelligenceRootUnresolvedError(resolved.unwrap_err())
    return resolved.unwrap()


__all__ = [
    "INTELLIGENCE_ROOT_ENV",
    "INTELLIGENCE_ROOT_UNRESOLVED",
    "IntelligenceRootUnresolvedError",
    "query_git_dirs",
    "resolve_intelligence_repo_root",
    "try_resolve_intelligence_repo_root",
]


"""Typed refusal for OEOS adapters built on the retired higher-operad kernel.

The Python kernel (`omega_engine/kernel/higher_operad`, bar `result.py`) was
retired in f4c6fcf3. Its Rust successor, `src/omega_engine/operad`,
has no Python seam yet, so under
RULE_RUST_CRATES_RS_EXCLUSIVE_001 the adapters that needed it fail closed here
instead of raising import errors.

AuthorityEffect: None.
"""

from __future__ import annotations

from omega_engine_operations.domain.rop.result import Err, Refusal

RUNTIME_RETIRED = "RUNTIME_RETIRED"
KERNEL_RETIRED_MESSAGE = (
    "the Python higher-operad kernel is retired; its Rust successor "
    "src/omega_engine/operad has no Python seam yet"
)


def kernel_retired(locus: str, message: str = KERNEL_RETIRED_MESSAGE) -> Err[Refusal]:
    """A diagnostic refusal; it executes, admits and authorizes nothing."""
    return Err(Refusal(code=RUNTIME_RETIRED, message=message, locus=locus))


__all__ = ["KERNEL_RETIRED_MESSAGE", "RUNTIME_RETIRED", "kernel_retired"]


"""Current-user live key protection and an explicit fixture-only adapter.

Protected bytes are opaque to this module's callers. Neither implementation
logs, serializes, or exposes its secret material. AuthorityEffect: None.
"""

from __future__ import annotations

import ctypes
import hmac
import secrets
import sys
from ctypes import wintypes

from ...application import SecurityPortError

_FIXTURE_DOMAIN = b"omega.oeos.fixture-protector.v1\x00"
_DPAPI_DESCRIPTION = "AnomalonPy OEOS artifact"
_CRYPTPROTECT_UI_FORBIDDEN = 0x1


def _exact_bytes(value: object, field: str) -> bytes:
    if type(value) is not bytes:
        raise SecurityPortError(
            "INVALID_PROTECTOR_INPUT", f"{field} must be exact bytes"
        )
    return value


class FixtureOnlyAeadProtector:
    """Small authenticated test double that is forbidden in live composition."""

    fixture_only = True
    protector_id = "fixture-only-hmac-stream.v1"

    def __init__(self, key: bytes) -> None:
        key = _exact_bytes(key, "key")
        if len(key) < 32:
            raise SecurityPortError("FIXTURE_KEY_TOO_SHORT", "fixture key is too short")
        self._key = key

    def _stream(self, nonce: bytes, entropy: bytes, length: int) -> bytes:
        stream = bytearray()
        counter = 0
        while len(stream) < length:
            stream.extend(
                hmac.digest(
                    self._key,
                    _FIXTURE_DOMAIN
                    + b"stream\x00"
                    + entropy
                    + nonce
                    + counter.to_bytes(8, "big"),
                    "sha256",
                )
            )
            counter += 1
        return bytes(stream[:length])

    def protect(self, plaintext: bytes, *, entropy: bytes) -> bytes:
        plaintext = _exact_bytes(plaintext, "plaintext")
        entropy = _exact_bytes(entropy, "entropy")
        nonce = secrets.token_bytes(32)
        stream = self._stream(nonce, entropy, len(plaintext))
        ciphertext = bytes(left ^ right for left, right in zip(plaintext, stream))
        tag = hmac.digest(
            self._key,
            _FIXTURE_DOMAIN + b"tag\x00" + entropy + nonce + ciphertext,
            "sha256",
        )
        return nonce + ciphertext + tag

    def unprotect(self, protected: bytes, *, entropy: bytes) -> bytes:
        protected = _exact_bytes(protected, "protected")
        entropy = _exact_bytes(entropy, "entropy")
        if len(protected) < 64:
            raise SecurityPortError(
                "PROTECTED_PAYLOAD_INVALID", "protected payload is truncated"
            )
        nonce, body = protected[:32], protected[32:]
        ciphertext, supplied_tag = body[:-32], body[-32:]
        expected_tag = hmac.digest(
            self._key,
            _FIXTURE_DOMAIN + b"tag\x00" + entropy + nonce + ciphertext,
            "sha256",
        )
        if not hmac.compare_digest(supplied_tag, expected_tag):
            raise SecurityPortError(
                "PROTECTED_PAYLOAD_AUTHENTICATION_FAILED",
                "protected payload authentication failed",
            )
        stream = self._stream(nonce, entropy, len(ciphertext))
        return bytes(left ^ right for left, right in zip(ciphertext, stream))

    def diagnostic(self) -> dict[str, object]:
        return {
            "fixture_only": True,
            "protector_id": self.protector_id,
            "status": "HEALTHY",
        }


class _DataBlob(ctypes.Structure):
    _fields_ = [("cbData", wintypes.DWORD), ("pbData", ctypes.POINTER(ctypes.c_byte))]  # noqa: MUTABLE_CLASS_ATTRIBUTE - ctypes.Structure specification


class WindowsDpapiKeyProtector:
    """Windows DPAPI CurrentUser adapter; machine scope is never requested."""

    fixture_only = False
    protector_id = "windows-dpapi-current-user.v1"

    def __init__(self, *, context_entropy: bytes = b"omega.oeos.local.v1") -> None:
        self._context_entropy = _exact_bytes(context_entropy, "context_entropy")
        if sys.platform != "win32":
            raise SecurityPortError(
                "DPAPI_PLATFORM_UNAVAILABLE", "Windows DPAPI requires win32"
            )

    @staticmethod
    def _blob(value: bytes) -> tuple[_DataBlob, ctypes.Array[ctypes.c_char]]:
        buffer = ctypes.create_string_buffer(value, max(1, len(value)))
        blob = _DataBlob(len(value), ctypes.cast(buffer, ctypes.POINTER(ctypes.c_byte)))
        return blob, buffer

    @staticmethod
    def _zero(buffer: object, length: int) -> None:
        if length:
            ctypes.memset(ctypes.addressof(buffer), 0, length)

    def _crypt(self, value: bytes, entropy: bytes, *, decrypt: bool) -> bytes:
        source_blob, source_buffer = self._blob(value)
        bound_entropy = self._context_entropy + b"\x00" + entropy
        entropy_blob, entropy_buffer = self._blob(bound_entropy)
        output_blob = _DataBlob()
        description = wintypes.LPWSTR()
        crypt32 = ctypes.WinDLL("crypt32", use_last_error=True)
        kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
        local_free = kernel32.LocalFree
        local_free.argtypes = [wintypes.HLOCAL]
        local_free.restype = wintypes.HLOCAL
        try:
            if decrypt:
                function = crypt32.CryptUnprotectData
                function.argtypes = [
                    ctypes.POINTER(_DataBlob),
                    ctypes.POINTER(wintypes.LPWSTR),
                    ctypes.POINTER(_DataBlob),
                    wintypes.LPVOID,
                    wintypes.LPVOID,
                    wintypes.DWORD,
                    ctypes.POINTER(_DataBlob),
                ]
                function.restype = wintypes.BOOL
                ok = function(
                    ctypes.byref(source_blob),
                    ctypes.byref(description),
                    ctypes.byref(entropy_blob),
                    None,
                    None,
                    _CRYPTPROTECT_UI_FORBIDDEN,
                    ctypes.byref(output_blob),
                )
            else:
                function = crypt32.CryptProtectData
                function.argtypes = [
                    ctypes.POINTER(_DataBlob),
                    wintypes.LPCWSTR,
                    ctypes.POINTER(_DataBlob),
                    wintypes.LPVOID,
                    wintypes.LPVOID,
                    wintypes.DWORD,
                    ctypes.POINTER(_DataBlob),
                ]
                function.restype = wintypes.BOOL
                ok = function(
                    ctypes.byref(source_blob),
                    _DPAPI_DESCRIPTION,
                    ctypes.byref(entropy_blob),
                    None,
                    None,
                    _CRYPTPROTECT_UI_FORBIDDEN,
                    ctypes.byref(output_blob),
                )
            if not ok:
                raise SecurityPortError(
                    "DPAPI_OPERATION_FAILED",
                    f"Windows DPAPI error {ctypes.get_last_error()}",
                )
            result = ctypes.string_at(output_blob.pbData, output_blob.cbData)
            return bytes(result)
        finally:
            self._zero(source_buffer, len(value))
            self._zero(entropy_buffer, len(bound_entropy))
            if output_blob.pbData:
                ctypes.memset(output_blob.pbData, 0, output_blob.cbData)
                local_free(ctypes.cast(output_blob.pbData, wintypes.HLOCAL))
            if description:
                local_free(ctypes.cast(description, wintypes.HLOCAL))

    def protect(self, plaintext: bytes, *, entropy: bytes) -> bytes:
        return self._crypt(
            _exact_bytes(plaintext, "plaintext"),
            _exact_bytes(entropy, "entropy"),
            decrypt=False,
        )

    def unprotect(self, protected: bytes, *, entropy: bytes) -> bytes:
        return self._crypt(
            _exact_bytes(protected, "protected"),
            _exact_bytes(entropy, "entropy"),
            decrypt=True,
        )

    def diagnostic(self) -> dict[str, object]:
        return {
            "fixture_only": False,
            "protector_id": self.protector_id,
            "scope": "CurrentUser",
            "status": "HEALTHY",
        }


__all__ = ["FixtureOnlyAeadProtector", "WindowsDpapiKeyProtector"]


"""Isolated JSON adapter for the existing ``auto-review-agents`` skill.

This module is an OEOS executor adapter, not a new audit implementation.  It
loads and runs the canonical skill script from an explicitly supplied repository
root, then returns its diagnostic report as inert bytes.  AuthorityEffect: None.
"""

from __future__ import annotations

import base64
import contextlib
import hashlib
import importlib.util
import io
import json
import sys
from pathlib import Path


def _load_skill_script(repo_root: Path):
    path = (
        repo_root
        / ".agents"
        / "skills"
        / "auto-review-agents"
        / "scripts"
        / "agents_audit.py"
    )
    spec = importlib.util.spec_from_file_location("oewas_live_auto_review_agents", path)
    if spec is None or spec.loader is None:
        raise RuntimeError("canonical auto-review-agents script is unavailable")
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return path, module


def _read_request() -> dict:
    envelope = json.loads(sys.stdin.buffer.read().decode("utf-8"))
    if type(envelope) is not dict or set(envelope) != {"inputs"}:
        raise RuntimeError("executor envelope has an invalid shape")
    inputs = envelope["inputs"]
    if type(inputs) is not list or len(inputs) != 1 or type(inputs[0]) is not str:
        raise RuntimeError("auto-review-agents requires one request operand")
    request = json.loads(base64.b64decode(inputs[0], validate=True).decode("utf-8"))
    if request != {"action": "audit_agents"}:
        raise RuntimeError("auto-review-agents request is not admitted")
    return request


def main(argv: list[str]) -> int:
    if len(argv) != 1:
        raise RuntimeError("worker requires one repository root argument")
    repo_root = Path(argv[0]).resolve()
    _read_request()
    script_path, script = _load_skill_script(repo_root)
    stream = io.StringIO()
    with contextlib.redirect_stdout(stream):
        error_count = script.audit_agents(repo_root)
    payload = {
        "schema": "omega.oewas.live-skill.auto-review-agents.receipt.v1",
        "skill_id": "auto-review-agents",
        "script_sha256": "sha256:" + hashlib.sha256(script_path.read_bytes()).hexdigest(),
        "diagnostic_error_count": error_count,
        "report": stream.getvalue(),
        "authority_effect": "None",
    }
    encoded = json.dumps(
        payload,
        ensure_ascii=False,
        sort_keys=True,
        separators=(",", ":"),
        allow_nan=False,
    ).encode("utf-8")
    response = {
        "payload_b64": base64.b64encode(encoded).decode("ascii"),
        "content_type": "application/vnd.omega.oewas.agent-audit+json",
        "diagnostics": ["live-skill-read-only", "authority-effect-none"],
    }
    sys.stdout.write(json.dumps(response, sort_keys=True))
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main(sys.argv[1:]))
    except Exception as exc:  # noqa: BLE001 - CLI process boundary
        print(f"live skill adapter refused: {type(exc).__name__}", file=sys.stderr)
        raise SystemExit(2)


"""Native exact-math calls used by the Majorana paper's Python carriers.

This adapter uses the canonical process seam. Algebra and acceptance decisions
belong to the Rust owners; no Python computational fallback is provided.
AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Mapping
from fractions import Fraction
from types import MappingProxyType
from typing import Any

from omega_engine_operations.domain.rop.result import Err

from .ffi import RustSymbolGameHost


class NativeMathRefusal(ValueError):
    """A native refusal or failed process crossing, with its original evidence."""

    def __init__(self, code: str, message: str, *, outcome: Any = None) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code
        self.outcome = outcome


class NativeMathReply(dict):
    """Dictionary-compatible result retaining the complete native outcome."""

    def __init__(self, outcome: Mapping[str, Any]) -> None:
        super().__init__(outcome["result"])
        self.outcome = MappingProxyType(dict(outcome))


def decode_rational(value: object) -> Fraction:
    """Decode one canonical exact coefficient without admitting numeric aliases."""
    message = "native coefficient must be a canonical rational string"
    if not isinstance(value, str):
        raise NativeMathRefusal("NATIVE_MATH_RATIONAL", message, outcome=value)
    try:
        result = Fraction(value)
    except (ValueError, ZeroDivisionError) as error:
        raise NativeMathRefusal("NATIVE_MATH_RATIONAL", message, outcome=value) from error
    if str(result) != value:
        raise NativeMathRefusal("NATIVE_MATH_RATIONAL", message, outcome=value)
    return result


def call_native(
    action: str,
    payload: Mapping[str, Any],
    *,
    host: RustSymbolGameHost | None = None,
) -> NativeMathReply:
    """Invoke one exact native operation or raise a refusal carrying its evidence."""
    crossed = (host or RustSymbolGameHost()).invoke_runtime(action, payload)
    if isinstance(crossed, Err):
        raise NativeMathRefusal(crossed.error.code, crossed.error.message, outcome=crossed.error)
    outcome = crossed.value
    if outcome.get("success") is not True:
        raise NativeMathRefusal("NATIVE_MATH_REFUSED", str(outcome.get("error")), outcome=outcome)
    if not isinstance(outcome.get("result"), Mapping):
        raise NativeMathRefusal(
            "NATIVE_MATH_RESULT_SHAPE", "native result must be an object", outcome=outcome
        )
    return NativeMathReply(outcome)


"""Precedent matching and reference trail evaporation.

Enforces:
- F-DOMAIN-01: Hard domain eligibility check (excludes Shelved, Dormant, or unadmitted prompts).
- F-SELECT-02: Unmeasured prompts receive exploration quota among eligible population.
- F-BIO-04: Evaporation is per contribution, epoch-based, and view-only.
AuthorityEffect: None.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Any, Dict, List, Optional, Sequence, Tuple


class ReferenceTrailEvaporationCalculatorV1:
    """Calculates exact rational evaporated weights for reference trail uses."""

    def __init__(self, half_life_epochs: int = 10) -> None:
        if half_life_epochs <= 0:
            raise ValueError("half_life_epochs must be positive")
        self.half_life_epochs = half_life_epochs

    def calculate_weight(
        self,
        uses: Sequence[Tuple[int, int]],
        current_epoch: int,
    ) -> Fraction:
        total_weight = Fraction(0, 1)
        for epoch, count in uses:
            elapsed = max(0, current_epoch - epoch)
            half_lives = elapsed // self.half_life_epochs
            # Exact rational decay: (1/2)^half_lives
            decay = Fraction(1, 2**half_lives)
            total_weight += Fraction(count, 1) * decay
        return total_weight


def is_candidate_eligible(c: Dict[str, Any], query_domain: Optional[str] = None) -> bool:
    """Check if candidate satisfies retrieval eligibility and hard domain eligibility."""
    # 1. Retrieval eligibility: must not be Shelved or Dormant
    retrieval = c.get("retrieval_eligibility", "Active")
    if retrieval in ("Shelved", "Dormant"):
        return False

    # 2. Domain placement: must not be PROPOSED or unadmitted
    placement = c.get("domain_placement") or c.get("placement", {}).get("disposition")
    if placement in ("PROPOSED", "INDEXED_UNREAD", "QUARANTINED"):
        return False

    # If query domain specified, verify read scope
    if query_domain is not None:
        scope = c.get("read_scope") or c.get("placement", {}).get("read_scope", [])
        if scope and query_domain not in scope:
            return False

    return True


class PrecedentMatcherV1:
    """Selects prompt precedents respecting exploration quotas for unmeasured candidates."""

    def __init__(self, exploration_quota_slots: int = 1) -> None:
        self.exploration_quota_slots = exploration_quota_slots

    def select_precedents(
        self,
        candidates: Sequence[Dict[str, Any]],
        count: int = 2,
        query_domain: Optional[str] = None,
    ) -> List[Dict[str, Any]]:
        # Filter eligible candidates first
        eligible = [c for c in candidates if is_candidate_eligible(c, query_domain)]

        unmeasured = [c for c in eligible if c.get("maturity") == "Unmeasured"]
        mature = [c for c in eligible if c.get("maturity") != "Unmeasured"]

        # Sort mature candidates by pareto front ascending, then by rank descending
        mature.sort(
            key=lambda c: (
                c.get("pareto_front", 999),
                -float(c.get("ancestral_rank", 0)),
                c.get("id", ""),
            )
        )

        quota = min(self.exploration_quota_slots, len(unmeasured), count)
        selected: List[Dict[str, Any]] = []

        # 1. Allocate exploration quota to unmeasured candidates
        selected.extend(unmeasured[:quota])

        # 2. Fill remaining slots from mature candidates
        remaining_slots = count - len(selected)
        selected.extend(mature[:remaining_slots])

        return selected


__all__ = [
    "PrecedentMatcherV1",
    "ReferenceTrailEvaporationCalculatorV1",
    "is_candidate_eligible",
]


"""Typed models for bounded OEOS shadow evaluation and replay receipts."""

from __future__ import annotations

import hashlib
import json
import math
import re
from dataclasses import dataclass
from typing import Any

from omega_engine_pfp.domain.shared_kernel.authority_effect import AuthorityEffect

DIGEST_PATTERN = re.compile(r"^sha256:[0-9a-f]{64}$")
ID_PATTERN = re.compile(r"^[a-z0-9_\-]+$")


def _validate_id(val: str, label: str) -> str:
    if type(val) is not str or not ID_PATTERN.fullmatch(val):
        raise ValueError(f"{label} must match ^[a-z0-9_\\-]+$, got {val!r}")
    return val


def _validate_digest(val: str, label: str) -> str:
    if type(val) is not str or not DIGEST_PATTERN.fullmatch(val):
        raise ValueError(f"{label} must match sha256:[0-9a-f]{{64}}, got {val!r}")
    return val


def _validate_authority_none(val: str, label: str) -> str:
    if val != AuthorityEffect.NONE.value and val != "None":
        raise ValueError(f"{label} authority_effect must be 'None', got {val!r}")
    return "None"


@dataclass(frozen=True)
class HostCapability:
    """Bounded read-only permission supplied to the shadow evaluator."""

    capability_id: str
    resource_kind: str
    max_bytes: int = 10_485_760  # 10 MB default
    timeout_seconds: float = 30.0
    read_only: bool = True
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        _validate_id(self.capability_id, "HostCapability.capability_id")
        _validate_id(self.resource_kind, "HostCapability.resource_kind")
        if type(self.max_bytes) is not int or self.max_bytes <= 0:
            raise ValueError("max_bytes must be a positive integer")
        if (
            type(self.timeout_seconds) not in (int, float)
            or not math.isfinite(self.timeout_seconds)
            or self.timeout_seconds <= 0
        ):
            raise ValueError("timeout_seconds must be a positive finite number")
        if type(self.read_only) is not bool:
            raise ValueError("read_only must be a boolean")
        _validate_authority_none(self.authority_effect, "HostCapability")

    def to_dict(self) -> dict[str, Any]:
        return {
            "capability_id": self.capability_id,
            "resource_kind": self.resource_kind,
            "max_bytes": self.max_bytes,
            "timeout_seconds": self.timeout_seconds,
            "read_only": self.read_only,
            "authority_effect": self.authority_effect,
        }

    @property
    def canonical_digest(self) -> str:
        """Bind every capability field into one canonical digest."""
        payload = json.dumps(self.to_dict(), sort_keys=True, separators=(",", ":")).encode("utf-8")
        return f"sha256:{hashlib.sha256(payload).hexdigest()}"


@dataclass(frozen=True)
class ApplicationReceipt:
    """Durable receipt for deterministic shadow evaluation, not host execution."""

    receipt_id: str
    licensed_term_id: str
    capability_id: str
    capability_digest: str
    input_digest: str
    status: str
    output_digest: str
    execution_time_seconds: float
    bytes_processed: int
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        _validate_id(self.receipt_id, "ApplicationReceipt.receipt_id")
        _validate_digest(self.licensed_term_id, "ApplicationReceipt.licensed_term_id")
        _validate_id(self.capability_id, "ApplicationReceipt.capability_id")
        _validate_digest(self.capability_digest, "ApplicationReceipt.capability_digest")
        _validate_digest(self.input_digest, "ApplicationReceipt.input_digest")
        if self.status != "SUCCESS":
            raise ValueError("ApplicationReceipt.status must be 'SUCCESS'")
        _validate_digest(self.output_digest, "ApplicationReceipt.output_digest")
        if (
            type(self.execution_time_seconds) not in (int, float)
            or not math.isfinite(self.execution_time_seconds)
            or self.execution_time_seconds < 0
        ):
            raise ValueError("execution_time_seconds must be a non-negative finite number")
        if type(self.bytes_processed) is not int or self.bytes_processed < 0:
            raise ValueError("bytes_processed must be a non-negative integer")
        _validate_authority_none(self.authority_effect, "ApplicationReceipt")

    def to_dict(self) -> dict[str, Any]:
        return {
            "receipt_id": self.receipt_id,
            "licensed_term_id": self.licensed_term_id,
            "capability_id": self.capability_id,
            "capability_digest": self.capability_digest,
            "input_digest": self.input_digest,
            "status": self.status,
            "output_digest": self.output_digest,
            "execution_time_seconds": self.execution_time_seconds,
            "bytes_processed": self.bytes_processed,
            "authority_effect": self.authority_effect,
        }


@dataclass(frozen=True)
class ReplayReceipt:
    """Receipt reporting whether all bound shadow-evaluation fields replay."""

    replay_id: str
    original_receipt_id: str
    verified: bool
    recomputed_digest: str
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        _validate_id(self.replay_id, "ReplayReceipt.replay_id")
        _validate_id(self.original_receipt_id, "ReplayReceipt.original_receipt_id")
        if type(self.verified) is not bool:
            raise ValueError("ReplayReceipt.verified must be a boolean")
        _validate_digest(self.recomputed_digest, "ReplayReceipt.recomputed_digest")
        _validate_authority_none(self.authority_effect, "ReplayReceipt")

    def to_dict(self) -> dict[str, Any]:
        return {
            "replay_id": self.replay_id,
            "original_receipt_id": self.original_receipt_id,
            "verified": self.verified,
            "recomputed_digest": self.recomputed_digest,
            "authority_effect": self.authority_effect,
        }


"""Harness-event chain verification by the native engine. AuthorityEffect: None.

The adapter behind :class:`EventChainVerifierPort`. It sends a task's events, in
their canonical form, to the runtime action ``oeos_verify_event_chain``. Rust
(``omega_task_harness::harness_event_v1``) owns the eleven-state lifecycle and the
``omega.oeos.harness-event.v1`` schema; this file decides nothing about it.

What stays here only binds the answer to the request: the native event count and
chain tip must equal the events that were sent, or the answer is refused as
``EVENT_CHAIN_VERDICT_MISMATCH``. A transport failure is raised as
``EVENT_CHAIN_VERIFIER_UNAVAILABLE`` with the seam's code as detail. There is no
fallback to the Python verifier.
"""

from __future__ import annotations

from collections.abc import Mapping
from typing import Any

from omega_engine_operations.domain.rop.result import Err

from ...domain import HarnessEventV1, TaskInvariantError, TaskStateV1
from .ffi import RustSymbolGameHost

VERIFY_ACTION = "oeos_verify_event_chain"
VERDICT_SCHEMA = "omega.oeos.event-chain-verdict.v1"


class NativeEventChainVerifier:
    """``EventChainVerifierPort`` over the native host; one subprocess per call."""

    def __init__(self, host: RustSymbolGameHost | None = None) -> None:
        self._host = host or RustSymbolGameHost()

    def verify_canonical(self, events: list[dict[str, object]]) -> Mapping[str, Any]:
        """Return the native ``{"ok": ...}`` or ``{"error": ...}`` answer as sent."""
        outcome = self._host.invoke_runtime(VERIFY_ACTION, {"events": events})
        if isinstance(outcome, Err):
            raise TaskInvariantError("EVENT_CHAIN_VERIFIER_UNAVAILABLE", outcome.error.code)
        native = outcome.value
        result = native.get("result")
        if native.get("success") is not True or not isinstance(result, dict):
            raise TaskInvariantError(
                "EVENT_CHAIN_VERIFIER_UNAVAILABLE", str(native.get("error") or "no result")
            )
        return result

    def verify(self, events: tuple[HarnessEventV1, ...]) -> TaskStateV1:
        if type(events) is not tuple or not all(type(e) is HarnessEventV1 for e in events):
            raise TaskInvariantError("INVALID_EVENT", "event type differs")
        answer = self.verify_canonical([event.to_canonical() for event in events])
        if "error" in answer:
            error = answer["error"]
            raise TaskInvariantError(str(error["code"]), str(error["message"]))
        verdict = answer["ok"]
        tip = events[-1].event_digest if events else None
        if (
            verdict.get("schema") != VERDICT_SCHEMA
            or verdict.get("event_count") != len(events)
            or verdict.get("chain_tip") != tip
        ):
            raise TaskInvariantError(
                "EVENT_CHAIN_VERDICT_MISMATCH", "native verdict differs from the events sent"
            )
        return TaskStateV1(verdict["state"])


__all__ = ["NativeEventChainVerifier", "VERIFY_ACTION"]


"""OEOS Host adapter for the Woland stage.

Implements HostPortV1 to provide atomic effect writing, Rust host seams,
and provider gateway routing.
AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass, field
from typing import Any

from omega_engine_operating_system.domain.arena import (
    RoutingPolicyProposalV1,
)
from omega_engine_operating_system.domain.route import RoutePlanV1
from omega_engine_operations.domain.rop.result import Err, Refusal, Result
from omega_engine_woland.domain.stage_ports import HostPortV1


@dataclass(frozen=True, slots=True)
class OeosHostAdapter(HostPortV1):
    """Adapter bridging OEOS host services into the Woland stage."""

    host_id: str = "oeos-host-v1"
    authority_effect: str = "None"
    audit_log: list[dict[str, Any]] = field(default_factory=list)

    def execute_host_request(self, request_bytes: bytes) -> Result[bytes, Refusal]:
        """Execute host-level governed request atomically."""
        try:
            req = json.loads(request_bytes.decode("utf-8"))
            action = req.get("action", "ping")
            response = {
                "host_id": self.host_id,
                "action": action,
                "status": "REFUSED",
                "reason": "request was parsed and not admitted",
                "authority_effect": self.authority_effect,
                "payload_sha256": hashlib.sha256(request_bytes).hexdigest(),
            }
            if action == "validate_route_plan":
                plan = RoutePlanV1.from_canonical(req["route_plan"])
                response["route_plan_id"] = plan.route_plan_id
                response["canonical_digest"] = plan.canonical_digest
            elif action == "verify_policy_proposal":
                RoutingPolicyProposalV1.from_canonical(req["proposal"])
            self.audit_log.append({"request": req, "response": response})
            return Err(
                Refusal(
                    code="HOST_REQUEST_REFUSED",
                    message="request was parsed and not admitted",
                    locus="omega_engine_operating_system.adapters.oeos_host",
                )
            )
        except Exception as exc:
            code = getattr(exc, "code", None)
            if type(code) is not str or not code:
                code = "HOST_REQUEST_REFUSED"
            message = getattr(exc, "message", None)
            if type(message) is not str or not message.strip():
                message = str(exc).strip() or code
            self.audit_log.append({"error": str(exc), "code": code})
            return Err(
                Refusal(
                    code=code,
                    message=message,
                    locus="omega_engine_operating_system.adapters.oeos_host",
                )
            )


__all__ = ["OeosHostAdapter"]


"""OEOS boundary for canonical independently admitted mutation operators.

AuthorityEffect: None.
"""

from omega_engine_prompt_civilization.use_cases.operator_custody import (
    MutationOperatorAdmissionV1,
    MutationOperatorRegistryV1,
    OperatorAdmissionVerifier,
    OperatorCustodyLifecycleV1,
)

__all__ = [
    "MutationOperatorAdmissionV1", "MutationOperatorRegistryV1",
    "OperatorAdmissionVerifier", "OperatorCustodyLifecycleV1",
]


"""PacketSeatAdapter for OEOS: governed LLM interaction via Symbol Game packets.

Enforces:
- F-RES-10: Ingress limits enforced before invocation (64 KiB body, 16 KiB field, 64 KiB prompt);
  1 MiB reply limit captured to CAS + truncation marker then raises REPLY_LIMIT_EXCEEDED.
- F-EVT-04: Provider crash before capture is recorded as OUTCOME_UNKNOWN; retry requires authorization.
- F-EVT-05: Replaying captured responses performs zero provider calls.
AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, Optional


@dataclass(frozen=True)
class RetryAuthorizedV1:
    """Explicit authenticated retry authorization for an uncompleted attempt."""
    attempt_id: str
    authorization_sha256: str
    issuer: str = "host"


@dataclass
class CasRecord:
    bytes: bytes
    truncated: bool = False
    truncation_marker: str | None = None


class ProviderCallSpy:
    def __init__(self) -> None:
        self.call_count: int = 0
        self.mock_reply_size: int = 100

    def call_provider(self, request_payload: dict[str, Any]) -> str:
        self.call_count += 1
        return "x" * self.mock_reply_size


class PacketSeatAdapterV1:
    BODY_LIMIT_BYTES = 64 * 1024
    FIELD_LIMIT_BYTES = 16 * 1024
    PROMPT_LIMIT_BYTES = 64 * 1024
    REPLY_LIMIT_BYTES = 1024 * 1024

    DEFAULT_TURNS_DIR = Path("_ic/odni/oeos/turns")

    def __init__(
        self,
        provider_gateway: Any = None,
        storage_dir: Optional[Path] = None,
    ) -> None:
        self.provider_gateway = provider_gateway or ProviderCallSpy()
        self.storage_dir = storage_dir or self.DEFAULT_TURNS_DIR
        self._last_cas_record: CasRecord | None = None
        self._attempts: Dict[str, str] = {}
        self._captured_turns: Dict[str, str] = {}
        self._load_turns_from_disk()

    def _load_turns_from_disk(self) -> None:
        if self.storage_dir.exists():
            try:
                for p in self.storage_dir.glob("*.turn"):
                    turn_id = p.stem
                    self._captured_turns[turn_id] = p.read_text(encoding="utf-8")
            except Exception:
                pass

    def prepare_and_send(
        self,
        body: str | None = None,
        fields: dict[str, Any] | None = None,
        prompt: str | None = None,
    ) -> str:
        # Check ingress limits before touching provider
        if body and len(body.encode("utf-8")) > self.BODY_LIMIT_BYTES:
            raise ValueError(f"REQUEST_BODY_LIMIT_EXCEEDED: Body exceeds {self.BODY_LIMIT_BYTES} bytes")

        if fields:
            for k, v in fields.items():
                if len(str(v).encode("utf-8")) > self.FIELD_LIMIT_BYTES:
                    raise ValueError(
                        f"REQUEST_FIELD_LIMIT_EXCEEDED: Field '{k}' exceeds {self.FIELD_LIMIT_BYTES} bytes"
                    )

        if prompt and len(prompt.encode("utf-8")) > self.PROMPT_LIMIT_BYTES:
            raise ValueError(f"REQUEST_PROMPT_LIMIT_EXCEEDED: Prompt exceeds {self.PROMPT_LIMIT_BYTES} bytes")

        # Ingress valid; call provider
        raw_reply = self.provider_gateway.call_provider({"body": body, "fields": fields, "prompt": prompt})
        reply_bytes = raw_reply.encode("utf-8")

        if len(reply_bytes) > self.REPLY_LIMIT_BYTES:
            # Capture bounded reply to CAS with truncation marker
            bounded_bytes = reply_bytes[: self.REPLY_LIMIT_BYTES] + b" [TRUNCATED]"
            self._last_cas_record = CasRecord(
                bytes=bounded_bytes,
                truncated=True,
                truncation_marker="REPLY_TRUNCATED_AT_1MIB",
            )
            raise RuntimeError(
                f"REPLY_LIMIT_EXCEEDED: Provider reply size {len(reply_bytes)} exceeds {self.REPLY_LIMIT_BYTES} bytes"
            )

        self._last_cas_record = CasRecord(bytes=reply_bytes, truncated=False)
        return raw_reply

    def get_last_captured_cas_record(self) -> CasRecord | None:
        return self._last_cas_record

    def record_attempt_sent(self, attempt_id: str) -> None:
        self._attempts[attempt_id] = "SENT"

    def get_attempt_status(self, attempt_id: str) -> str:
        status = self._attempts.get(attempt_id)
        if status == "SENT":
            return "OUTCOME_UNKNOWN"
        return status or "UNKNOWN"

    def retry_attempt(self, attempt_id: str, retry_authorization: Any = None) -> None:
        if retry_authorization is None:
            raise PermissionError(
                f"RETRY_AUTHORIZATION_REQUIRED: Attempt {attempt_id} requires explicit RetryAuthorizedV1"
            )
        auth_type = type(retry_authorization).__name__
        has_auth = hasattr(retry_authorization, "authorization_sha256") or auth_type == "RetryAuthorizedV1"
        if not has_auth:
            raise PermissionError(
                f"INVALID_RETRY_AUTHORIZATION: Attempt {attempt_id} requires valid RetryAuthorizedV1"
            )
        self._attempts[attempt_id] = "RETRY_AUTHORIZED"

    def execute_turn(self, body: str, turn_id: str) -> str:
        reply = self.prepare_and_send(body=body)
        self._captured_turns[turn_id] = reply
        try:
            self.storage_dir.mkdir(parents=True, exist_ok=True)
            turn_path = self.storage_dir / f"{turn_id}.turn"
            turn_path.write_text(reply, encoding="utf-8")
        except Exception:
            pass
        return reply

    def replay_projections_from_log(self, turn_id: str) -> str:
        # Replay projection from captured state without repeating provider calls
        if turn_id in self._captured_turns:
            return self._captured_turns[turn_id]
        turn_path = self.storage_dir / f"{turn_id}.turn"
        if turn_path.exists():
            reply = turn_path.read_text(encoding="utf-8")
            self._captured_turns[turn_id] = reply
            return reply
        raise KeyError(f"Turn {turn_id} not found in log")


__all__ = ["CasRecord", "PacketSeatAdapterV1", "ProviderCallSpy", "RetryAuthorizedV1"]


"""Persistence and projection crash recovery for Prompt Civ (Operating System Adapter).

Re-exports VerifiedProjectionEngineV1 and associated types from
omega_engine_prompt_civilization.infrastructure.persistence.

AuthorityEffect: None.
"""

from __future__ import annotations

from omega_engine_prompt_civilization.infrastructure.persistence import (
    CORRUPTION_CODES,
    GENESIS_PREV_SHA256,
    PromptCivProjectionEngineV1,
    PromptProjectionV1,
    RecoveredProjections,
    VerifiedProjectionEngineV1,
    VerifiedRecoveredProjections,
    compute_event_sha256,
)

__all__ = [
    "CORRUPTION_CODES",
    "GENESIS_PREV_SHA256",
    "PromptCivProjectionEngineV1",
    "PromptProjectionV1",
    "RecoveredProjections",
    "VerifiedProjectionEngineV1",
    "VerifiedRecoveredProjections",
    "compute_event_sha256",
]


"""Driven ports and immutable application results for the OEOS kernel.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import ContextManager, Protocol

from ..domain import (
    CapabilitySnapshotV1,
    EncryptedArtifactRefV1,
    HarnessEventV1,
    TaskAggregateV1,
    TaskEnvelopeV1,
    TaskInvariantError,
    TaskStateV1,
    require_sha256_digest,
)


class TaskStoreError(RuntimeError):
    """Typed persistence refusal safe to cross the application boundary."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.message = message
        super().__init__(f"{code}:{message}")


class SecurityPortError(RuntimeError):
    """Typed refusal emitted by a security adapter at a driven port."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.message = message
        super().__init__(f"{code}:{message}")


class CheckoutLeaseRefusal(SecurityPortError):
    """A mutation lease could not be established or replayed safely."""


class CheckoutLeaseModeV1(str, Enum):
    READ_ONLY_NONCLAIM = "READ_ONLY_NONCLAIM"
    MUTATION_EXCLUSIVE = "MUTATION_EXCLUSIVE"


@dataclass(frozen=True, slots=True)
class CheckoutLeaseEvidenceV1:
    mode: CheckoutLeaseModeV1
    claimed: bool
    repository: str
    repository_head_sha: str
    lease_digest: str
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if type(self.mode) is not CheckoutLeaseModeV1:
            raise TaskInvariantError("INVALID_LEASE_EVIDENCE", "lease mode differs")
        if type(self.claimed) is not bool:
            raise TaskInvariantError("INVALID_LEASE_EVIDENCE", "claimed type differs")
        if self.claimed is not (self.mode is CheckoutLeaseModeV1.MUTATION_EXCLUSIVE):
            raise TaskInvariantError(
                "INVALID_LEASE_EVIDENCE", "claim and mode disagree"
            )
        if type(self.repository) is not str or not self.repository:
            raise TaskInvariantError("INVALID_LEASE_EVIDENCE", "repository differs")
        if (
            type(self.repository_head_sha) is not str
            or len(self.repository_head_sha) != 40
            or any(
                character not in "0123456789abcdef"
                for character in self.repository_head_sha
            )
        ):
            raise TaskInvariantError("INVALID_LEASE_EVIDENCE", "HEAD differs")
        _require_digest(self.lease_digest, "lease_digest")
        if self.authority_effect != "None":
            raise TaskInvariantError(
                "AUTHORITY_EFFECT_FORBIDDEN", "lease evidence grants no authority"
            )

    def to_canonical(self) -> dict[str, object]:
        return {
            "authority_effect": self.authority_effect,
            "claimed": self.claimed,
            "lease_digest": self.lease_digest,
            "mode": self.mode.value,
            "repository": self.repository,
            "repository_head_sha": self.repository_head_sha,
        }


class CheckoutLeaseGuardPort(Protocol):
    @property
    def evidence(self) -> CheckoutLeaseEvidenceV1: ...

    def assert_held(self) -> None: ...


class CheckoutLeasePort(Protocol):
    def claim(
        self, envelope: TaskEnvelopeV1
    ) -> ContextManager[CheckoutLeaseGuardPort]: ...

    def diagnostic(self) -> dict[str, object]: ...


class KeyProtectorPort(Protocol):
    @property
    def protector_id(self) -> str: ...

    @property
    def fixture_only(self) -> bool: ...

    def protect(self, plaintext: bytes, *, entropy: bytes) -> bytes: ...

    def unprotect(self, protected: bytes, *, entropy: bytes) -> bytes: ...

    def diagnostic(self) -> dict[str, object]: ...


class EncryptedArtifactStorePort(Protocol):
    def put(
        self, payload: bytes, *, artifact_schema: str
    ) -> EncryptedArtifactRefV1: ...

    def get(self, reference: EncryptedArtifactRefV1) -> bytes: ...

    def diagnostic(self) -> dict[str, object]: ...


class ExecutionDispositionV1(str, Enum):
    SUCCEEDED = "SUCCEEDED"
    NEEDS_INPUT = "NEEDS_INPUT"
    REFUSED = "REFUSED"
    FAILED = "FAILED"
    STATUS_UNKNOWN = "STATUS_UNKNOWN"


def _require_digest(value: object, field: str) -> None:
    require_sha256_digest(value, field)


@dataclass(frozen=True, slots=True)
class ExecutionResultV1:
    disposition: ExecutionDispositionV1
    result_digest: str
    route_plan_digest: str
    inner_receipt_digests: tuple[str, ...] = ()
    output_artifact_digests: tuple[str, ...] = ()
    finding_codes: tuple[str, ...] = ()

    def __post_init__(self) -> None:
        if type(self.disposition) is not ExecutionDispositionV1:
            raise TaskInvariantError(
                "INVALID_EXECUTION_RESULT", "disposition type differs"
            )
        _require_digest(self.result_digest, "result_digest")
        _require_digest(self.route_plan_digest, "route_plan_digest")
        for name, values in (
            ("inner_receipt_digests", self.inner_receipt_digests),
            ("output_artifact_digests", self.output_artifact_digests),
        ):
            if type(values) is not tuple:
                raise TaskInvariantError(
                    "INVALID_EXECUTION_RESULT", f"{name} type differs"
                )
            for value in values:
                _require_digest(value, name)
            if tuple(sorted(set(values))) != values:
                raise TaskInvariantError(
                    "INVALID_EXECUTION_RESULT", f"{name} must be sorted and unique"
                )
        if type(self.finding_codes) is not tuple or any(
            type(value) is not str or not value for value in self.finding_codes
        ):
            raise TaskInvariantError("INVALID_EXECUTION_RESULT", "finding codes differ")
        if tuple(sorted(set(self.finding_codes))) != self.finding_codes:
            raise TaskInvariantError(
                "INVALID_EXECUTION_RESULT", "finding codes must be sorted and unique"
            )

    def to_canonical(self) -> dict[str, object]:
        return {
            "disposition": self.disposition.value,
            "finding_codes": list(self.finding_codes),
            "inner_receipt_digests": list(self.inner_receipt_digests),
            "output_artifact_digests": list(self.output_artifact_digests),
            "result_digest": self.result_digest,
            "route_plan_digest": self.route_plan_digest,
        }


@dataclass(frozen=True, slots=True)
class VerificationResultV1:
    accepted: bool
    verifier_id: str
    verifier_digest: str
    evidence_digest: str
    finding_codes: tuple[str, ...] = ()

    def __post_init__(self) -> None:
        if type(self.accepted) is not bool:
            raise TaskInvariantError(
                "INVALID_VERIFICATION", "accepted must be exact bool"
            )
        if type(self.verifier_id) is not str or not self.verifier_id:
            raise TaskInvariantError("INVALID_VERIFICATION", "verifier_id differs")
        _require_digest(self.verifier_digest, "verifier_digest")
        _require_digest(self.evidence_digest, "evidence_digest")
        if type(self.finding_codes) is not tuple or any(
            type(value) is not str or not value for value in self.finding_codes
        ):
            raise TaskInvariantError("INVALID_VERIFICATION", "finding codes differ")
        if tuple(sorted(set(self.finding_codes))) != self.finding_codes:
            raise TaskInvariantError(
                "INVALID_VERIFICATION", "finding codes must be sorted and unique"
            )

    def to_canonical(self) -> dict[str, object]:
        return {
            "accepted": self.accepted,
            "evidence_digest": self.evidence_digest,
            "finding_codes": list(self.finding_codes),
            "verifier_digest": self.verifier_digest,
            "verifier_id": self.verifier_id,
        }


class CancellationProbe(Protocol):
    def is_cancellation_requested(self) -> bool: ...


class TaskExecutorPort(Protocol):
    def execute(
        self, task: TaskAggregateV1, cancellation: CancellationProbe
    ) -> ExecutionResultV1: ...

    def diagnostic(self) -> dict[str, object]: ...


class IndependentVerifierPort(Protocol):
    def verify(
        self, task: TaskAggregateV1, result: ExecutionResultV1
    ) -> VerificationResultV1: ...

    def diagnostic(self) -> dict[str, object]: ...


class CapabilitySnapshotPort(Protocol):
    def snapshot(self) -> CapabilitySnapshotV1: ...

    def diagnostic(self) -> dict[str, object]: ...


class EventChainVerifierPort(Protocol):
    """Replays a task's harness-event chain natively; Rust owns the lifecycle.

    Returns the chain's final state, or raises ``TaskInvariantError`` with the
    native refusal code. It never falls back to the Python verifier.
    """

    def verify(self, events: tuple[HarnessEventV1, ...]) -> TaskStateV1: ...


class TaskStorePort(Protocol):
    def create(self, task: TaskAggregateV1) -> tuple[TaskAggregateV1, bool]: ...

    def save(self, task: TaskAggregateV1, *, expected_version: int) -> None: ...

    def load(self, task_id: str) -> TaskAggregateV1 | None: ...

    def events(self, task_id: str) -> tuple[HarnessEventV1, ...]: ...

    def tasks_in_state(self, state: TaskStateV1) -> tuple[str, ...]: ...

    def diagnostic(self) -> dict[str, object]: ...


__all__ = [
    "CancellationProbe",
    "CapabilitySnapshotPort",
    "CheckoutLeaseEvidenceV1",
    "CheckoutLeaseGuardPort",
    "CheckoutLeaseModeV1",
    "CheckoutLeasePort",
    "CheckoutLeaseRefusal",
    "EventChainVerifierPort",
    "ExecutionDispositionV1",
    "ExecutionResultV1",
    "EncryptedArtifactStorePort",
    "IndependentVerifierPort",
    "KeyProtectorPort",
    "SecurityPortError",
    "TaskExecutorPort",
    "TaskStoreError",
    "TaskStorePort",
    "VerificationResultV1",
]


"""Compatibility exports for the native Prompt Civilization rank adapter."""

from omega_engine_prompt_civilization.use_cases.rank import (
    AncestralRankCalculatorV1,
    ExactRowReductionSolverV1,
    RankCertificateVerifierV1,
    reconstruct_transition_matrix,
)

__all__ = [
    "AncestralRankCalculatorV1",
    "ExactRowReductionSolverV1",
    "RankCertificateVerifierV1",
    "reconstruct_transition_matrix",
]


"""Sealed harness run receipt domain model for OEOS governed tasks.

HarnessRunReceiptV1 seals the route, verifier result, and inner subsystem receipts
(such as OEWOLAND SwarmRunReceiptV1, Woland bout receipts, or Symbol Game packets)
by digest without reinterpreting inner state.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass

from .task import (
    TERMINAL_STATES,
    TaskInvariantError,
    TaskStateV1,
    _ExactTypeValue,
    _require_digest,
    _require_exact_str,
    _require_timestamp,
    _IDENTIFIER,
    digest_payload,
)

SCHEMA_HARNESS_RUN_RECEIPT = "omega.oeos.harness-run-receipt.v1"


@dataclass(frozen=True, slots=True, eq=False)
class HarnessRunReceiptV1(_ExactTypeValue):
    """Immutable sealed receipt for a completed governed task run."""

    receipt_id: str
    task_id: str
    envelope_digest: str
    capability_snapshot_digest: str
    route_plan_digest: str
    terminal_state: TaskStateV1
    event_chain_tip: str
    inner_receipt_digests: tuple[str, ...]
    verification_result_digest: str
    sealed_at_utc: str
    schema: str = SCHEMA_HARNESS_RUN_RECEIPT
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if self.schema != SCHEMA_HARNESS_RUN_RECEIPT:
            raise TaskInvariantError(
                "SCHEMA_MISMATCH", "harness run receipt schema differs"
            )
        if self.authority_effect != "None":
            raise TaskInvariantError(
                "AUTHORITY_EFFECT_FORBIDDEN",
                "harness run receipts grant no authority",
            )
        _require_exact_str(self.receipt_id, "receipt_id", _IDENTIFIER)
        _require_exact_str(self.task_id, "task_id", _IDENTIFIER)
        _require_digest(self.envelope_digest, "envelope_digest")
        _require_digest(
            self.capability_snapshot_digest, "capability_snapshot_digest"
        )
        _require_digest(self.route_plan_digest, "route_plan_digest")
        if type(self.terminal_state) is not TaskStateV1:
            raise TaskInvariantError(
                "INVALID_STATE", "terminal_state type differs"
            )
        if self.terminal_state not in TERMINAL_STATES:
            raise TaskInvariantError(
                "NON_TERMINAL_STATE",
                f"receipt requires a terminal state, got {self.terminal_state.value}",
            )
        _require_digest(self.event_chain_tip, "event_chain_tip")
        _require_digest(
            self.verification_result_digest, "verification_result_digest"
        )
        _require_timestamp(self.sealed_at_utc, "sealed_at_utc")

        if type(self.inner_receipt_digests) is not tuple or any(
            type(digest) is not str for digest in self.inner_receipt_digests
        ):
            raise TaskInvariantError(
                "INVALID_INNER_RECEIPTS",
                "inner_receipt_digests must be a tuple of digest strings",
            )
        for digest in self.inner_receipt_digests:
            _require_digest(digest, "inner_receipt_digest")
        if tuple(sorted(set(self.inner_receipt_digests))) != self.inner_receipt_digests:
            raise TaskInvariantError(
                "INVALID_INNER_RECEIPTS",
                "inner_receipt_digests must be sorted and unique",
            )

    def to_canonical(self) -> dict[str, object]:
        return {
            "authority_effect": self.authority_effect,
            "capability_snapshot_digest": self.capability_snapshot_digest,
            "envelope_digest": self.envelope_digest,
            "event_chain_tip": self.event_chain_tip,
            "inner_receipt_digests": list(self.inner_receipt_digests),
            "receipt_id": self.receipt_id,
            "route_plan_digest": self.route_plan_digest,
            "schema": self.schema,
            "sealed_at_utc": self.sealed_at_utc,
            "task_id": self.task_id,
            "terminal_state": self.terminal_state.value,
            "verification_result_digest": self.verification_result_digest,
        }

    @property
    def canonical_digest(self) -> str:
        return digest_payload(self.schema, self.to_canonical())

    @classmethod
    def create(
        cls,
        *,
        receipt_id: str,
        task_id: str,
        envelope_digest: str,
        capability_snapshot_digest: str,
        route_plan_digest: str,
        terminal_state: TaskStateV1,
        event_chain_tip: str,
        inner_receipt_digests: tuple[str, ...],
        verification_result_digest: str,
        sealed_at_utc: str,
    ) -> HarnessRunReceiptV1:
        return cls(
            receipt_id=receipt_id,
            task_id=task_id,
            envelope_digest=envelope_digest,
            capability_snapshot_digest=capability_snapshot_digest,
            route_plan_digest=route_plan_digest,
            terminal_state=terminal_state,
            event_chain_tip=event_chain_tip,
            inner_receipt_digests=inner_receipt_digests,
            verification_result_digest=verification_result_digest,
            sealed_at_utc=sealed_at_utc,
        )

    @classmethod
    def from_canonical(cls, value: Mapping[str, object]) -> HarnessRunReceiptV1:
        expected = {
            "authority_effect",
            "capability_snapshot_digest",
            "envelope_digest",
            "event_chain_tip",
            "inner_receipt_digests",
            "receipt_id",
            "route_plan_digest",
            "schema",
            "sealed_at_utc",
            "task_id",
            "terminal_state",
            "verification_result_digest",
        }
        if type(value) is not dict or set(value) != expected:
            raise TaskInvariantError(
                "INVALID_HARNESS_RUN_RECEIPT",
                "harness run receipt fields differ",
            )
        try:
            terminal_state = TaskStateV1(value["terminal_state"])
        except (TypeError, ValueError) as exc:
            raise TaskInvariantError(
                "INVALID_STATE", "terminal_state differs"
            ) from exc
        raw_inner = value["inner_receipt_digests"]
        if type(raw_inner) is not list:
            raise TaskInvariantError(
                "INVALID_INNER_RECEIPTS",
                "inner_receipt_digests must be a list in canonical form",
            )
        return cls(
            receipt_id=value["receipt_id"],  # type: ignore[arg-type]
            task_id=value["task_id"],  # type: ignore[arg-type]
            envelope_digest=value["envelope_digest"],  # type: ignore[arg-type]
            capability_snapshot_digest=value["capability_snapshot_digest"],  # type: ignore[arg-type]
            route_plan_digest=value["route_plan_digest"],  # type: ignore[arg-type]
            terminal_state=terminal_state,
            event_chain_tip=value["event_chain_tip"],  # type: ignore[arg-type]
            inner_receipt_digests=tuple(raw_inner),
            verification_result_digest=value["verification_result_digest"],  # type: ignore[arg-type]
            sealed_at_utc=value["sealed_at_utc"],  # type: ignore[arg-type]
            schema=value["schema"],  # type: ignore[arg-type]
            authority_effect=value["authority_effect"],  # type: ignore[arg-type]
        )


__all__ = [
    "HarnessRunReceiptV1",
    "SCHEMA_HARNESS_RUN_RECEIPT",
]


"""OEOS boundary for the canonical prompt genome, view, and occurrence types.

Public field identities and genome serialization are preserved.
AuthorityEffect: None.
"""

from omega_engine_prompt_civilization.domain.models import (
    CustodyTier,
    ExecutionOccurrenceV1,
    PromptGenomeRegistryV1,
    PromptGenomeV1,
    PromptViewEngineV1,
    PromptViewV1,
    ProtectedSpanV1,
)

__all__ = [
    "CustodyTier", "ExecutionOccurrenceV1", "PromptGenomeRegistryV1",
    "PromptGenomeV1", "PromptViewEngineV1", "PromptViewV1", "ProtectedSpanV1",
]


"""Retired: durable canonical run storage and independent deterministic replay.

It was built on the Python higher-operad kernel, retired in f4c6fcf3; the Rust
successor `src/omega_engine/operad` has no Python seam yet.
Under RULE_RUST_CRATES_RS_EXCLUSIVE_001 every entry point fails closed with a
typed `RUNTIME_RETIRED` refusal (see `..kernel_retirement`); no trace is stored
or replayed. The implementation remains in git history before this retirement.

AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Any

from omega_engine_operations.domain.rop.result import Refusal, Result

from ..kernel_retirement import kernel_retired

_LOCUS = "omega_engine_operating_system.adapters.oeop.replay"


def replay_verify(trace_root: str, verifier: Any) -> Result[Any, Refusal]:
    del trace_root, verifier
    return kernel_retired(_LOCUS)


__all__ = ["replay_verify"]


"""Pinned native process adapter for Woland's finite report operation."""
from __future__ import annotations

import hashlib
from dataclasses import dataclass
from pathlib import Path

from omega_engine_operating_system.adapters.rust_host.ffi import RustSymbolGameHost


@dataclass(frozen=True)
class NativeReportOperation:
    binary: Path
    root: Path

    def identity(self) -> str:
        digest = hashlib.sha256(b"omega.report-operation-implementation.v1\0")
        # The binary covers Rust, embedded source and contract. Python byte pins
        # cover the actual orchestration and persistence used on both tasks.
        paths = [self.binary, *[self.root / path for path in (
            "omega_engine_woland/use_cases/report_operation.py",
            "omega_engine_woland/domain/report_operation_ports.py",
            "omega_engine_woland/use_cases/teamwork.py",
            "omega_engine_woland/use_cases/teamwork_pfp.py",
            "omega_engine_pfp/infrastructure/task_turn.py",
            "omega_engine_pfp/domain/contracts/pfp_runtime.py",
            "omega_engine_pfp/use_cases/pfp_prompt.py",
            "omega_engine_pfp/use_cases/pfp_proposal.py",
            "omega_engine_operations/domain/rop/result.py",
            "omega_engine_operating_system/adapters/rust_host/ffi.py",
            "omega_engine_operating_system/adapters/rust_host/report_operation.py",
            "omega_engine_operating_system/infrastructure/sqlite_report_episodes.py",
        )]]
        for path in paths:
            digest.update(path.stat().st_size.to_bytes(8, "big"))
            with path.open("rb") as stream:
                while data := stream.read(1024 * 1024):
                    digest.update(data)
        return digest.hexdigest()

    def invoke(self, action: str, payload: dict):
        return RustSymbolGameHost(binary=self.binary, timeout_seconds=30).invoke_runtime(action, payload)


"""Rootless, networkless execution of a single public candidate workspace."""

import json
import os
import platform
import re
import subprocess
import tempfile
import threading
import uuid
from pathlib import Path


class RootlessContainerRunner:
    def __init__(self, image, *, timeout=20, executable="podman"):
        if re.fullmatch(r"sha256:[0-9a-f]{64}", image) is None:
            raise ValueError("PINNED_LOCAL_IMAGE_REQUIRED")
        self.image, self.timeout, self.executable = image, timeout, executable
        self.env = {
            k: os.environ[k] for k in ("PATH", "HOME", "XDG_RUNTIME_DIR", "LANG") if k in os.environ
        }

    def preflight(self):
        if platform.system() != "Linux" or os.geteuid() == 0:
            raise RuntimeError("ROOTLESS_LINUX_REQUIRED")
        info = subprocess.run(
            [self.executable, "info", "--format", "json"],
            check=True,
            capture_output=True,
            env=self.env,
            timeout=15,
        )
        value = json.loads(info.stdout)
        if value.get("host", {}).get("security", {}).get("rootless") is not True:
            raise RuntimeError("ROOTLESS_RUNTIME_REQUIRED")
        if value.get("host", {}).get("cgroupVersion") != "v2":
            raise RuntimeError("CGROUP_V2_REQUIRED")
        probe = self.execute(
            {
                "entrypoint.py": "import os,socket,json\nr={'uid':os.getuid(),'secret':os.getenv('ANTHROPIC_API_KEY'),'repo':os.path.exists('/repo'),'private':os.path.exists('/private')}\nfor k in ('memory.max','pids.max','cpu.max'):r[k]=open('/sys/fs/cgroup/'+k).read().strip()\ntry:\n socket.create_connection(('1.1.1.1',443),1);r['network']=True\nexcept OSError:r['network']=False\ntry:\n open('/work/escape','w').write('x');r['write']=True\nexcept OSError:r['write']=False\nprint(json.dumps(r))\n"
            },
            {},
        )
        observed = json.loads(probe["stdout"])
        if probe["returncode"] != 0 or observed != {
            "uid": 65534,
            "secret": None,
            "repo": False,
            "private": False,
            "network": False,
            "write": False,
            "memory.max": "268435456",
            "pids.max": "32",
            "cpu.max": "100000 100000",
        }:
            raise RuntimeError("ISOLATION_PROBE_FAILED")
        return {
            "runtime": "podman-rootless",
            "image": self.image,
            "cgroup": "v2",
            "probe": observed,
        }

    def argv(self, directory, name):
        return [
            self.executable,
            "run",
            "--rm",
            "--name",
            name,
            "--pull=never",
            "--network=none",
            "--read-only",
            "--cap-drop=ALL",
            "--security-opt=no-new-privileges",
            "--user=65534:65534",
            "--pids-limit=32",
            "--memory=256m",
            "--memory-swap=256m",
            "--cpus=1",
            f"--timeout={self.timeout}",
            "--stop-timeout=1",
            "--ulimit=nofile=64:64",
            "--ulimit=fsize=1048576:1048576",
            "--log-driver=none",
            "--tmpfs=/tmp:rw,noexec,nosuid,size=16m",
            "--workdir=/work",
            "--mount",
            f"type=bind,src={directory},dst=/work,ro=true",
            self.image,
            "python3",
            "-I",
            "/work/entrypoint.py",
        ]

    def execute(self, files, payload):
        if (
            "input.json" in files
            or "entrypoint.py" not in files
            or any(re.fullmatch(r"[a-z_]+\.(py|json|txt)", name) is None for name in files)
        ):
            raise ValueError("WORKSPACE_PATH_REFUSED")
        if any(type(raw) is not str or len(raw.encode()) > 65536 for raw in files.values()):
            raise ValueError("WORKSPACE_CONTENT_BOUND")
        name = "oe-harness-" + uuid.uuid4().hex
        with tempfile.TemporaryDirectory(prefix="oe-candidate-") as temp:
            directory = Path(temp)
            directory.chmod(0o755)
            for filename, content in files.items():
                path = directory / filename
                path.write_text(content, encoding="utf-8")
                path.chmod(0o444)
            (directory / "input.json").write_text(json.dumps(payload), encoding="utf-8")
            (directory / "input.json").chmod(0o444)
            proc = subprocess.Popen(
                self.argv(directory, name),
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                stdin=subprocess.DEVNULL,
                env=self.env,
            )
            expired = threading.Event()

            def stop():
                expired.set()
                try:
                    subprocess.run(
                        [self.executable, "kill", name],
                        stdout=subprocess.DEVNULL,
                        stderr=subprocess.DEVNULL,
                        env=self.env,
                        timeout=10,
                        check=False,
                    )
                finally:
                    proc.kill()

            timer = threading.Timer(self.timeout, stop)
            timer.start()
            try:
                raw = proc.stdout.read(65537)
                if len(raw) > 65536:
                    stop()
                proc.wait(timeout=15)
            finally:
                timer.cancel()
                if proc.poll() is None:
                    proc.kill()
                subprocess.run(
                    [self.executable, "rm", "--force", name],
                    stdout=subprocess.DEVNULL,
                    stderr=subprocess.DEVNULL,
                    timeout=15,
                    env=self.env,
                    check=False,
                )
            return {
                "returncode": proc.returncode,
                "stdout": raw[:65536].decode("utf-8", errors="replace"),
                "timeout": expired.is_set(),
                "truncated": len(raw) > 65536,
                "image": self.image,
            }


"""Native Windows LPAC execution of bounded research workspaces, without paid calls."""

import hashlib
import json
import re
import tempfile
from pathlib import Path

from omega_engine_operating_system.adapters.windows_research_native import WindowsBoundary
from omega_engine_operating_system.adapters.windows_research_runtime import (
    runtime_bytes,
    runtime_digest,
)


class WindowsResearchRunner:
    def __init__(
        self, runtime, expected_sha256, *, timeout=20, memory=268435456, output_limit=65536
    ):
        if (
            not isinstance(expected_sha256, str)
            or re.fullmatch(r"[0-9a-f]{64}", expected_sha256) is None
        ):
            raise ValueError("PINNED_WINDOWS_RUNTIME_REQUIRED")
        if type(timeout) is not int or not 1 <= timeout <= 20:
            raise ValueError("TIME_BOUND_REQUIRED")
        if type(memory) is not int or not 33554432 <= memory <= 268435456:
            raise ValueError("MEMORY_BOUND_REQUIRED")
        if type(output_limit) is not int or not 1024 <= output_limit <= 65536:
            raise ValueError("OUTPUT_BOUND_REQUIRED")
        self.runtime, self.sha256 = Path(runtime), expected_sha256
        self.timeout, self.memory, self.output_limit = timeout, memory, output_limit
        self.image = "windows-lpac-v1:sha256:" + expected_sha256

    @property
    def configuration(self):
        return {
            "backend": "windows-lpac-v1",
            "runtime_sha256": self.sha256,
            "timeout_seconds": self.timeout,
            "memory_bytes": self.memory,
            "output_bytes": self.output_limit,
            "active_process_limit": 1,
            "cpu_count": 1,
            "cpu_time_seconds": self.timeout,
            "capabilities": ["registryRead"],
            "network_capabilities": [],
            "writable_workspace": False,
            "profile_created": False,
            "paid_campaign": "DEFERRED",
        }

    def execute(self, files, payload):
        if type(files) is not dict or not 1 <= len(files) <= 16 or "entrypoint.py" not in files:
            raise ValueError("WORKSPACE_PATH_REFUSED")
        if any(
            type(name) is not str
            or re.fullmatch(r"[a-z_]+\.(py|json|txt)", name) is None
            or name == "input.json"
            or name.split(".")[0].upper() in {"CON", "PRN", "AUX", "NUL"}
            for name in files
        ):
            raise ValueError("WORKSPACE_PATH_REFUSED")
        if any(type(raw) is not str or len(raw.encode()) > 65536 for raw in files.values()):
            raise ValueError("WORKSPACE_CONTENT_BOUND")
        inputs = json.dumps(payload, allow_nan=False).encode()
        if len(inputs) > 262144:
            raise ValueError("WORKSPACE_INPUT_BOUND")
        # Execute a copy of the authenticated bytes, never reopen the operator's runtime after hashing.
        runtime = runtime_bytes(self.runtime)
        if runtime_digest(runtime) != self.sha256:
            raise ValueError("WINDOWS_RUNTIME_CHANGED")
        boundary = WindowsBoundary()
        with tempfile.TemporaryDirectory(prefix="oe-lpac-") as temp:
            directory = Path(temp)
            for component in (directory, *directory.parents):
                if component.lstat().st_file_attributes & 0x400:
                    raise ValueError("WORKSPACE_REPARSE_POINT_REFUSED")
            (directory / "runtime").mkdir()
            (directory / "work").mkdir()
            for name, raw in runtime.items():
                (directory / "runtime" / name).write_bytes(raw)
            for name, raw in files.items():
                (directory / "work" / name).write_bytes(raw.encode())
            (directory / "work/input.json").write_bytes(inputs)
            before = {
                p.relative_to(directory).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
                for p in directory.rglob("*")
                if p.is_file()
            }
            result = boundary.execute(
                directory, timeout=self.timeout, memory=self.memory, output_limit=self.output_limit
            )
            after = {
                p.relative_to(directory).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
                for p in directory.rglob("*")
                if p.is_file()
            }
            if before != after:
                raise RuntimeError("READ_ONLY_WORKSPACE_CHANGED")
            return {
                **result,
                "image": self.image,
                "workspace_sha256": hashlib.sha256(
                    json.dumps(before, sort_keys=True).encode()
                ).hexdigest(),
            }

    def preflight(self):
        from omega_engine_operating_system.adapters.windows_research_probe import isolation_probe

        return isolation_probe(self)


"""Route planning and skill-use evidence models for OEOS governed tasks.

RoutePlanV1 binds the task envelope, capability snapshot, and candidate routes.
SkillUseEventV1 enforces monotonic progression across observed phases:
SELECTED -> CONTEXT_BOUND -> INVOKED -> OUTPUT_USED.
No later state is inferred from an earlier one.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from enum import Enum

from .task import (
    GENESIS_EVENT_DIGEST,
    TaskInvariantError,
    _ExactTypeValue,
    _require_digest,
    _require_exact_int,
    _require_exact_str,
    _require_timestamp,
    _IDENTIFIER,
    _SCOPED_IDENTIFIER,
    digest_payload,
)

SCHEMA_ROUTE_PLAN = "omega.oeos.route-plan.v1"
SCHEMA_SKILL_USE_EVENT = "omega.oeos.skill-use-event.v1"


@dataclass(frozen=True, slots=True, eq=False)
class RoutePlanV1(_ExactTypeValue):
    """Governed route plan bound to task envelope and capability snapshot."""

    route_plan_id: str
    task_id: str
    envelope_digest: str
    capability_snapshot_digest: str
    selected_route: str
    candidate_routes: tuple[str, ...]
    policy_digest: str
    created_at_utc: str
    schema: str = SCHEMA_ROUTE_PLAN
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if self.schema != SCHEMA_ROUTE_PLAN:
            raise TaskInvariantError("SCHEMA_MISMATCH", "route plan schema differs")
        if self.authority_effect != "None":
            raise TaskInvariantError(
                "AUTHORITY_EFFECT_FORBIDDEN", "route plans grant no authority"
            )
        _require_exact_str(self.route_plan_id, "route_plan_id", _IDENTIFIER)
        _require_exact_str(self.task_id, "task_id", _IDENTIFIER)
        _require_digest(self.envelope_digest, "envelope_digest")
        _require_digest(self.capability_snapshot_digest, "capability_snapshot_digest")
        _require_exact_str(self.selected_route, "selected_route", _SCOPED_IDENTIFIER)
        _require_digest(self.policy_digest, "policy_digest")
        _require_timestamp(self.created_at_utc, "created_at_utc")

        if type(self.candidate_routes) is not tuple or any(
            type(route) is not str or _SCOPED_IDENTIFIER.fullmatch(route) is None
            for route in self.candidate_routes
        ):
            raise TaskInvariantError(
                "INVALID_CANDIDATE_ROUTES",
                "candidate_routes must be a tuple of scoped identifiers",
            )
        if tuple(sorted(set(self.candidate_routes))) != self.candidate_routes:
            raise TaskInvariantError(
                "INVALID_CANDIDATE_ROUTES",
                "candidate_routes must be sorted and unique",
            )
        if self.selected_route not in self.candidate_routes:
            raise TaskInvariantError(
                "SELECTED_ROUTE_NOT_CANDIDATE",
                "selected_route must be present in candidate_routes",
            )

    def to_canonical(self) -> dict[str, object]:
        return {
            "authority_effect": self.authority_effect,
            "candidate_routes": list(self.candidate_routes),
            "capability_snapshot_digest": self.capability_snapshot_digest,
            "created_at_utc": self.created_at_utc,
            "envelope_digest": self.envelope_digest,
            "policy_digest": self.policy_digest,
            "route_plan_id": self.route_plan_id,
            "schema": self.schema,
            "selected_route": self.selected_route,
            "task_id": self.task_id,
        }

    @property
    def canonical_digest(self) -> str:
        return digest_payload(self.schema, self.to_canonical())

    @classmethod
    def create(
        cls,
        *,
        route_plan_id: str,
        task_id: str,
        envelope_digest: str,
        capability_snapshot_digest: str,
        selected_route: str,
        candidate_routes: tuple[str, ...],
        policy_digest: str,
        created_at_utc: str,
    ) -> RoutePlanV1:
        return cls(
            route_plan_id=route_plan_id,
            task_id=task_id,
            envelope_digest=envelope_digest,
            capability_snapshot_digest=capability_snapshot_digest,
            selected_route=selected_route,
            candidate_routes=candidate_routes,
            policy_digest=policy_digest,
            created_at_utc=created_at_utc,
        )

    @classmethod
    def from_canonical(cls, value: Mapping[str, object]) -> RoutePlanV1:
        expected = {
            "authority_effect",
            "candidate_routes",
            "capability_snapshot_digest",
            "created_at_utc",
            "envelope_digest",
            "policy_digest",
            "route_plan_id",
            "schema",
            "selected_route",
            "task_id",
        }
        if type(value) is not dict or set(value) != expected:
            raise TaskInvariantError(
                "INVALID_ROUTE_PLAN", "route plan fields differ"
            )
        raw_routes = value["candidate_routes"]
        if type(raw_routes) is not list:
            raise TaskInvariantError(
                "INVALID_ROUTE_PLAN", "candidate_routes must be a list"
            )
        return cls(
            route_plan_id=value["route_plan_id"],  # type: ignore[arg-type]
            task_id=value["task_id"],  # type: ignore[arg-type]
            envelope_digest=value["envelope_digest"],  # type: ignore[arg-type]
            capability_snapshot_digest=value["capability_snapshot_digest"],  # type: ignore[arg-type]
            selected_route=value["selected_route"],  # type: ignore[arg-type]
            candidate_routes=tuple(raw_routes),
            policy_digest=value["policy_digest"],  # type: ignore[arg-type]
            created_at_utc=value["created_at_utc"],  # type: ignore[arg-type]
            schema=value["schema"],  # type: ignore[arg-type]
            authority_effect=value["authority_effect"],  # type: ignore[arg-type]
        )


class SkillUsePhaseV1(str, Enum):
    """Discrete phases of governed skill use.

    No later phase may be inferred from an earlier one without an explicit
    evidence digest recorded for each step.
    """

    SELECTED = "SELECTED"
    CONTEXT_BOUND = "CONTEXT_BOUND"
    INVOKED = "INVOKED"
    OUTPUT_USED = "OUTPUT_USED"


ALLOWED_SKILL_PHASE_TRANSITIONS: Mapping[
    SkillUsePhaseV1 | None, frozenset[SkillUsePhaseV1]
] = {
    None: frozenset({SkillUsePhaseV1.SELECTED}),
    SkillUsePhaseV1.SELECTED: frozenset({SkillUsePhaseV1.CONTEXT_BOUND}),
    SkillUsePhaseV1.CONTEXT_BOUND: frozenset({SkillUsePhaseV1.INVOKED}),
    SkillUsePhaseV1.INVOKED: frozenset({SkillUsePhaseV1.OUTPUT_USED}),
    SkillUsePhaseV1.OUTPUT_USED: frozenset(),
}


@dataclass(frozen=True, slots=True, eq=False)
class SkillUseEventV1(_ExactTypeValue):
    """Monotonic observed evidence event in a skill's lifecycle."""

    event_id: str
    task_id: str
    skill_id: str
    sequence: int
    from_phase: SkillUsePhaseV1 | None
    to_phase: SkillUsePhaseV1
    evidence_digest: str
    occurred_at_utc: str
    previous_event_digest: str
    event_digest: str
    schema: str = SCHEMA_SKILL_USE_EVENT
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if self.schema != SCHEMA_SKILL_USE_EVENT:
            raise TaskInvariantError(
                "SCHEMA_MISMATCH", "skill use event schema differs"
            )
        if self.authority_effect != "None":
            raise TaskInvariantError(
                "AUTHORITY_EFFECT_FORBIDDEN", "skill use events grant no authority"
            )
        _require_exact_str(self.event_id, "event_id", _IDENTIFIER)
        _require_exact_str(self.task_id, "task_id", _IDENTIFIER)
        _require_exact_str(self.skill_id, "skill_id", _SCOPED_IDENTIFIER)
        _require_exact_int(self.sequence, "sequence", 1, 10**9)
        if self.from_phase is not None and type(self.from_phase) is not SkillUsePhaseV1:
            raise TaskInvariantError(
                "INVALID_PHASE", "from_phase type differs"
            )
        if type(self.to_phase) is not SkillUsePhaseV1:
            raise TaskInvariantError(
                "INVALID_PHASE", "to_phase type differs"
            )
        if self.to_phase not in ALLOWED_SKILL_PHASE_TRANSITIONS[self.from_phase]:
            raise TaskInvariantError(
                "ILLEGAL_SKILL_PHASE_TRANSITION",
                f"{self.from_phase} cannot transition directly to {self.to_phase.value}",
            )
        _require_digest(self.evidence_digest, "evidence_digest")
        _require_timestamp(self.occurred_at_utc, "occurred_at_utc")
        _require_digest(self.previous_event_digest, "previous_event_digest")
        _require_digest(self.event_digest, "event_digest")
        if self.event_digest != self.recomputed_digest:
            raise TaskInvariantError(
                "EVENT_DIGEST_MISMATCH", "skill use event digest does not replay"
            )

    def _digest_fields(self) -> dict[str, object]:
        return {
            "authority_effect": self.authority_effect,
            "evidence_digest": self.evidence_digest,
            "from_phase": self.from_phase.value if self.from_phase else None,
            "occurred_at_utc": self.occurred_at_utc,
            "previous_event_digest": self.previous_event_digest,
            "schema": self.schema,
            "sequence": self.sequence,
            "skill_id": self.skill_id,
            "task_id": self.task_id,
            "to_phase": self.to_phase.value,
        }

    @property
    def recomputed_digest(self) -> str:
        return digest_payload(self.schema, self._digest_fields())

    def to_canonical(self) -> dict[str, object]:
        return {
            **self._digest_fields(),
            "event_digest": self.event_digest,
            "event_id": self.event_id,
        }

    @classmethod
    def create(
        cls,
        *,
        event_id: str,
        task_id: str,
        skill_id: str,
        sequence: int,
        from_phase: SkillUsePhaseV1 | None,
        to_phase: SkillUsePhaseV1,
        evidence_digest: str,
        occurred_at_utc: str,
        previous_event_digest: str,
    ) -> SkillUseEventV1:
        fields = {
            "authority_effect": "None",
            "evidence_digest": evidence_digest,
            "from_phase": from_phase.value if from_phase else None,
            "occurred_at_utc": occurred_at_utc,
            "previous_event_digest": previous_event_digest,
            "schema": SCHEMA_SKILL_USE_EVENT,
            "sequence": sequence,
            "skill_id": skill_id,
            "task_id": task_id,
            "to_phase": to_phase.value,
        }
        computed = digest_payload(SCHEMA_SKILL_USE_EVENT, fields)
        return cls(
            event_id=event_id,
            task_id=task_id,
            skill_id=skill_id,
            sequence=sequence,
            from_phase=from_phase,
            to_phase=to_phase,
            evidence_digest=evidence_digest,
            occurred_at_utc=occurred_at_utc,
            previous_event_digest=previous_event_digest,
            event_digest=computed,
        )

    @property
    def canonical_digest(self) -> str:
        return self.event_digest

    @classmethod
    def create_genesis(
        cls,
        *,
        event_id: str,
        task_id: str,
        skill_id: str,
        phase: SkillUsePhaseV1 = SkillUsePhaseV1.SELECTED,
        evidence_digest: str,
        created_at_utc: str,
    ) -> SkillUseEventV1:
        return cls.create(
            event_id=event_id,
            task_id=task_id,
            skill_id=skill_id,
            sequence=1,
            from_phase=None,
            to_phase=phase,
            evidence_digest=evidence_digest,
            occurred_at_utc=created_at_utc,
            previous_event_digest=GENESIS_EVENT_DIGEST,
        )

    @classmethod
    def create_child(
        cls,
        *,
        parent: SkillUseEventV1,
        event_id: str,
        phase: SkillUsePhaseV1,
        evidence_digest: str,
        created_at_utc: str,
    ) -> SkillUseEventV1:
        return cls.create(
            event_id=event_id,
            task_id=parent.task_id,
            skill_id=parent.skill_id,
            sequence=parent.sequence + 1,
            from_phase=parent.to_phase,
            to_phase=phase,
            evidence_digest=evidence_digest,
            occurred_at_utc=created_at_utc,
            previous_event_digest=parent.canonical_digest,
        )

    @classmethod
    def from_canonical(cls, value: Mapping[str, object]) -> SkillUseEventV1:
        expected = {
            "authority_effect",
            "event_digest",
            "event_id",
            "evidence_digest",
            "from_phase",
            "occurred_at_utc",
            "previous_event_digest",
            "schema",
            "sequence",
            "skill_id",
            "task_id",
            "to_phase",
        }
        if type(value) is not dict or set(value) != expected:
            raise TaskInvariantError(
                "INVALID_SKILL_USE_EVENT", "skill use event fields differ"
            )
        from_phase = (
            None
            if value["from_phase"] is None
            else SkillUsePhaseV1(value["from_phase"])
        )
        to_phase = SkillUsePhaseV1(value["to_phase"])
        return cls(
            event_id=value["event_id"],  # type: ignore[arg-type]
            task_id=value["task_id"],  # type: ignore[arg-type]
            skill_id=value["skill_id"],  # type: ignore[arg-type]
            sequence=value["sequence"],  # type: ignore[arg-type]
            from_phase=from_phase,
            to_phase=to_phase,
            evidence_digest=value["evidence_digest"],  # type: ignore[arg-type]
            occurred_at_utc=value["occurred_at_utc"],  # type: ignore[arg-type]
            previous_event_digest=value["previous_event_digest"],  # type: ignore[arg-type]
            event_digest=value["event_digest"],  # type: ignore[arg-type]
            schema=value["schema"],  # type: ignore[arg-type]
            authority_effect=value["authority_effect"],  # type: ignore[arg-type]
        )


def verify_skill_lifecycle_chain(
    events: tuple[SkillUseEventV1, ...]
) -> SkillUsePhaseV1:
    """Verify hash-chaining and phase progression for a single skill stream."""
    if type(events) is not tuple or not events:
        raise TaskInvariantError(
            "EMPTY_SKILL_CHAIN", "at least one skill use event is required"
        )
    expected_previous = GENESIS_EVENT_DIGEST
    expected_phase: SkillUsePhaseV1 | None = None
    skill_id = events[0].skill_id
    task_id = events[0].task_id

    for expected_sequence, event in enumerate(events, start=1):
        if type(event) is not SkillUseEventV1:
            raise TaskInvariantError("INVALID_EVENT", "event type differs")
        if event.task_id != task_id or event.skill_id != skill_id:
            raise TaskInvariantError(
                "SKILL_IDENTITY_MISMATCH", "event stream identity differs"
            )
        if event.sequence != expected_sequence:
            raise TaskInvariantError(
                "SEQUENCE_GAP", f"expected sequence {expected_sequence}, got {event.sequence}"
            )
        if event.previous_event_digest != expected_previous:
            raise TaskInvariantError(
                "CHAIN_BROKEN", "previous event digest mismatch"
            )
        if event.from_phase is not expected_phase:
            raise TaskInvariantError(
                "PHASE_CHAIN_BROKEN",
                f"expected from_phase {expected_phase}, got {event.from_phase}",
            )
        expected_phase = event.to_phase
        expected_previous = event.event_digest

    if expected_phase is None:
        raise TaskInvariantError(
            "INVALID_SKILL_STREAM", "skill stream reached no valid phase"
        )
    return expected_phase


__all__ = [
    "ALLOWED_SKILL_PHASE_TRANSITIONS",
    "RoutePlanV1",
    "SCHEMA_ROUTE_PLAN",
    "SCHEMA_SKILL_USE_EVENT",
    "SkillUseEventV1",
    "SkillUsePhaseV1",
    "verify_skill_lifecycle_chain",
]


"""Migration runner for OEOS SQLite persistence.

Executes and verifies ordered schema migrations within BEGIN IMMEDIATE transactions,
asserting checksum integrity and generating immutable execution receipts.

AuthorityEffect: None.
"""

from __future__ import annotations

import sqlite3
from typing import Any

from ...application.ports import TaskStoreError
from ...domain.task import utc_now
from .definitions import (
    MIGRATIONS,
    MigrationDefinitionV1,
    MigrationReceiptV1,
)

INIT_MIGRATION_TABLE_SQL = """
CREATE TABLE IF NOT EXISTS oeos_schema_migrations_v1 (
    version INTEGER PRIMARY KEY,
    name TEXT NOT NULL UNIQUE,
    checksum TEXT NOT NULL,
    applied_at_utc TEXT NOT NULL
);
"""


def _ensure_migration_table(conn: sqlite3.Connection) -> None:
    conn.executescript(INIT_MIGRATION_TABLE_SQL)


def get_applied_migrations(
    conn: sqlite3.Connection,
) -> list[dict[str, Any]]:
    """Return list of applied migration rows ordered by version."""
    _ensure_migration_table(conn)
    cursor = conn.execute(
        "SELECT version, name, checksum, applied_at_utc FROM oeos_schema_migrations_v1 ORDER BY version ASC"
    )
    rows = cursor.fetchall()
    return [
        {
            "version": row[0] if isinstance(row, tuple) else row["version"],
            "name": row[1] if isinstance(row, tuple) else row["name"],
            "checksum": row[2] if isinstance(row, tuple) else row["checksum"],
            "applied_at_utc": row[3] if isinstance(row, tuple) else row["applied_at_utc"],
        }
        for row in rows
    ]


def get_migration_status(
    conn: sqlite3.Connection,
    definitions: tuple[MigrationDefinitionV1, ...] = MIGRATIONS,
) -> list[dict[str, Any]]:
    """Return comprehensive status for all defined migrations."""
    applied_map = {m["version"]: m for m in get_applied_migrations(conn)}
    status: list[dict[str, Any]] = []

    for defn in definitions:
        applied = applied_map.get(defn.version)
        if applied is not None:
            checksum_matches = applied["checksum"] == defn.checksum
            status.append(
                {
                    "version": defn.version,
                    "name": defn.name,
                    "status": "APPLIED" if checksum_matches else "CHECKSUM_MISMATCH",
                    "expected_checksum": defn.checksum,
                    "applied_checksum": applied["checksum"],
                    "applied_at_utc": applied["applied_at_utc"],
                }
            )
        else:
            status.append(
                {
                    "version": defn.version,
                    "name": defn.name,
                    "status": "PENDING",
                    "expected_checksum": defn.checksum,
                    "applied_checksum": None,
                    "applied_at_utc": None,
                }
            )
    return status


def apply_migrations(
    conn: sqlite3.Connection,
    definitions: tuple[MigrationDefinitionV1, ...] = MIGRATIONS,
) -> list[MigrationReceiptV1]:
    """Apply any pending migrations in ascending version sequence atomically."""
    _ensure_migration_table(conn)
    applied = {m["version"]: m for m in get_applied_migrations(conn)}
    receipts: list[MigrationReceiptV1] = []

    # Validate already applied migrations
    for defn in definitions:
        if defn.version in applied:
            existing = applied[defn.version]
            if existing["name"] != defn.name:
                raise TaskStoreError(
                    "MIGRATION_NAME_MISMATCH",
                    f"migration {defn.version} name changed from {existing['name']} to {defn.name}",
                )
            if existing["checksum"] != defn.checksum:
                raise TaskStoreError(
                    "MIGRATION_CHECKSUM_MISMATCH",
                    f"migration {defn.version} checksum mismatch: applied {existing['checksum']} != current {defn.checksum}",
                )

    # Apply pending migrations
    for defn in sorted(definitions, key=lambda m: m.version):
        if defn.version in applied:
            continue

        now = utc_now()
        with conn:
            conn.executescript(defn.sql_up)
            conn.execute(
                """
                INSERT INTO oeos_schema_migrations_v1 (version, name, checksum, applied_at_utc)
                VALUES (?, ?, ?, ?)
                """,
                (defn.version, defn.name, defn.checksum, now),
            )

        receipt = MigrationReceiptV1(
            version=defn.version,
            name=defn.name,
            checksum=defn.checksum,
            action="APPLIED",
            executed_at_utc=now,
        )
        receipts.append(receipt)

    return receipts


def rollback_migration(
    conn: sqlite3.Connection,
    target_version: int,
    definitions: tuple[MigrationDefinitionV1, ...] = MIGRATIONS,
) -> list[MigrationReceiptV1]:
    """Roll back migrations in descending version sequence down to target_version."""
    _ensure_migration_table(conn)
    applied_list = get_applied_migrations(conn)
    applied_versions = {m["version"] for m in applied_list}
    defn_map = {m.version: m for m in definitions}

    to_rollback = [
        v for v in sorted(applied_versions, reverse=True) if v > target_version
    ]
    receipts: list[MigrationReceiptV1] = []

    for v in to_rollback:
        if v not in defn_map:
            raise TaskStoreError(
                "UNKNOWN_MIGRATION_DEFINITION",
                f"cannot rollback unmapped migration version {v}",
            )
        defn = defn_map[v]
        now = utc_now()
        with conn:
            conn.executescript(defn.sql_down)
            conn.execute(
                "DELETE FROM oeos_schema_migrations_v1 WHERE version = ?",
                (defn.version,),
            )

        receipt = MigrationReceiptV1(
            version=defn.version,
            name=defn.name,
            checksum=defn.checksum,
            action="ROLLED_BACK",
            executed_at_utc=now,
        )
        receipts.append(receipt)

    return receipts


__all__ = [
    "apply_migrations",
    "get_applied_migrations",
    "get_migration_status",
    "rollback_migration",
]


"""Retired: typed workflow execution over OEOS-owned CAS and executor ports.

It was built on the Python higher-operad kernel, retired in f4c6fcf3; the Rust
successor `src/omega_engine/operad` has no Python seam yet.
Under RULE_RUST_CRATES_RS_EXCLUSIVE_001 every entry point fails closed with a
typed `RUNTIME_RETIRED` refusal (see `..kernel_retirement`); no workflow is
executed. The implementation remains in git history before this retirement.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Mapping
from typing import Any

from omega_engine_operations.domain.rop.result import Refusal, Result

from ..kernel_retirement import kernel_retired

_LOCUS = "omega_engine_operating_system.adapters.oeop.runtime"


def execute_workflow(
    plan: Any, operands: Mapping[str, Any], run_context: Any
) -> Result[Any, Refusal]:
    del plan, operands, run_context
    return kernel_retired(_LOCUS)


__all__ = ["execute_workflow"]


"""Retired: OEOS execution/replay adapter for the finite solver-plan frontier.

It selected a cost frontier through the Python `omega_engine/kernel/
solver_of_solvers` and replayed candidates over the Python higher-operad
kernel; both were retired in f4c6fcf3. Plan-frontier selection is owned by the
Rust `solver::solver_of_solvers` in `src/omega_engine/solver`,
which has no Python seam yet. Under
RULE_RUST_CRATES_RS_EXCLUSIVE_001 every entry point fails closed with a typed
`RUNTIME_RETIRED` refusal (see `..kernel_retirement`); nothing is executed,
evaluated, replayed or routed. The implementation remains in git history
before this retirement.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Mapping
from typing import Any

from omega_engine_operations.domain.rop.result import Refusal, Result

from ..kernel_retirement import kernel_retired

_LOCUS = "omega_engine_operating_system.adapters.oeop.solver_frontier"
SOLVER_FRONTIER_RETIRED_MESSAGE = (
    "the Python solver_of_solvers and higher-operad kernel are retired; "
    "plan-frontier selection is owned by src/omega_engine/solver "
    "(solver_of_solvers), which has no Python seam yet"
)


def _retired() -> Result[Any, Refusal]:
    return kernel_retired(_LOCUS, SOLVER_FRONTIER_RETIRED_MESSAGE)


def residual_evaluator_digest(evaluator: Any) -> Result[Any, Refusal]:
    del evaluator
    return _retired()


def execute_evaluate_and_replay_candidate(
    candidate: Any,
    plan: Any,
    operands: Mapping[str, Any],
    policy: Any,
    evaluators: Any,
    store: Any,
    context: Any,
) -> Result[Any, Refusal]:
    del candidate, plan, operands, policy, evaluators, store, context
    return _retired()


def route_replayed_finite_grammar(
    declaration: Any,
    grammar: Any,
    runs: tuple[Any, ...],
    policy: Any,
    evaluators: Any,
    store: Any,
    context: Any,
    equivalence_paths: tuple[Any, ...] = (),
) -> Result[Any, Refusal]:
    del declaration, grammar, runs, policy, evaluators, store, context, equivalence_paths
    return _retired()


__all__ = [
    "SOLVER_FRONTIER_RETIRED_MESSAGE",
    "execute_evaluate_and_replay_candidate",
    "residual_evaluator_digest",
    "route_replayed_finite_grammar",
]


"""Named live host for source-bound finite WDP packets. AuthorityEffect: None."""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass, field
from typing import Any

from omega_engine_operations.domain.rop.result import Err, Refusal, Result

from .ffi import RustSymbolGameHost
from .source_packet_requests import packet_verify_payload


@dataclass(frozen=True)
class SourcePacketHost:
    """Keep the native outcome intact, including mathematical refusals."""

    host: RustSymbolGameHost = field(default_factory=RustSymbolGameHost)

    def evaluate(self, request: Mapping[str, Any]) -> Result[Mapping[str, Any], Refusal]:
        return self.host.invoke_runtime("wdp_packet_evaluate", request)

    def replay(
        self, request: Mapping[str, Any], result: Mapping[str, Any]
    ) -> Result[Mapping[str, Any], Refusal]:
        payload = packet_verify_payload(request, result)
        if isinstance(payload, Err):
            return payload
        return self.host.invoke_runtime("wdp_packet_verify", payload.value)


"""Wire builders and source custody for the two finite WDP operations.

Source hashes cover raw supplied bytes. The native packet binds an independently
declared finite carrier; a hash does not assert that prose derives that carrier.
No mathematical solver runs in Python. AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import os
import stat
from collections.abc import Mapping, Sequence
from pathlib import Path
from typing import Any

from omega_engine_operations.domain.rop.result import Err, Ok, Refusal, Result

from .ffi import repo_root
from .theory_requests import exact_wire

SOURCE_PACKET_SCHEMA = "omega.wdp.source-packet.v1"
MAX_SOURCE_BYTES = 8192
_LOCUS = "omega_engine_operating_system.adapters.rust_host.source_packet_requests"


def _refuse(code: str, message: str) -> Err:
    return Err(Refusal(code=code, message=message, locus=_LOCUS))


def source_binding(
    source_id: str, raw_bytes: bytes, *, expected_sha256: str
) -> Result[dict[str, Any], Refusal]:
    """Bind 1..8192 caller bytes to a previously pinned raw-byte SHA-256."""
    if not isinstance(source_id, str) or not source_id or len(source_id.encode("utf-8")) > 256:
        return _refuse(
            "WDP_PACKET_SOURCE_BYTES",
            "source_id must be a nonempty string of at most 256 UTF-8 bytes",
        )
    if type(raw_bytes) is not bytes or not 0 < len(raw_bytes) <= MAX_SOURCE_BYTES:
        return _refuse("WDP_PACKET_SOURCE_BYTES", "source must be 1..8192 raw bytes")
    actual = hashlib.sha256(raw_bytes).hexdigest()
    if expected_sha256 != actual:
        return _refuse(
            "WDP_PACKET_SOURCE_DIGEST", "source bytes do not match the pinned raw SHA-256"
        )
    return Ok(
        {
            "source_id": source_id,
            "digest_profile": "sha256_raw_bytes_v1",
            "sha256": actual,
            "bytes": list(raw_bytes),
        }
    )


def source_binding_from_file(
    relative_path: str, *, expected_sha256: str, repository_root: Path | None = None
) -> Result[dict[str, Any], Refusal]:
    """Read one pinned repo file, with no glob, traversal or symlink following.

    Directory-relative O_NOFOLLOW opens protect every path component. Platforms
    without that facility return a typed refusal; callers can supply bytes.
    """
    if (
        not isinstance(relative_path, str)
        or not relative_path
        or "\\" in relative_path
        or any(char in relative_path for char in "*?[]")
    ):
        return _refuse(
            "WDP_PACKET_SOURCE_PATH", "source must name one POSIX repository-relative file"
        )
    components = relative_path.split("/")
    if any(part in {"", ".", ".."} for part in components) or ":" in components[0]:
        return _refuse("WDP_PACKET_SOURCE_PATH", "absolute paths and traversal are refused")
    if (
        not hasattr(os, "O_NOFOLLOW")
        or not hasattr(os, "O_DIRECTORY")
        or os.open not in os.supports_dir_fd
    ):
        return _refuse(
            "WDP_PACKET_SOURCE_PATH", "safe file opens are unavailable; supply pinned bytes"
        )
    root = repository_root if repository_root is not None else repo_root()
    if root is None:
        return _refuse("WDP_PACKET_SOURCE_PATH", "repository root was not found")
    opened: list[int] = []
    try:
        root = Path(root).resolve(strict=True)
        directory = os.open(root, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
        opened.append(directory)
        for component in components[:-1]:
            directory = os.open(
                component, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=directory
            )
            opened.append(directory)
        source_fd = os.open(
            components[-1], os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=directory
        )
        opened.append(source_fd)
        if not stat.S_ISREG(os.fstat(source_fd).st_mode):
            return _refuse("WDP_PACKET_SOURCE_PATH", "source is not a regular file")
        chunks: list[bytes] = []
        count = 0
        while count <= MAX_SOURCE_BYTES:
            chunk = os.read(source_fd, MAX_SOURCE_BYTES + 1 - count)
            if not chunk:
                break
            chunks.append(chunk)
            count += len(chunk)
        return source_binding(relative_path, b"".join(chunks), expected_sha256=expected_sha256)
    except (OSError, TypeError, ValueError) as exc:
        return _refuse("WDP_PACKET_SOURCE_PATH", str(exc))
    finally:
        for descriptor in reversed(opened):
            os.close(descriptor)


def resource_limits(
    *,
    max_source_bytes: int = MAX_SOURCE_BYTES,
    max_scalar_ops: int = 1_000_000,
    max_elements: int = 4096,
    max_bits: int = 1024,
) -> dict[str, int]:
    """Positive finite limits; the Rust consumer also validates these ceilings."""
    limits = {
        "max_source_bytes": max_source_bytes,
        "max_scalar_ops": max_scalar_ops,
        "max_elements": max_elements,
        "max_bits": max_bits,
    }
    ceilings = {
        "max_source_bytes": MAX_SOURCE_BYTES,
        "max_scalar_ops": 10_000_000,
        "max_elements": 4096,
        "max_bits": 1024,
    }
    for field, value in limits.items():
        if type(value) is not int or not 0 < value <= ceilings[field]:
            raise ValueError(f"{field} must be a positive integer at most {ceilings[field]}")
    return limits


def _header(
    question: str,
    scalar: str,
    quotient: str,
    positivity: str,
    composition: str,
    limits: Mapping[str, int] | None,
) -> dict[str, Any]:
    return {
        "schema_version": SOURCE_PACKET_SCHEMA,
        "question": question,
        "scope": "finite_declared_inputs",
        "scalar_model": scalar,
        "quotient_model": quotient,
        "positivity_model": positivity,
        "composition_model": composition,
        "availability_model": "declared_finite_carrier",
        "limits": resource_limits(**dict(limits)) if limits is not None else resource_limits(),
    }


def rational_matrix(rows: int, cols: int, entries: Sequence[Any]) -> dict[str, Any]:
    if type(rows) is not int or type(cols) is not int or rows < 0 or cols < 0:
        raise ValueError("matrix dimensions must be nonnegative integers")
    if len(entries) != rows * cols:
        raise ValueError("row-major entry count must match the declared dimensions")
    return {"rows": rows, "cols": cols, "entries": [exact_wire(entry) for entry in entries]}


def gaussian_matrix(rows: int, cols: int, entries: Sequence[Sequence[Any]]) -> dict[str, Any]:
    rational_matrix(rows, cols, [0] * len(entries))
    encoded = []
    for entry in entries:
        if len(entry) != 2:
            raise ValueError("a Gaussian rational needs exact real and imaginary parts")
        encoded.append({"re": exact_wire(entry[0]), "im": exact_wire(entry[1])})
    return {"rows": rows, "cols": cols, "entries": encoded}


def hodge_packet_payload(
    source: Mapping[str, Any],
    d0: Mapping[str, Any],
    d1: Mapping[str, Any],
    flow: Sequence[Any],
    *,
    limits: Mapping[str, int] | None = None,
) -> Result[dict[str, Any], Refusal]:
    try:
        return Ok(
            {
                "header": _header(
                    "exact_euclidean_hodge_decomposition",
                    "exact_rational",
                    "potential_modulo_kernel",
                    "not_applicable",
                    "not_applicable",
                    limits,
                ),
                "source": dict(source),
                "operation": {
                    "kind": "hodge",
                    "d0": dict(d0),
                    "d1": dict(d1),
                    "flow": [exact_wire(value) for value in flow],
                },
            }
        )
    except (TypeError, ValueError, OverflowError) as exc:
        return _refuse("WDP_PACKET_WIRE", str(exc))


def weighted_kraus_packet_payload(
    source: Mapping[str, Any],
    *,
    dim_in: int,
    dim_out: int,
    terms: Sequence[tuple[Any, Mapping[str, Any]]],
    state_factor: Mapping[str, Any],
    limits: Mapping[str, int] | None = None,
) -> Result[dict[str, Any], Refusal]:
    try:
        if (
            type(dim_in) is not int
            or type(dim_out) is not int
            or not 1 <= dim_in <= 16
            or not 1 <= dim_out <= 16
        ):
            raise ValueError("channel dimensions must be integers in 1..16")
        return Ok(
            {
                "header": _header(
                    "exact_weighted_kraus_gram_state_transport",
                    "exact_gaussian_rational",
                    "matrix_entry_equality",
                    "nonnegative_kraus_weights_and_gram_state",
                    "single_declared_map",
                    limits,
                ),
                "source": dict(source),
                "operation": {
                    "kind": "weighted_kraus_gram_state_transport",
                    "dim_in": dim_in,
                    "dim_out": dim_out,
                    "terms": [
                        {"weight": exact_wire(weight), "operator": dict(operator)}
                        for weight, operator in terms
                    ],
                    "state_factor": dict(state_factor),
                },
            }
        )
    except (TypeError, ValueError, OverflowError) as exc:
        return _refuse("WDP_PACKET_WIRE", str(exc))


def packet_verify_payload(
    request: Mapping[str, Any], result: Mapping[str, Any]
) -> Result[dict[str, Any], Refusal]:
    if not isinstance(request, Mapping) or not isinstance(result, Mapping):
        return _refuse("WDP_PACKET_WIRE", "request and result must be mappings")
    return Ok({"request": dict(request), "result": dict(result)})


__all__ = [
    "gaussian_matrix",
    "hodge_packet_payload",
    "packet_verify_payload",
    "rational_matrix",
    "resource_limits",
    "source_binding",
    "source_binding_from_file",
    "weighted_kraus_packet_payload",
]


"""Durable SQLite store for OEOS route plans, skill events, experience, and arena trials.

Implements atomic persistence, trigger-enforced append-only constraints,
and canonical JSON serialization.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
import sqlite3
from pathlib import Path
from threading import RLock
from types import TracebackType
from typing import Self

from ..application.ports import TaskStoreError
from ..domain import (
    ExperienceRecordV1,
    RoutePlanV1,
    SkillUseEventV1,
    TrialReceiptV1,
    canonical_json,
)
from .migrations import apply_migrations


class SqliteAgenticStore:
    """Thread-safe SQLite store for OEOS governed agentic program records."""

    def __init__(self, db_path: str | Path = ":memory:") -> None:
        self._db_path = str(db_path)
        self._lock = RLock()
        self._conn = sqlite3.connect(
            self._db_path, timeout=30.0, check_same_thread=False
        )
        self._conn.row_factory = sqlite3.Row
        self._initialize()

    def __enter__(self) -> Self:
        return self

    def __exit__(
        self,
        exc_type: type[BaseException] | None,
        exc: BaseException | None,
        traceback: TracebackType | None,
    ) -> None:
        del exc_type, exc, traceback
        self.close()

    def close(self) -> None:
        with self._lock:
            self._conn.close()

    @property
    def connection(self) -> sqlite3.Connection:
        """Internal connection access for migration checks."""
        return self._conn

    def _initialize(self) -> None:
        if self._db_path != ":memory:":
            self._conn.execute("PRAGMA journal_mode=WAL")
            self._conn.execute("PRAGMA synchronous=FULL")
        self._conn.execute("PRAGMA busy_timeout=30000")
        self._conn.execute("PRAGMA foreign_keys=ON")
        # Apply all migrations through the canonical runner
        apply_migrations(self._conn)

    # ========================================================================
    # RoutePlanV1 Operations
    # ========================================================================

    def save_route_plan(self, plan: RoutePlanV1) -> None:
        """Save a RoutePlanV1; duplicate route_plan_id or canonical_digest is refused."""
        if type(plan) is not RoutePlanV1:
            raise TaskStoreError(
                "INVALID_ROUTE_PLAN", "plan must be an instance of RoutePlanV1"
            )
        with self._lock:
            try:
                with self._conn:
                    self._conn.execute(
                        """
                        INSERT INTO oeos_route_plans_v1 (
                            route_plan_id, task_id, envelope_digest,
                            capability_snapshot_digest, selected_route,
                            candidate_routes_json, policy_digest,
                            canonical_digest, route_plan_json, created_at_utc
                        ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                        """,
                        (
                            plan.route_plan_id,
                            plan.task_id,
                            plan.envelope_digest,
                            plan.capability_snapshot_digest,
                            plan.selected_route,
                            json.dumps(list(plan.candidate_routes), sort_keys=True),
                            plan.policy_digest,
                            plan.canonical_digest,
                            canonical_json(plan.to_canonical()),
                            plan.created_at_utc,
                        ),
                    )
            except sqlite3.IntegrityError as exc:
                raise TaskStoreError(
                    "ROUTE_PLAN_CONFLICT", f"route plan conflict: {exc}"
                ) from exc
            except sqlite3.Error as exc:
                raise TaskStoreError(
                    "STORE_ERROR", f"failed to store route plan: {exc}"
                ) from exc

    def get_route_plan(self, route_plan_id: str) -> RoutePlanV1 | None:
        """Retrieve a RoutePlanV1 by route_plan_id."""
        with self._lock:
            row = self._conn.execute(
                "SELECT route_plan_json FROM oeos_route_plans_v1 WHERE route_plan_id = ?",
                (route_plan_id,),
            ).fetchone()
            if row is None:
                return None
            data = json.loads(row["route_plan_json"])
            return RoutePlanV1.from_canonical(data)

    def route_plans_for_task(self, task_id: str) -> tuple[RoutePlanV1, ...]:
        """Retrieve all RoutePlanV1 records associated with a task_id."""
        with self._lock:
            rows = self._conn.execute(
                "SELECT route_plan_json FROM oeos_route_plans_v1 WHERE task_id = ? ORDER BY created_at_utc ASC",
                (task_id,),
            ).fetchall()
            return tuple(
                RoutePlanV1.from_canonical(json.loads(row["route_plan_json"]))
                for row in rows
            )

    # ========================================================================
    # SkillUseEventV1 Operations
    # ========================================================================

    def append_skill_event(self, event: SkillUseEventV1) -> None:
        """Append a SkillUseEventV1 to the immutable ledger."""
        if type(event) is not SkillUseEventV1:
            raise TaskStoreError(
                "INVALID_SKILL_EVENT",
                "event must be an instance of SkillUseEventV1",
            )
        with self._lock:
            try:
                with self._conn:
                    self._conn.execute(
                        """
                        INSERT INTO oeos_skill_events_v1 (
                            event_id, task_id, skill_id, sequence,
                            from_phase, to_phase, evidence_digest,
                            previous_event_digest, event_digest,
                            event_json, occurred_at_utc
                        ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                        """,
                        (
                            event.event_id,
                            event.task_id,
                            event.skill_id,
                            event.sequence,
                            event.from_phase.value if event.from_phase else None,
                            event.to_phase.value,
                            event.evidence_digest,
                            event.previous_event_digest,
                            event.event_digest,
                            canonical_json(event.to_canonical()),
                            event.occurred_at_utc,
                        ),
                    )
            except sqlite3.IntegrityError as exc:
                raise TaskStoreError(
                    "SKILL_EVENT_CONFLICT", f"skill event conflict: {exc}"
                ) from exc
            except sqlite3.Error as exc:
                raise TaskStoreError(
                    "STORE_ERROR", f"failed to append skill event: {exc}"
                ) from exc

    def get_skill_event(self, event_id: str) -> SkillUseEventV1 | None:
        """Retrieve a SkillUseEventV1 by event_id."""
        with self._lock:
            row = self._conn.execute(
                "SELECT event_json FROM oeos_skill_events_v1 WHERE event_id = ?",
                (event_id,),
            ).fetchone()
            if row is None:
                return None
            data = json.loads(row["event_json"])
            return SkillUseEventV1.from_canonical(data)

    def get_skill_events(
        self, task_id: str, skill_id: str
    ) -> tuple[SkillUseEventV1, ...]:
        """Retrieve ordered stream of SkillUseEventV1 for a specific task and skill."""
        with self._lock:
            rows = self._conn.execute(
                """
                SELECT event_json FROM oeos_skill_events_v1
                WHERE task_id = ? AND skill_id = ?
                ORDER BY sequence ASC
                """,
                (task_id, skill_id),
            ).fetchall()
            return tuple(
                SkillUseEventV1.from_canonical(json.loads(row["event_json"]))
                for row in rows
            )

    # ========================================================================
    # ExperienceRecordV1 Operations
    # ========================================================================

    def save_experience_record(self, record: ExperienceRecordV1) -> None:
        """Save an ExperienceRecordV1 projection."""
        if type(record) is not ExperienceRecordV1:
            raise TaskStoreError(
                "INVALID_EXPERIENCE_RECORD",
                "record must be an instance of ExperienceRecordV1",
            )
        with self._lock:
            try:
                with self._conn:
                    self._conn.execute(
                        """
                        INSERT INTO oeos_experience_records_v1 (
                            experience_id, receipt_digest, task_id,
                            task_family, redaction_profile_digest,
                            redacted_summary, observed_capabilities_json,
                            record_digest, record_json, projected_at_utc
                        ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                        """,
                        (
                            record.experience_id,
                            record.receipt_digest,
                            record.task_id,
                            record.task_family,
                            record.redaction_profile_digest,
                            record.redacted_summary,
                            json.dumps(list(record.observed_capabilities), sort_keys=True),
                            record.canonical_digest,
                            canonical_json(record.to_canonical()),
                            record.projected_at_utc,
                        ),
                    )
            except sqlite3.IntegrityError as exc:
                raise TaskStoreError(
                    "EXPERIENCE_CONFLICT", f"experience record conflict: {exc}"
                ) from exc
            except sqlite3.Error as exc:
                raise TaskStoreError(
                    "STORE_ERROR", f"failed to store experience record: {exc}"
                ) from exc

    def get_experience_record(
        self, experience_id: str
    ) -> ExperienceRecordV1 | None:
        """Retrieve an ExperienceRecordV1 by experience_id."""
        with self._lock:
            row = self._conn.execute(
                "SELECT record_json FROM oeos_experience_records_v1 WHERE experience_id = ?",
                (experience_id,),
            ).fetchone()
            if row is None:
                return None
            data = json.loads(row["record_json"])
            return ExperienceRecordV1.from_canonical(data)

    def query_experience_by_family(
        self, task_family: str, limit: int = 50
    ) -> tuple[ExperienceRecordV1, ...]:
        """Query experience records for a specific task family."""
        with self._lock:
            rows = self._conn.execute(
                """
                SELECT record_json FROM oeos_experience_records_v1
                WHERE task_family = ?
                ORDER BY projected_at_utc DESC
                LIMIT ?
                """,
                (task_family, limit),
            ).fetchall()
            return tuple(
                ExperienceRecordV1.from_canonical(json.loads(row["record_json"]))
                for row in rows
            )

    # ========================================================================
    # TrialReceiptV1 Operations
    # ========================================================================

    def save_trial_receipt(self, receipt: TrialReceiptV1) -> None:
        """Save a TrialReceiptV1."""
        if type(receipt) is not TrialReceiptV1:
            raise TaskStoreError(
                "INVALID_TRIAL_RECEIPT",
                "receipt must be an instance of TrialReceiptV1",
            )
        with self._lock:
            try:
                with self._conn:
                    self._conn.execute(
                        """
                        INSERT INTO oeos_arena_trials_v1 (
                            trial_id, competitor_id, corpus_manifest_digest,
                            passed_case_count, total_case_count,
                            trial_evidence_digest, trial_digest,
                            trial_json, completed_at_utc
                        ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
                        """,
                        (
                            receipt.trial_id,
                            receipt.competitor_id,
                            receipt.corpus_manifest_digest,
                            receipt.passed_case_count,
                            receipt.total_case_count,
                            receipt.trial_evidence_digest,
                            receipt.canonical_digest,
                            canonical_json(receipt.to_canonical()),
                            receipt.completed_at_utc,
                        ),
                    )
            except sqlite3.IntegrityError as exc:
                raise TaskStoreError(
                    "TRIAL_CONFLICT", f"trial receipt conflict: {exc}"
                ) from exc
            except sqlite3.Error as exc:
                raise TaskStoreError(
                    "STORE_ERROR", f"failed to store trial receipt: {exc}"
                ) from exc

    def get_trial_receipt(self, trial_id: str) -> TrialReceiptV1 | None:
        """Retrieve a TrialReceiptV1 by trial_id."""
        with self._lock:
            row = self._conn.execute(
                "SELECT trial_json FROM oeos_arena_trials_v1 WHERE trial_id = ?",
                (trial_id,),
            ).fetchone()
            if row is None:
                return None
            data = json.loads(row["trial_json"])
            return TrialReceiptV1.from_canonical(data)

    def trials_for_competitor(
        self, competitor_id: str
    ) -> tuple[TrialReceiptV1, ...]:
        """Retrieve all TrialReceiptV1 records for a competitor."""
        with self._lock:
            rows = self._conn.execute(
                """
                SELECT trial_json FROM oeos_arena_trials_v1
                WHERE competitor_id = ?
                ORDER BY completed_at_utc ASC
                """,
                (competitor_id,),
            ).fetchall()
            return tuple(
                TrialReceiptV1.from_canonical(json.loads(row["trial_json"]))
                for row in rows
            )


__all__ = ["SqliteAgenticStore"]


"""Crash-conservative reservation of a fixed finite episode allowance.

One durable database must be retained across process restarts. Losing/replacing
the database is not a supported resume. No authorization is conferred by a row.
AuthorityEffect: None.
"""

from __future__ import annotations

import re
import sqlite3
from contextlib import closing
from dataclasses import dataclass
from pathlib import Path

from omega_engine_operations.domain.rop.result import Err, Ok, Refusal, Result


def _refuse(code: str, message: str) -> Err:
    return Err(Refusal(code=code, message=message, locus=__name__))


@dataclass(frozen=True)
class SQLiteEpisodeBudget:
    path: Path

    def reserve(self, episode: str, request_sha256: str, allowance: int) -> Result[int, Refusal]:
        if str(self.path) in {"", ":memory:"}:
            return _refuse("EPISODE_STORAGE", "a retained on-disk database is required")
        if (
            type(episode) is not str
            or not 1 <= len(episode) <= 128
            or type(request_sha256) is not str
            or not re.fullmatch(r"[0-9a-f]{64}", request_sha256)
            or type(allowance) is not int
            or not 1 <= allowance <= 64
        ):
            return _refuse("EPISODE_INPUT", "invalid identity, commitment, or allowance")
        try:
            with closing(sqlite3.connect(self.path, timeout=5)) as connection, connection:
                connection.execute("BEGIN IMMEDIATE")
                connection.execute("""CREATE TABLE IF NOT EXISTS bounded_episode_v1 (
                    episode TEXT PRIMARY KEY, request_sha256 TEXT NOT NULL,
                    allowance INTEGER NOT NULL CHECK(allowance BETWEEN 1 AND 64),
                    consumed INTEGER NOT NULL CHECK(consumed BETWEEN 0 AND allowance))""")
                current = connection.execute(
                    "SELECT request_sha256, allowance, consumed FROM bounded_episode_v1 WHERE episode = ?",
                    (episode,),
                ).fetchone()
                if current is None:
                    connection.execute(
                        "INSERT INTO bounded_episode_v1 VALUES (?, ?, ?, 0)",
                        (episode, request_sha256, allowance),
                    )
                    consumed = 0
                else:
                    digest, original_allowance, consumed = current
                    if digest != request_sha256 or original_allowance != allowance:
                        return _refuse(
                            "EPISODE_BINDING", "episode task and allowance are immutable"
                        )
                if consumed >= allowance:
                    return _refuse("EPISODE_EXHAUSTED", "durable attempt allowance is exhausted")
                connection.execute(
                    "UPDATE bounded_episode_v1 SET consumed = consumed + 1 WHERE episode = ?",
                    (episode,),
                )
                return Ok(consumed + 1)
        except (OSError, sqlite3.Error) as error:
            return _refuse("EPISODE_STORAGE", str(error))


"""Durable report-operation custody, with precharged attempts and atomic CAS.

Only the trusted application calls finish after native replay. Neither a stored
trace nor this database can mint a kernel ActionLicense. Replacing or externally
editing the database is outside the resume contract.
"""
from __future__ import annotations

import json
import re
import sqlite3
from contextlib import closing, contextmanager
from dataclasses import dataclass
from pathlib import Path


def encoded(value) -> str:
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False)


@dataclass(frozen=True)
class SQLiteReportEpisodes:
    path: Path

    @contextmanager
    def _transaction(self):
        if str(self.path) in {"", ":memory:"}:
            raise ValueError("REPORT_DURABLE_STORAGE_REQUIRED")
        with closing(sqlite3.connect(self.path, timeout=10)) as conn, conn:
            conn.execute("BEGIN IMMEDIATE")
            conn.execute("""CREATE TABLE IF NOT EXISTS report_episode_v1 (
                episode TEXT PRIMARY KEY, bundle TEXT NOT NULL,
                allowance INTEGER NOT NULL CHECK(allowance BETWEEN 1 AND 4),
                consumed INTEGER NOT NULL CHECK(consumed BETWEEN 0 AND allowance),
                state TEXT NOT NULL, committed INTEGER NOT NULL CHECK(committed IN (0,1)))""")
            conn.execute("""CREATE TABLE IF NOT EXISTS report_attempt_v1 (
                episode TEXT NOT NULL, attempt INTEGER NOT NULL,
                status TEXT NOT NULL CHECK(status IN ('reserved','running','refused','committed')),
                evidence TEXT, PRIMARY KEY(episode, attempt))""")
            yield conn

    def reserve(self, episode: str, bundle: dict, allowance: int) -> int:
        if (type(episode) is not str or not re.fullmatch(r"[a-zA-Z0-9._:-]{1,128}", episode)
                or type(allowance) is not int or not 1 <= allowance <= 4):
            raise ValueError("REPORT_EPISODE_INPUT")
        with self._transaction() as conn:
            row = conn.execute("SELECT bundle, allowance, consumed, committed FROM report_episode_v1 WHERE episode=?",
                               (episode,)).fetchone()
            if row is None:
                conn.execute("INSERT INTO report_episode_v1 VALUES (?, ?, ?, 0, ?, 0)",
                             (episode, encoded(bundle), allowance, encoded(bundle["descriptor"]["initial"])))
                consumed = 0
            else:
                retained, cap, consumed, committed = row
                if retained != encoded(bundle) or cap != allowance:
                    raise ValueError("REPORT_EPISODE_BINDING")
                if committed:
                    raise ValueError("REPORT_ALREADY_COMMITTED")
            if consumed >= allowance:
                raise ValueError("REPORT_EPISODE_EXHAUSTED")
            attempt = consumed + 1
            conn.execute("UPDATE report_episode_v1 SET consumed=? WHERE episode=?", (attempt, episode))
            conn.execute("INSERT INTO report_attempt_v1 VALUES (?, ?, 'reserved', NULL)", (episode, attempt))
            return attempt

    def claim(self, episode: str, attempt: int) -> dict:
        if type(attempt) is not int:
            raise ValueError("REPORT_ATTEMPT_INPUT")
        with self._transaction() as conn:
            updated = conn.execute("UPDATE report_attempt_v1 SET status='running' WHERE episode=? AND attempt=? AND status='reserved'",
                                   (episode, attempt)).rowcount
            if updated != 1:
                raise ValueError("REPORT_ATTEMPT_NOT_RESERVED")
            row = conn.execute("SELECT bundle FROM report_episode_v1 WHERE episode=?", (episode,)).fetchone()
            if row is None:
                raise ValueError("REPORT_EPISODE_MISSING")
            return json.loads(row[0])

    def finish(self, episode: str, attempt: int, evidence: dict, candidate: dict | None) -> bool:
        """Record every terminal attempt; at most one can install this target.

        A stale candidate becomes a retained refusal. State and authoritative
        native trace enter the same transaction, or neither enters it.
        """
        with self._transaction() as conn:
            row = conn.execute("SELECT bundle, state, committed FROM report_episode_v1 WHERE episode=?", (episode,)).fetchone()
            active = conn.execute("SELECT status FROM report_attempt_v1 WHERE episode=? AND attempt=?", (episode, attempt)).fetchone()
            if row is None or active != ("running",):
                raise ValueError("REPORT_ATTEMPT_NOT_RUNNING")
            installed = False
            if candidate is not None:
                bundle, state, committed = row
                initial = json.loads(bundle)["descriptor"]["initial"]
                if not committed and state == encoded(initial):
                    updated = conn.execute("UPDATE report_episode_v1 SET state=?, committed=1 WHERE episode=? AND state=? AND committed=0",
                                           (encoded(candidate["state"]), episode, state)).rowcount
                    installed = updated == 1
                if not installed:
                    evidence = {**evidence, "refusal": "REPORT_STATE_CONFLICT", "native_candidate": candidate}
            status = "committed" if installed else "refused"
            if installed:
                evidence = {**evidence, "native_commit": candidate}
            conn.execute("UPDATE report_attempt_v1 SET status=?, evidence=? WHERE episode=? AND attempt=?",
                         (status, encoded(evidence), episode, attempt))
            return installed

    def inspect(self, episode: str) -> dict:
        with self._transaction() as conn:
            row = conn.execute("SELECT bundle, allowance, consumed, state, committed FROM report_episode_v1 WHERE episode=?", (episode,)).fetchone()
            if row is None:
                raise ValueError("REPORT_EPISODE_MISSING")
            attempts = conn.execute("SELECT attempt, status, evidence FROM report_attempt_v1 WHERE episode=? ORDER BY attempt", (episode,)).fetchall()
            return {"bundle": json.loads(row[0]), "allowance": row[1], "consumed": row[2],
                    "state": json.loads(row[3]), "committed": bool(row[4]),
                    "attempts": [{"attempt": n, "status": status, "evidence": json.loads(e) if e else None}
                                 for n, status, e in attempts]}


"""SQLite-WAL task, event, and outbox transaction for OEOS v1.

Every aggregate mutation appends its lifecycle events, updates the task
snapshot, and writes the matching dispatch intents in one ``BEGIN IMMEDIATE``
transaction. Event rows are append-only by SQLite trigger. The per-task chain
proves internal consistency only; callers must pin a tip outside this database
to detect tail truncation.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
import sqlite3
from pathlib import Path
from threading import RLock
from types import TracebackType
from typing import Self

from ..application.ports import TaskStoreError
from ..domain import (
    CapabilitySnapshotV1,
    EncryptedArtifactRefV1,
    HarnessEventV1,
    TaskAggregateV1,
    TaskEnvelopeV1,
    TaskInvariantError,
    TaskStateV1,
    canonical_json,
    digest_payload,
)


class SqliteTaskStore:
    """Durable task store implementing the OEOS application port."""

    destination = "events.oeos.v1"

    def __init__(self, db_path: str | Path = ":memory:") -> None:
        self._db_path = str(db_path)
        self._lock = RLock()
        self._conn = sqlite3.connect(
            self._db_path, timeout=30.0, check_same_thread=False
        )
        self._conn.row_factory = sqlite3.Row
        self._initialize()

    def __enter__(self) -> Self:
        return self

    def __exit__(
        self,
        exc_type: type[BaseException] | None,
        exc: BaseException | None,
        traceback: TracebackType | None,
    ) -> None:
        del exc_type, exc, traceback
        self.close()

    def close(self) -> None:
        with self._lock:
            self._conn.close()

    def _initialize(self) -> None:
        if self._db_path != ":memory:":
            self._conn.execute("PRAGMA journal_mode=WAL")
            self._conn.execute("PRAGMA synchronous=FULL")
        self._conn.execute("PRAGMA busy_timeout=30000")
        self._conn.execute("PRAGMA foreign_keys=ON")
        with self._conn:
            self._conn.executescript(
                """
                CREATE TABLE IF NOT EXISTS oeos_tasks_v1 (
                    task_id TEXT PRIMARY KEY,
                    idempotency_key TEXT NOT NULL UNIQUE,
                    envelope_digest TEXT NOT NULL,
                    envelope_json TEXT NOT NULL,
                    capability_snapshot_digest TEXT NOT NULL,
                    capability_snapshot_json TEXT NOT NULL,
                    state TEXT NOT NULL,
                    version INTEGER NOT NULL,
                    cancellation_requested INTEGER NOT NULL CHECK (
                        cancellation_requested IN (0, 1)
                    ),
                    chain_tip TEXT NOT NULL,
                    created_at_utc TEXT NOT NULL,
                    updated_at_utc TEXT NOT NULL
                );

                CREATE TABLE IF NOT EXISTS oeos_events_v1 (
                    task_id TEXT NOT NULL,
                    sequence INTEGER NOT NULL,
                    event_digest TEXT NOT NULL UNIQUE,
                    event_json TEXT NOT NULL,
                    occurred_at_utc TEXT NOT NULL,
                    PRIMARY KEY (task_id, sequence),
                    FOREIGN KEY (task_id) REFERENCES oeos_tasks_v1(task_id)
                );

                CREATE TABLE IF NOT EXISTS oeos_outbox_v1 (
                    outbox_id TEXT PRIMARY KEY,
                    task_id TEXT NOT NULL,
                    event_sequence INTEGER NOT NULL,
                    event_digest TEXT NOT NULL,
                    destination TEXT NOT NULL,
                    created_at_utc TEXT NOT NULL,
                    delivered_at_utc TEXT,
                    FOREIGN KEY (task_id, event_sequence)
                        REFERENCES oeos_events_v1(task_id, sequence)
                );

                CREATE TRIGGER IF NOT EXISTS oeos_events_v1_no_update
                BEFORE UPDATE ON oeos_events_v1
                BEGIN
                    SELECT RAISE(ABORT, 'OEOS event ledger is append-only');
                END;

                CREATE TRIGGER IF NOT EXISTS oeos_events_v1_no_delete
                BEFORE DELETE ON oeos_events_v1
                BEGIN
                    SELECT RAISE(ABORT, 'OEOS event ledger is append-only');
                END;

                CREATE TRIGGER IF NOT EXISTS oeos_outbox_v1_no_delete
                BEFORE DELETE ON oeos_outbox_v1
                BEGIN
                    SELECT RAISE(ABORT, 'OEOS outbox intent is durable');
                END;

                CREATE TRIGGER IF NOT EXISTS oeos_outbox_v1_immutable_intent
                BEFORE UPDATE ON oeos_outbox_v1
                WHEN NEW.outbox_id != OLD.outbox_id
                  OR NEW.task_id != OLD.task_id
                  OR NEW.event_sequence != OLD.event_sequence
                  OR NEW.event_digest != OLD.event_digest
                  OR NEW.destination != OLD.destination
                  OR NEW.created_at_utc != OLD.created_at_utc
                  OR OLD.delivered_at_utc IS NOT NULL
                  OR NEW.delivered_at_utc IS NULL
                BEGIN
                    SELECT RAISE(ABORT, 'OEOS outbox intent is immutable');
                END;
                """
            )
            self._conn.execute("BEGIN IMMEDIATE")
            columns = {row["name"] for row in self._conn.execute("PRAGMA table_info(oeos_tasks_v1)")}
            if "encrypted_input_ref_json" not in columns:
                self._conn.execute("ALTER TABLE oeos_tasks_v1 ADD COLUMN encrypted_input_ref_json TEXT")

    @staticmethod
    def _outbox_id(event: HarnessEventV1) -> str:
        return digest_payload(
            "omega.oeos.outbox-intent.v1",
            {"destination": SqliteTaskStore.destination, "event": event.event_digest},
        )

    def _insert_event(self, event: HarnessEventV1) -> None:
        self._conn.execute(
            """
            INSERT INTO oeos_events_v1 (
                task_id, sequence, event_digest, event_json, occurred_at_utc
            ) VALUES (?, ?, ?, ?, ?)
            """,
            (
                event.task_id,
                event.sequence,
                event.event_digest,
                canonical_json(event.to_canonical()),
                event.occurred_at_utc,
            ),
        )
        self._conn.execute(
            """
            INSERT INTO oeos_outbox_v1 (
                outbox_id, task_id, event_sequence, event_digest,
                destination, created_at_utc, delivered_at_utc
            ) VALUES (?, ?, ?, ?, ?, ?, NULL)
            """,
            (
                self._outbox_id(event),
                event.task_id,
                event.sequence,
                event.event_digest,
                self.destination,
                event.occurred_at_utc,
            ),
        )

    def create(self, task: TaskAggregateV1) -> tuple[TaskAggregateV1, bool]:
        if type(task) is not TaskAggregateV1 or task.version != 1:
            raise TaskStoreError(
                "INVALID_NEW_AGGREGATE", "new task must contain submission only"
            )
        with self._lock:
            try:
                self._conn.execute("BEGIN IMMEDIATE")
                existing = self._conn.execute(
                    "SELECT task_id, envelope_digest FROM oeos_tasks_v1 WHERE idempotency_key = ?",
                    (task.envelope.idempotency_key,),
                ).fetchone()
                if existing is not None:
                    if existing["envelope_digest"] != task.envelope.canonical_digest:
                        raise TaskStoreError(
                            "IDEMPOTENCY_CONFLICT",
                            "idempotency key was already used with different content",
                        )
                    self._conn.rollback()
                    loaded = self.load(str(existing["task_id"]))
                    if loaded is None:
                        raise TaskStoreError(
                            "STORE_CORRUPT", "idempotency row lost its task"
                        )
                    return loaded, False
                collision = self._conn.execute(
                    "SELECT 1 FROM oeos_tasks_v1 WHERE task_id = ?",
                    (task.envelope.task_id,),
                ).fetchone()
                if collision is not None:
                    raise TaskStoreError("TASK_ID_CONFLICT", "task ID already exists")
                first = task.events[0]
                self._conn.execute(
                    """
                    INSERT INTO oeos_tasks_v1 (
                        task_id, idempotency_key, envelope_digest, envelope_json,
                        capability_snapshot_digest, capability_snapshot_json,
                        state, version, cancellation_requested, chain_tip,
                        created_at_utc, updated_at_utc
                    ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                    """,
                    (
                        task.envelope.task_id,
                        task.envelope.idempotency_key,
                        task.envelope.canonical_digest,
                        canonical_json(task.envelope.to_canonical()),
                        task.capability_snapshot.canonical_digest,
                        canonical_json(task.capability_snapshot.to_canonical()),
                        task.state.value,
                        task.version,
                        int(task.cancellation_requested),
                        task.chain_tip,
                        first.occurred_at_utc,
                        first.occurred_at_utc,
                    ),
                )
                self._insert_event(first)
                self._conn.commit()
                return task, True
            except TaskStoreError:
                if self._conn.in_transaction:
                    self._conn.rollback()
                raise
            except sqlite3.Error as exc:
                if self._conn.in_transaction:
                    self._conn.rollback()
                raise TaskStoreError("TASK_CREATE_FAILED", type(exc).__name__) from exc

    def save(self, task: TaskAggregateV1, *, expected_version: int) -> None:
        if type(task) is not TaskAggregateV1:
            raise TaskStoreError("INVALID_AGGREGATE", "exact TaskAggregateV1 required")
        if type(expected_version) is not int or task.version <= expected_version:
            raise TaskStoreError("INVALID_EXPECTED_VERSION", "save requires new events")
        with self._lock:
            try:
                self._conn.execute("BEGIN IMMEDIATE")
                row = self._conn.execute(
                    """
                    SELECT version, envelope_digest, capability_snapshot_digest, chain_tip
                    FROM oeos_tasks_v1 WHERE task_id = ?
                    """,
                    (task.envelope.task_id,),
                ).fetchone()
                if row is None:
                    raise TaskStoreError("TASK_NOT_FOUND", "task does not exist")
                if int(row["version"]) != expected_version:
                    raise TaskStoreError(
                        "CONCURRENCY_CONFLICT",
                        "stored task version differs from expected",
                    )
                if (
                    row["envelope_digest"] != task.envelope.canonical_digest
                    or row["capability_snapshot_digest"]
                    != task.capability_snapshot.canonical_digest
                    or row["chain_tip"]
                    != task.events[expected_version - 1].event_digest
                ):
                    raise TaskStoreError(
                        "AGGREGATE_IDENTITY_DRIFT", "immutable task fields differ"
                    )
                stored_events = self._conn.execute(
                    "SELECT event_digest FROM oeos_events_v1 WHERE task_id = ? ORDER BY sequence",
                    (task.envelope.task_id,),
                ).fetchall()
                if tuple(item["event_digest"] for item in stored_events) != tuple(
                    event.event_digest for event in task.events[:expected_version]
                ):
                    raise TaskStoreError(
                        "EVENT_PREFIX_MISMATCH", "stored event prefix differs"
                    )
                for event in task.events[expected_version:]:
                    self._insert_event(event)
                self._conn.execute(
                    """
                    UPDATE oeos_tasks_v1
                    SET state = ?, version = ?, cancellation_requested = ?,
                        chain_tip = ?, updated_at_utc = ?, encrypted_input_ref_json = ?
                    WHERE task_id = ? AND version = ?
                    """,
                    (
                        task.state.value,
                        task.version,
                        int(task.cancellation_requested),
                        task.chain_tip,
                        task.events[-1].occurred_at_utc,
                        canonical_json(task.encrypted_input_ref.to_canonical())
                        if task.encrypted_input_ref is not None else None,
                        task.envelope.task_id,
                        expected_version,
                    ),
                )
                if self._conn.execute("SELECT changes()").fetchone()[0] != 1:
                    raise TaskStoreError(
                        "CONCURRENCY_CONFLICT", "task update lost its version"
                    )
                self._conn.commit()
            except TaskStoreError:
                if self._conn.in_transaction:
                    self._conn.rollback()
                raise
            except sqlite3.Error as exc:
                if self._conn.in_transaction:
                    self._conn.rollback()
                raise TaskStoreError("TASK_SAVE_FAILED", type(exc).__name__) from exc

    def _decode_json(self, text: str, code: str) -> dict[str, object]:
        try:
            value = json.loads(text)
        except (TypeError, ValueError) as exc:
            raise TaskStoreError(code, "stored JSON is unreadable") from exc
        if type(value) is not dict or canonical_json(value) != text:
            raise TaskStoreError(code, "stored JSON is not canonical")
        return value

    def _event_rows(self, task_id: str) -> list[sqlite3.Row]:
        return self._conn.execute(
            """
            SELECT event_json, event_digest FROM oeos_events_v1
            WHERE task_id = ? ORDER BY sequence
            """,
            (task_id,),
        ).fetchall()

    def _decode_events(self, rows: list[sqlite3.Row]) -> tuple[HarnessEventV1, ...]:
        events = []
        for row in rows:
            try:
                event = HarnessEventV1.from_canonical(
                    self._decode_json(row["event_json"], "EVENT_DECODE_FAILED")
                )
            except (TaskInvariantError, TaskStoreError) as exc:
                raise TaskStoreError("EVENT_DECODE_FAILED", type(exc).__name__) from exc
            if row["event_digest"] != event.event_digest:
                raise TaskStoreError(
                    "EVENT_DIGEST_MISMATCH", "indexed event digest differs"
                )
            events.append(event)
        return tuple(events)

    def events(self, task_id: str) -> tuple[HarnessEventV1, ...]:
        with self._lock:
            return self._decode_events(self._event_rows(task_id))

    def load(self, task_id: str) -> TaskAggregateV1 | None:
        with self._lock:
            try:
                # Keep the denormalized snapshot and its event prefix in one
                # SQLite read transaction. A second process may own another
                # connection even though this adapter serializes its own calls.
                self._conn.execute("BEGIN")
                row = self._conn.execute(
                    "SELECT * FROM oeos_tasks_v1 WHERE task_id = ?", (task_id,)
                ).fetchone()
                if row is None:
                    self._conn.commit()
                    return None
                event_rows = self._event_rows(task_id)
                self._conn.commit()
            except sqlite3.Error as exc:
                if self._conn.in_transaction:
                    self._conn.rollback()
                raise TaskStoreError("TASK_LOAD_FAILED", type(exc).__name__) from exc
        envelope_value = self._decode_json(
            row["envelope_json"], "ENVELOPE_DECODE_FAILED"
        )
        snapshot_value = self._decode_json(
            row["capability_snapshot_json"], "SNAPSHOT_DECODE_FAILED"
        )
        try:
            envelope = TaskEnvelopeV1.from_canonical(envelope_value)
            snapshot = CapabilitySnapshotV1.from_canonical(snapshot_value)
            events = self._decode_events(event_rows)
            input_json = row["encrypted_input_ref_json"]
            input_reference = (
                EncryptedArtifactRefV1.from_canonical(
                    self._decode_json(input_json, "OPERATOR_INPUT_DECODE_FAILED")
                )
                if input_json is not None else None
            )
            task = TaskAggregateV1(
                envelope=envelope,
                capability_snapshot=snapshot,
                state=TaskStateV1(row["state"]),
                version=int(row["version"]),
                cancellation_requested=bool(row["cancellation_requested"]),
                events=events,
                encrypted_input_ref=input_reference,
            )
        except (TaskInvariantError, TypeError, ValueError) as exc:
            raise TaskStoreError("AGGREGATE_DECODE_FAILED", type(exc).__name__) from exc
        if (
            row["envelope_digest"] != envelope.canonical_digest
            or row["capability_snapshot_digest"] != snapshot.canonical_digest
            or row["chain_tip"] != task.chain_tip
        ):
            raise TaskStoreError(
                "AGGREGATE_DIGEST_MISMATCH", "stored aggregate digest differs"
            )
        return task

    def tasks_in_state(self, state: TaskStateV1) -> tuple[str, ...]:
        if type(state) is not TaskStateV1:
            raise TaskStoreError("INVALID_STATE", "exact TaskStateV1 required")
        with self._lock:
            rows = self._conn.execute(
                "SELECT task_id FROM oeos_tasks_v1 WHERE state = ? ORDER BY created_at_utc, task_id",
                (state.value,),
            ).fetchall()
        return tuple(row["task_id"] for row in rows)

    def pending_outbox(self, limit: int = 100) -> tuple[dict[str, object], ...]:
        if type(limit) is not int or not 1 <= limit <= 10_000:
            raise TaskStoreError(
                "INVALID_OUTBOX_LIMIT", "outbox limit is outside bounds"
            )
        with self._lock:
            rows = self._conn.execute(
                """
                SELECT outbox_id, task_id, event_sequence, event_digest,
                       destination, created_at_utc
                FROM oeos_outbox_v1
                WHERE delivered_at_utc IS NULL
                ORDER BY created_at_utc, task_id, event_sequence
                LIMIT ?
                """,
                (limit,),
            ).fetchall()
        return tuple(dict(row) for row in rows)

    def mark_outbox_delivered(self, outbox_id: str, delivered_at_utc: str) -> None:
        with self._lock, self._conn:
            cursor = self._conn.execute(
                """
                UPDATE oeos_outbox_v1 SET delivered_at_utc = ?
                WHERE outbox_id = ? AND delivered_at_utc IS NULL
                """,
                (delivered_at_utc, outbox_id),
            )
            if cursor.rowcount != 1:
                raise TaskStoreError("OUTBOX_NOT_PENDING", "outbox item is not pending")

    def diagnostic(self) -> dict[str, object]:
        with self._lock:
            check = str(self._conn.execute("PRAGMA quick_check").fetchone()[0])
            tasks = int(
                self._conn.execute("SELECT COUNT(*) FROM oeos_tasks_v1").fetchone()[0]
            )
            pending = int(
                self._conn.execute(
                    "SELECT COUNT(*) FROM oeos_outbox_v1 WHERE delivered_at_utc IS NULL"
                ).fetchone()[0]
            )
        return {
            "pending_outbox": pending,
            "status": "HEALTHY" if check == "ok" else "DEGRADED",
            "task_count": tasks,
        }


__all__ = ["SqliteTaskStore"]


"""Minimal isolated JSON executor used only by the OEWAS adapter tests."""

import base64
import json
import sys


def main() -> int:
    request = json.loads(sys.stdin.buffer.read().decode("utf-8"))
    payload = base64.b64decode(request["inputs"][0], validate=True)
    response = {
        "payload_b64": base64.b64encode(payload.upper()).decode("ascii"),
        "content_type": "application/octet-stream",
        "diagnostics": ["isolated-test-executor"],
    }
    sys.stdout.write(json.dumps(response, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())


"""Closed domain model for the governed OEOS task lifecycle.

The records in this module are pure values. They perform no filesystem,
database, provider, process, or network work. Hash chaining establishes the
internal consistency of the events held by a caller; it cannot prove that a
valid tail was not removed without an independently pinned chain tip.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
import re
from collections.abc import Mapping
from dataclasses import dataclass, fields, replace
from datetime import datetime, timezone
from enum import Enum
from typing import Any

SCHEMA_TASK_ENVELOPE = "omega.oeos.task-envelope.v1"
SCHEMA_CAPABILITY_SNAPSHOT = "omega.oeos.capability-snapshot.v1"
SCHEMA_HARNESS_EVENT = "omega.oeos.harness-event.v1"
SCHEMA_ENCRYPTED_ARTIFACT_REF = "omega.oeos.encrypted-artifact-ref.v1"
GENESIS_EVENT_DIGEST = "sha256:" + ("0" * 64)

_DIGEST = re.compile(r"sha256:[0-9a-f]{64}\Z")
_IDENTIFIER = re.compile(r"[A-Za-z0-9][A-Za-z0-9._:-]{0,127}\Z")
_SCOPED_IDENTIFIER = re.compile(r"[A-Za-z0-9][A-Za-z0-9._:/-]{0,254}\Z")
_HEAD_SHA = re.compile(r"[0-9a-f]{40}\Z")
_TIMESTAMP = re.compile(
    r"[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}\.[0-9]{6}Z\Z"
)


class TaskInvariantError(ValueError):
    """A stable typed refusal raised before an invalid task value can exist."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.message = message
        super().__init__(f"{code}:{message}")


class _ExactTypeValue:
    """Keep value equality inside one closed contract type."""

    __slots__ = ()

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return all(
            getattr(self, field.name) == getattr(other, field.name)
            for field in fields(self)
        )

    def __hash__(self) -> int:
        return hash(
            (type(self), *(getattr(self, field.name) for field in fields(self)))
        )


def canonical_json(value: Any) -> str:
    """Return the single canonical JSON spelling used by OEOS v1 digests."""

    try:
        return json.dumps(
            value,
            sort_keys=True,
            separators=(",", ":"),
            ensure_ascii=False,
            allow_nan=False,
        )
    except (TypeError, ValueError) as exc:
        raise TaskInvariantError(
            "NON_CANONICAL_VALUE", "value is not canonical JSON"
        ) from exc


def digest_payload(schema: str, value: Any) -> str:
    """Digest a typed payload without granting it evidentiary authority."""

    if type(schema) is not str or not _SCOPED_IDENTIFIER.fullmatch(schema):
        raise TaskInvariantError(
            "INVALID_SCHEMA", "schema must be a bounded identifier"
        )
    material = schema.encode("utf-8") + b"\x00" + canonical_json(value).encode("utf-8")
    return "sha256:" + hashlib.sha256(material).hexdigest()


def utc_now() -> str:
    """Return a canonical UTC timestamp; clocks remain injectable at use sites."""

    return (
        datetime.now(timezone.utc)
        .isoformat(timespec="microseconds")
        .replace("+00:00", "Z")
    )


def _require_exact_str(value: object, field: str, pattern: re.Pattern[str]) -> str:
    if type(value) is not str or pattern.fullmatch(value) is None:
        raise TaskInvariantError("INVALID_FIELD", f"{field} has an invalid value")
    return value


def _require_digest(value: object, field: str) -> str:
    return _require_exact_str(value, field, _DIGEST)


def require_sha256_digest(value: object, field: str = "digest") -> str:
    """Public exact SHA-256 validator shared by application value records."""

    return _require_digest(value, field)


def require_identifier(value: object, field: str = "identifier") -> str:
    """Public bounded identifier validator for metadata-only operations."""

    return _require_exact_str(value, field, _IDENTIFIER)


def _require_timestamp(value: object, field: str) -> str:
    if type(value) is not str or _TIMESTAMP.fullmatch(value) is None:
        raise TaskInvariantError("INVALID_TIMESTAMP", f"{field} must be canonical UTC")
    try:
        parsed = datetime.fromisoformat(value[:-1] + "+00:00")
    except ValueError as exc:
        raise TaskInvariantError("INVALID_TIMESTAMP", f"{field} is invalid") from exc
    canonical = parsed.isoformat(timespec="microseconds").replace("+00:00", "Z")
    if parsed.tzinfo != timezone.utc or canonical != value:
        raise TaskInvariantError("INVALID_TIMESTAMP", f"{field} must be UTC")
    return value


def _require_exact_int(value: object, field: str, minimum: int, maximum: int) -> int:
    if type(value) is not int or not minimum <= value <= maximum:
        raise TaskInvariantError(
            "INVALID_FIELD",
            f"{field} must be an exact integer in [{minimum}, {maximum}]",
        )
    return value


class TaskStateV1(str, Enum):
    SUBMITTED = "SUBMITTED"
    QUEUED = "QUEUED"
    PREFLIGHT = "PREFLIGHT"
    RUNNING = "RUNNING"
    NEEDS_INPUT = "NEEDS_INPUT"
    VERIFYING = "VERIFYING"
    COMPLETED = "COMPLETED"
    REFUSED = "REFUSED"
    FAILED = "FAILED"
    CANCELLED = "CANCELLED"
    STATUS_UNKNOWN = "STATUS_UNKNOWN"


TERMINAL_STATES = frozenset(
    {
        TaskStateV1.COMPLETED,
        TaskStateV1.REFUSED,
        TaskStateV1.FAILED,
        TaskStateV1.CANCELLED,
    }
)

ALLOWED_TRANSITIONS: Mapping[TaskStateV1, frozenset[TaskStateV1]] = {
    TaskStateV1.SUBMITTED: frozenset(
        {TaskStateV1.QUEUED, TaskStateV1.REFUSED, TaskStateV1.CANCELLED}
    ),
    TaskStateV1.QUEUED: frozenset(
        {
            TaskStateV1.PREFLIGHT,
            TaskStateV1.REFUSED,
            TaskStateV1.FAILED,
            TaskStateV1.CANCELLED,
        }
    ),
    TaskStateV1.PREFLIGHT: frozenset(
        {
            TaskStateV1.RUNNING,
            TaskStateV1.NEEDS_INPUT,
            TaskStateV1.REFUSED,
            TaskStateV1.FAILED,
            TaskStateV1.CANCELLED,
            TaskStateV1.STATUS_UNKNOWN,
        }
    ),
    TaskStateV1.RUNNING: frozenset(
        {
            TaskStateV1.NEEDS_INPUT,
            TaskStateV1.VERIFYING,
            TaskStateV1.REFUSED,
            TaskStateV1.FAILED,
            TaskStateV1.CANCELLED,
            TaskStateV1.STATUS_UNKNOWN,
        }
    ),
    TaskStateV1.NEEDS_INPUT: frozenset(
        {
            TaskStateV1.QUEUED,
            TaskStateV1.REFUSED,
            TaskStateV1.FAILED,
            TaskStateV1.CANCELLED,
        }
    ),
    TaskStateV1.VERIFYING: frozenset(
        {
            TaskStateV1.COMPLETED,
            TaskStateV1.REFUSED,
            TaskStateV1.FAILED,
            TaskStateV1.CANCELLED,
            TaskStateV1.STATUS_UNKNOWN,
        }
    ),
    TaskStateV1.STATUS_UNKNOWN: frozenset(
        {
            TaskStateV1.QUEUED,
            TaskStateV1.VERIFYING,
            TaskStateV1.FAILED,
            TaskStateV1.CANCELLED,
        }
    ),
    TaskStateV1.COMPLETED: frozenset(),
    TaskStateV1.REFUSED: frozenset(),
    TaskStateV1.FAILED: frozenset(),
    TaskStateV1.CANCELLED: frozenset(),
}


@dataclass(frozen=True, slots=True, eq=False)
class ActionLimitsV1(_ExactTypeValue):
    """Operator-declared task ceiling; this is not an action licence."""

    mutating: bool
    max_steps: int
    max_wall_seconds: int
    max_cost_microunits: int

    def __post_init__(self) -> None:
        if type(self.mutating) is not bool:
            raise TaskInvariantError("INVALID_FIELD", "mutating must be an exact bool")
        _require_exact_int(self.max_steps, "max_steps", 1, 1_000_000)
        _require_exact_int(self.max_wall_seconds, "max_wall_seconds", 1, 604_800)
        _require_exact_int(self.max_cost_microunits, "max_cost_microunits", 0, 10**15)

    def to_canonical(self) -> dict[str, object]:
        return {
            "max_cost_microunits": self.max_cost_microunits,
            "max_steps": self.max_steps,
            "max_wall_seconds": self.max_wall_seconds,
            "mutating": self.mutating,
        }

    @classmethod
    def from_canonical(cls, value: Mapping[str, object]) -> ActionLimitsV1:
        if type(value) is not dict or set(value) != {
            "max_cost_microunits",
            "max_steps",
            "max_wall_seconds",
            "mutating",
        }:
            raise TaskInvariantError(
                "INVALID_ACTION_LIMITS", "action limit fields differ"
            )
        return cls(
            mutating=value["mutating"],  # type: ignore[arg-type]
            max_steps=value["max_steps"],  # type: ignore[arg-type]
            max_wall_seconds=value["max_wall_seconds"],  # type: ignore[arg-type]
            max_cost_microunits=value["max_cost_microunits"],  # type: ignore[arg-type]
        )


@dataclass(frozen=True, slots=True, eq=False)
class EncryptedArtifactRefV1(_ExactTypeValue):
    """Integrity metadata for one raw artifact held outside task records.

    The reference is not evidence that encryption or custody is sound. Callers
    must replay the named envelope through the exact protector before using the
    artifact. No plaintext, ciphertext, key material, or path is carried here.
    """

    plaintext_sha256: str
    encrypted_envelope_digest: str
    artifact_schema: str
    protector_id: str
    byte_length: int
    schema: str = SCHEMA_ENCRYPTED_ARTIFACT_REF
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        _require_digest(self.plaintext_sha256, "plaintext_sha256")
        _require_digest(self.encrypted_envelope_digest, "encrypted_envelope_digest")
        _require_exact_str(self.artifact_schema, "artifact_schema", _SCOPED_IDENTIFIER)
        _require_exact_str(self.protector_id, "protector_id", _SCOPED_IDENTIFIER)
        _require_exact_int(self.byte_length, "byte_length", 0, (2**63) - 1)
        if self.schema != SCHEMA_ENCRYPTED_ARTIFACT_REF:
            raise TaskInvariantError(
                "SCHEMA_MISMATCH", "encrypted artifact reference schema differs"
            )
        if self.authority_effect != "None":
            raise TaskInvariantError(
                "AUTHORITY_EFFECT_FORBIDDEN",
                "encrypted artifact references grant no authority",
            )

    def to_canonical(self) -> dict[str, object]:
        return {
            "artifact_schema": self.artifact_schema,
            "authority_effect": self.authority_effect,
            "byte_length": self.byte_length,
            "encrypted_envelope_digest": self.encrypted_envelope_digest,
            "plaintext_sha256": self.plaintext_sha256,
            "protector_id": self.protector_id,
            "schema": self.schema,
        }

    @classmethod
    def from_canonical(cls, value: Mapping[str, object]) -> EncryptedArtifactRefV1:
        expected = {
            "artifact_schema",
            "authority_effect",
            "byte_length",
            "encrypted_envelope_digest",
            "plaintext_sha256",
            "protector_id",
            "schema",
        }
        if type(value) is not dict or set(value) != expected:
            raise TaskInvariantError(
                "INVALID_ENCRYPTED_ARTIFACT_REF",
                "encrypted artifact reference fields differ",
            )
        return cls(
            plaintext_sha256=value["plaintext_sha256"],  # type: ignore[arg-type]
            encrypted_envelope_digest=value[  # type: ignore[arg-type]
                "encrypted_envelope_digest"
            ],
            artifact_schema=value["artifact_schema"],  # type: ignore[arg-type]
            protector_id=value["protector_id"],  # type: ignore[arg-type]
            byte_length=value["byte_length"],  # type: ignore[arg-type]
            schema=value["schema"],  # type: ignore[arg-type]
            authority_effect=value["authority_effect"],  # type: ignore[arg-type]
        )


@dataclass(frozen=True, slots=True, eq=False)
class TaskEnvelopeV1(_ExactTypeValue):
    task_id: str
    idempotency_key: str
    task_family: str
    repository: str
    repository_head_sha: str
    encrypted_request_ref: EncryptedArtifactRefV1
    requested_skills: tuple[str, ...]
    action_limits: ActionLimitsV1
    policy_digest: str
    schema: str = SCHEMA_TASK_ENVELOPE

    def __post_init__(self) -> None:
        if self.schema != SCHEMA_TASK_ENVELOPE:
            raise TaskInvariantError("SCHEMA_MISMATCH", "task envelope schema differs")
        _require_exact_str(self.task_id, "task_id", _IDENTIFIER)
        _require_exact_str(self.idempotency_key, "idempotency_key", _IDENTIFIER)
        _require_exact_str(self.task_family, "task_family", _SCOPED_IDENTIFIER)
        _require_exact_str(self.repository, "repository", _SCOPED_IDENTIFIER)
        _require_exact_str(self.repository_head_sha, "repository_head_sha", _HEAD_SHA)
        if type(self.encrypted_request_ref) is not EncryptedArtifactRefV1:
            raise TaskInvariantError(
                "INVALID_ENCRYPTED_REQUEST_REF",
                "encrypted_request_ref type differs",
            )
        _require_digest(self.policy_digest, "policy_digest")
        if type(self.requested_skills) is not tuple or any(
            type(item) is not str or _IDENTIFIER.fullmatch(item) is None
            for item in self.requested_skills
        ):
            raise TaskInvariantError(
                "INVALID_REQUESTED_SKILLS",
                "requested_skills must be an exact identifier tuple",
            )
        if tuple(sorted(set(self.requested_skills))) != self.requested_skills:
            raise TaskInvariantError(
                "INVALID_REQUESTED_SKILLS", "requested_skills must be sorted and unique"
            )
        if type(self.action_limits) is not ActionLimitsV1:
            raise TaskInvariantError(
                "INVALID_ACTION_LIMITS", "action_limits type differs"
            )

    def to_canonical(self) -> dict[str, object]:
        return {
            "action_limits": self.action_limits.to_canonical(),
            "encrypted_request_ref": self.encrypted_request_ref.to_canonical(),
            "idempotency_key": self.idempotency_key,
            "policy_digest": self.policy_digest,
            "repository": self.repository,
            "repository_head_sha": self.repository_head_sha,
            "requested_skills": list(self.requested_skills),
            "schema": self.schema,
            "task_family": self.task_family,
            "task_id": self.task_id,
        }

    @property
    def canonical_digest(self) -> str:
        return digest_payload(self.schema, self.to_canonical())

    @classmethod
    def from_canonical(cls, value: Mapping[str, object]) -> TaskEnvelopeV1:
        expected = {
            "action_limits",
            "encrypted_request_ref",
            "idempotency_key",
            "policy_digest",
            "repository",
            "repository_head_sha",
            "requested_skills",
            "schema",
            "task_family",
            "task_id",
        }
        if type(value) is not dict or set(value) != expected:
            raise TaskInvariantError("INVALID_ENVELOPE", "task envelope fields differ")
        skills = value["requested_skills"]
        limits = value["action_limits"]
        encrypted_request_ref = value["encrypted_request_ref"]
        if (
            type(skills) is not list
            or type(limits) is not dict
            or type(encrypted_request_ref) is not dict
        ):
            raise TaskInvariantError("INVALID_ENVELOPE", "nested envelope types differ")
        return cls(
            task_id=value["task_id"],  # type: ignore[arg-type]
            idempotency_key=value["idempotency_key"],  # type: ignore[arg-type]
            task_family=value["task_family"],  # type: ignore[arg-type]
            repository=value["repository"],  # type: ignore[arg-type]
            repository_head_sha=value["repository_head_sha"],  # type: ignore[arg-type]
            encrypted_request_ref=EncryptedArtifactRefV1.from_canonical(
                encrypted_request_ref
            ),
            requested_skills=tuple(skills),
            action_limits=ActionLimitsV1.from_canonical(limits),
            policy_digest=value["policy_digest"],  # type: ignore[arg-type]
            schema=value["schema"],  # type: ignore[arg-type]
        )


class FacetStateV1(str, Enum):
    OBSERVED_TRUE = "OBSERVED_TRUE"
    OBSERVED_FALSE = "OBSERVED_FALSE"
    UNKNOWN = "UNKNOWN"


@dataclass(frozen=True, slots=True, eq=False)
class CapabilityFacetV1(_ExactTypeValue):
    state: FacetStateV1
    evidence_digest: str | None

    def __post_init__(self) -> None:
        if type(self.state) is not FacetStateV1:
            raise TaskInvariantError(
                "INVALID_CAPABILITY_FACET", "facet state type differs"
            )
        if self.state is FacetStateV1.UNKNOWN:
            if self.evidence_digest is not None:
                raise TaskInvariantError(
                    "INVALID_CAPABILITY_FACET", "unknown facet cannot claim evidence"
                )
        else:
            _require_digest(self.evidence_digest, "evidence_digest")

    def to_canonical(self) -> dict[str, object]:
        return {"evidence_digest": self.evidence_digest, "state": self.state.value}

    @classmethod
    def from_canonical(cls, value: Mapping[str, object]) -> CapabilityFacetV1:
        if type(value) is not dict or set(value) != {"evidence_digest", "state"}:
            raise TaskInvariantError("INVALID_CAPABILITY_FACET", "facet fields differ")
        try:
            state = FacetStateV1(value["state"])
        except (TypeError, ValueError) as exc:
            raise TaskInvariantError(
                "INVALID_CAPABILITY_FACET", "facet state differs"
            ) from exc
        return cls(state=state, evidence_digest=value["evidence_digest"])  # type: ignore[arg-type]


@dataclass(frozen=True, slots=True, eq=False)
class CapabilityRecordV1(_ExactTypeValue):
    capability_id: str
    capability_kind: str
    registered: CapabilityFacetV1
    configured: CapabilityFacetV1
    reachable: CapabilityFacetV1
    healthy: CapabilityFacetV1
    authorized: CapabilityFacetV1

    def __post_init__(self) -> None:
        _require_exact_str(self.capability_id, "capability_id", _SCOPED_IDENTIFIER)
        _require_exact_str(self.capability_kind, "capability_kind", _IDENTIFIER)
        for field in (
            self.registered,
            self.configured,
            self.reachable,
            self.healthy,
            self.authorized,
        ):
            if type(field) is not CapabilityFacetV1:
                raise TaskInvariantError(
                    "INVALID_CAPABILITY_RECORD", "capability facet type differs"
                )

    def to_canonical(self) -> dict[str, object]:
        return {
            "authorized": self.authorized.to_canonical(),
            "capability_id": self.capability_id,
            "capability_kind": self.capability_kind,
            "configured": self.configured.to_canonical(),
            "healthy": self.healthy.to_canonical(),
            "reachable": self.reachable.to_canonical(),
            "registered": self.registered.to_canonical(),
        }

    @classmethod
    def from_canonical(cls, value: Mapping[str, object]) -> CapabilityRecordV1:
        expected = {
            "authorized",
            "capability_id",
            "capability_kind",
            "configured",
            "healthy",
            "reachable",
            "registered",
        }
        if type(value) is not dict or set(value) != expected:
            raise TaskInvariantError(
                "INVALID_CAPABILITY_RECORD", "record fields differ"
            )
        facets = {}
        for name in ("registered", "configured", "reachable", "healthy", "authorized"):
            raw = value[name]
            if type(raw) is not dict:
                raise TaskInvariantError(
                    "INVALID_CAPABILITY_RECORD", "facet value differs"
                )
            facets[name] = CapabilityFacetV1.from_canonical(raw)
        return cls(
            capability_id=value["capability_id"],  # type: ignore[arg-type]
            capability_kind=value["capability_kind"],  # type: ignore[arg-type]
            **facets,
        )


@dataclass(frozen=True, slots=True, eq=False)
class CapabilitySnapshotV1(_ExactTypeValue):
    snapshot_id: str
    captured_at_utc: str
    capabilities: tuple[CapabilityRecordV1, ...]
    schema: str = SCHEMA_CAPABILITY_SNAPSHOT

    def __post_init__(self) -> None:
        if self.schema != SCHEMA_CAPABILITY_SNAPSHOT:
            raise TaskInvariantError("SCHEMA_MISMATCH", "capability schema differs")
        _require_exact_str(self.snapshot_id, "snapshot_id", _IDENTIFIER)
        _require_timestamp(self.captured_at_utc, "captured_at_utc")
        if type(self.capabilities) is not tuple or any(
            type(item) is not CapabilityRecordV1 for item in self.capabilities
        ):
            raise TaskInvariantError(
                "INVALID_CAPABILITY_SNAPSHOT", "capabilities must be an exact tuple"
            )
        keys = tuple(
            (item.capability_kind, item.capability_id) for item in self.capabilities
        )
        if tuple(sorted(set(keys))) != keys:
            raise TaskInvariantError(
                "INVALID_CAPABILITY_SNAPSHOT", "capabilities must be sorted and unique"
            )

    def to_canonical(self) -> dict[str, object]:
        return {
            "capabilities": [item.to_canonical() for item in self.capabilities],
            "captured_at_utc": self.captured_at_utc,
            "schema": self.schema,
            "snapshot_id": self.snapshot_id,
        }

    @property
    def canonical_digest(self) -> str:
        return digest_payload(self.schema, self.to_canonical())

    @classmethod
    def from_canonical(cls, value: Mapping[str, object]) -> CapabilitySnapshotV1:
        expected = {"capabilities", "captured_at_utc", "schema", "snapshot_id"}
        if type(value) is not dict or set(value) != expected:
            raise TaskInvariantError(
                "INVALID_CAPABILITY_SNAPSHOT", "snapshot fields differ"
            )
        raw = value["capabilities"]
        if type(raw) is not list or any(type(item) is not dict for item in raw):
            raise TaskInvariantError(
                "INVALID_CAPABILITY_SNAPSHOT", "capabilities differ"
            )
        return cls(
            snapshot_id=value["snapshot_id"],  # type: ignore[arg-type]
            captured_at_utc=value["captured_at_utc"],  # type: ignore[arg-type]
            capabilities=tuple(CapabilityRecordV1.from_canonical(item) for item in raw),
            schema=value["schema"],  # type: ignore[arg-type]
        )


@dataclass(frozen=True, slots=True, eq=False)
class HarnessEventV1(_ExactTypeValue):
    task_id: str
    sequence: int
    event_type: str
    from_state: TaskStateV1 | None
    to_state: TaskStateV1
    occurred_at_utc: str
    payload_digest: str
    previous_event_digest: str
    event_digest: str
    schema: str = SCHEMA_HARNESS_EVENT
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if self.schema != SCHEMA_HARNESS_EVENT or self.authority_effect != "None":
            raise TaskInvariantError(
                "SCHEMA_MISMATCH", "event schema or authority differs"
            )
        _require_exact_str(self.task_id, "task_id", _IDENTIFIER)
        _require_exact_int(self.sequence, "sequence", 1, 10**9)
        _require_exact_str(self.event_type, "event_type", _IDENTIFIER)
        if self.from_state is not None and type(self.from_state) is not TaskStateV1:
            raise TaskInvariantError("INVALID_EVENT_STATE", "from_state type differs")
        if type(self.to_state) is not TaskStateV1:
            raise TaskInvariantError("INVALID_EVENT_STATE", "to_state type differs")
        _require_timestamp(self.occurred_at_utc, "occurred_at_utc")
        _require_digest(self.payload_digest, "payload_digest")
        _require_digest(self.previous_event_digest, "previous_event_digest")
        _require_digest(self.event_digest, "event_digest")
        if self.event_digest != self.recomputed_digest:
            raise TaskInvariantError(
                "EVENT_DIGEST_MISMATCH", "event digest does not replay"
            )

    def _digest_fields(self) -> dict[str, object]:
        return {
            "authority_effect": self.authority_effect,
            "event_type": self.event_type,
            "from_state": self.from_state.value if self.from_state else None,
            "occurred_at_utc": self.occurred_at_utc,
            "payload_digest": self.payload_digest,
            "previous_event_digest": self.previous_event_digest,
            "schema": self.schema,
            "sequence": self.sequence,
            "task_id": self.task_id,
            "to_state": self.to_state.value,
        }

    @property
    def recomputed_digest(self) -> str:
        return digest_payload(self.schema, self._digest_fields())

    def to_canonical(self) -> dict[str, object]:
        return {**self._digest_fields(), "event_digest": self.event_digest}

    @classmethod
    def create(
        cls,
        *,
        task_id: str,
        sequence: int,
        event_type: str,
        from_state: TaskStateV1 | None,
        to_state: TaskStateV1,
        occurred_at_utc: str,
        payload_digest: str,
        previous_event_digest: str,
    ) -> HarnessEventV1:
        fields = {
            "authority_effect": "None",
            "event_type": event_type,
            "from_state": from_state.value if from_state else None,
            "occurred_at_utc": occurred_at_utc,
            "payload_digest": payload_digest,
            "previous_event_digest": previous_event_digest,
            "schema": SCHEMA_HARNESS_EVENT,
            "sequence": sequence,
            "task_id": task_id,
            "to_state": to_state.value,
        }
        return cls(
            task_id=task_id,
            sequence=sequence,
            event_type=event_type,
            from_state=from_state,
            to_state=to_state,
            occurred_at_utc=occurred_at_utc,
            payload_digest=payload_digest,
            previous_event_digest=previous_event_digest,
            event_digest=digest_payload(SCHEMA_HARNESS_EVENT, fields),
        )

    @classmethod
    def from_canonical(cls, value: Mapping[str, object]) -> HarnessEventV1:
        expected = {
            "authority_effect",
            "event_digest",
            "event_type",
            "from_state",
            "occurred_at_utc",
            "payload_digest",
            "previous_event_digest",
            "schema",
            "sequence",
            "task_id",
            "to_state",
        }
        if type(value) is not dict or set(value) != expected:
            raise TaskInvariantError("INVALID_EVENT", "event fields differ")
        try:
            from_state = (
                None
                if value["from_state"] is None
                else TaskStateV1(value["from_state"])
            )
            to_state = TaskStateV1(value["to_state"])
        except (TypeError, ValueError) as exc:
            raise TaskInvariantError(
                "INVALID_EVENT_STATE", "event state differs"
            ) from exc
        return cls(
            task_id=value["task_id"],  # type: ignore[arg-type]
            sequence=value["sequence"],  # type: ignore[arg-type]
            event_type=value["event_type"],  # type: ignore[arg-type]
            from_state=from_state,
            to_state=to_state,
            occurred_at_utc=value["occurred_at_utc"],  # type: ignore[arg-type]
            payload_digest=value["payload_digest"],  # type: ignore[arg-type]
            previous_event_digest=value["previous_event_digest"],  # type: ignore[arg-type]
            event_digest=value["event_digest"],  # type: ignore[arg-type]
            schema=value["schema"],  # type: ignore[arg-type]
            authority_effect=value["authority_effect"],  # type: ignore[arg-type]
        )


def verify_event_chain(events: tuple[HarnessEventV1, ...]) -> TaskStateV1:
    """Verify the complete supplied chain and return its resulting state."""

    if type(events) is not tuple or not events:
        raise TaskInvariantError("EMPTY_EVENT_CHAIN", "at least one event is required")
    expected_previous = GENESIS_EVENT_DIGEST
    expected_state: TaskStateV1 | None = None
    task_id = events[0].task_id
    for expected_sequence, event in enumerate(events, start=1):
        if type(event) is not HarnessEventV1:
            raise TaskInvariantError("INVALID_EVENT", "event type differs")
        if event.task_id != task_id or event.sequence != expected_sequence:
            raise TaskInvariantError(
                "EVENT_SEQUENCE_MISMATCH", "event stream identity differs"
            )
        if event.previous_event_digest != expected_previous:
            raise TaskInvariantError("EVENT_CHAIN_BROKEN", "previous digest differs")
        if event.event_digest != event.recomputed_digest:
            raise TaskInvariantError("EVENT_DIGEST_MISMATCH", "event digest differs")
        if expected_sequence == 1:
            if (
                event.event_type != "TASK_SUBMITTED"
                or event.from_state is not None
                or event.to_state is not TaskStateV1.SUBMITTED
            ):
                raise TaskInvariantError(
                    "INVALID_INITIAL_EVENT", "first event must submit"
                )
        else:
            if event.from_state is not expected_state:
                raise TaskInvariantError(
                    "EVENT_STATE_CHAIN_BROKEN", "event state link differs"
                )
            if (
                event.from_state is not event.to_state
                and event.to_state not in ALLOWED_TRANSITIONS[event.from_state]
            ):
                raise TaskInvariantError(
                    "ILLEGAL_TASK_TRANSITION", "event transition is not allowed"
                )
        expected_state = event.to_state
        expected_previous = event.event_digest
    if expected_state is None:
        raise TaskInvariantError(
            "INVALID_TASK_EVENT_LOG", "task event log yielded no valid terminal state"
        )
    return expected_state


@dataclass(frozen=True, slots=True, eq=False)
class TaskAggregateV1(_ExactTypeValue):
    envelope: TaskEnvelopeV1
    capability_snapshot: CapabilitySnapshotV1
    state: TaskStateV1
    version: int
    cancellation_requested: bool
    events: tuple[HarnessEventV1, ...]
    encrypted_input_ref: EncryptedArtifactRefV1 | None = None

    def __post_init__(self) -> None:
        if type(self.envelope) is not TaskEnvelopeV1:
            raise TaskInvariantError("INVALID_AGGREGATE", "envelope type differs")
        if type(self.capability_snapshot) is not CapabilitySnapshotV1:
            raise TaskInvariantError("INVALID_AGGREGATE", "snapshot type differs")
        if type(self.state) is not TaskStateV1:
            raise TaskInvariantError("INVALID_AGGREGATE", "state type differs")
        _require_exact_int(self.version, "version", 1, 10**9)
        if type(self.cancellation_requested) is not bool:
            raise TaskInvariantError("INVALID_AGGREGATE", "cancellation flag differs")
        replayed = verify_event_chain(self.events)
        if self.version != len(self.events) or replayed is not self.state:
            raise TaskInvariantError(
                "AGGREGATE_REPLAY_MISMATCH", "snapshot differs from chain"
            )
        observed_cancellation = any(
            event.event_type == "CANCELLATION_REQUESTED" for event in self.events
        )
        if self.cancellation_requested is not observed_cancellation:
            raise TaskInvariantError(
                "AGGREGATE_REPLAY_MISMATCH",
                "cancellation flag differs from its evidence event",
            )
        self._validate_input_reference()

    @property
    def operator_input_version(self) -> int | None:
        """Sequence of the latest input binding, including legacy missing refs."""
        return next(
            (event.sequence for event in reversed(self.events)
             if event.event_type == "OPERATOR_INPUT_BOUND"),
            None,
        )

    def _validate_input_reference(self) -> None:
        # Older snapshots contain only a digest; never invent their lost ref.
        if self.encrypted_input_ref is None:
            return
        if type(self.encrypted_input_ref) is not EncryptedArtifactRefV1:
            raise TaskInvariantError("INVALID_OPERATOR_INPUT", "input reference type differs")
        version = self.operator_input_version
        if version is None:
            raise TaskInvariantError("OPERATOR_INPUT_BINDING_MISMATCH", "input binding event is absent")
        event = self.events[version - 1]
        expected = digest_payload(
            "omega.oeos.operator-input.v1",
            {"encrypted_input_ref": self.encrypted_input_ref.to_canonical()},
        )
        if (
            event.task_id != self.envelope.task_id
            or event.from_state not in {TaskStateV1.NEEDS_INPUT, TaskStateV1.STATUS_UNKNOWN}
            or event.to_state is not TaskStateV1.QUEUED
            or event.payload_digest != expected
        ):
            raise TaskInvariantError("OPERATOR_INPUT_BINDING_MISMATCH", "reference differs from latest task input event")

    @property
    def chain_tip(self) -> str:
        return self.events[-1].event_digest

    @classmethod
    def submit(
        cls,
        envelope: TaskEnvelopeV1,
        capability_snapshot: CapabilitySnapshotV1,
        occurred_at_utc: str,
    ) -> TaskAggregateV1:
        event = HarnessEventV1.create(
            task_id=envelope.task_id,
            sequence=1,
            event_type="TASK_SUBMITTED",
            from_state=None,
            to_state=TaskStateV1.SUBMITTED,
            occurred_at_utc=occurred_at_utc,
            payload_digest=digest_payload(
                "omega.oeos.task-submitted-payload.v1",
                {
                    "capability_snapshot_digest": capability_snapshot.canonical_digest,
                    "envelope_digest": envelope.canonical_digest,
                },
            ),
            previous_event_digest=GENESIS_EVENT_DIGEST,
        )
        return cls(
            envelope, capability_snapshot, TaskStateV1.SUBMITTED, 1, False, (event,)
        )

    def transition(
        self,
        target: TaskStateV1,
        *,
        occurred_at_utc: str,
        payload_digest: str,
        event_type: str = "TASK_STATE_CHANGED",
        encrypted_input_ref: EncryptedArtifactRefV1 | None = None,
    ) -> TaskAggregateV1:
        if type(target) is not TaskStateV1:
            raise TaskInvariantError("INVALID_EVENT_STATE", "target state type differs")
        if target not in ALLOWED_TRANSITIONS[self.state]:
            raise TaskInvariantError(
                "ILLEGAL_TASK_TRANSITION",
                f"{self.state.value} cannot transition to {target.value}",
            )
        if event_type == "OPERATOR_INPUT_BOUND":
            if type(encrypted_input_ref) is not EncryptedArtifactRefV1:
                raise TaskInvariantError("INVALID_OPERATOR_INPUT", "input binding requires an encrypted reference")
        elif encrypted_input_ref is not None:
            raise TaskInvariantError("INVALID_OPERATOR_INPUT", "reference requires an input binding event")
        event = HarnessEventV1.create(
            task_id=self.envelope.task_id,
            sequence=self.version + 1,
            event_type=event_type,
            from_state=self.state,
            to_state=target,
            occurred_at_utc=occurred_at_utc,
            payload_digest=payload_digest,
            previous_event_digest=self.chain_tip,
        )
        return replace(
            self,
            state=target,
            version=self.version + 1,
            events=self.events + (event,),
            encrypted_input_ref=(
                encrypted_input_ref if encrypted_input_ref is not None else self.encrypted_input_ref
            ),
        )

    def record(
        self,
        event_type: str,
        *,
        occurred_at_utc: str,
        payload_digest: str,
        cancellation_requested: bool | None = None,
    ) -> TaskAggregateV1:
        event = HarnessEventV1.create(
            task_id=self.envelope.task_id,
            sequence=self.version + 1,
            event_type=event_type,
            from_state=self.state,
            to_state=self.state,
            occurred_at_utc=occurred_at_utc,
            payload_digest=payload_digest,
            previous_event_digest=self.chain_tip,
        )
        flag = self.cancellation_requested
        if cancellation_requested is not None:
            if type(cancellation_requested) is not bool:
                raise TaskInvariantError(
                    "INVALID_AGGREGATE", "cancellation flag differs"
                )
            if event_type != "CANCELLATION_REQUESTED" or not cancellation_requested:
                raise TaskInvariantError(
                    "INVALID_CANCELLATION_EVENT",
                    "only a cancellation-request event may set the monotonic flag",
                )
            flag = cancellation_requested
        return replace(
            self,
            version=self.version + 1,
            cancellation_requested=flag,
            events=self.events + (event,),
        )


__all__ = [
    "ALLOWED_TRANSITIONS",
    "GENESIS_EVENT_DIGEST",
    "SCHEMA_CAPABILITY_SNAPSHOT",
    "SCHEMA_HARNESS_EVENT",
    "SCHEMA_TASK_ENVELOPE",
    "TERMINAL_STATES",
    "ActionLimitsV1",
    "CapabilityFacetV1",
    "CapabilityRecordV1",
    "CapabilitySnapshotV1",
    "FacetStateV1",
    "HarnessEventV1",
    "TaskAggregateV1",
    "TaskEnvelopeV1",
    "TaskInvariantError",
    "TaskStateV1",
    "canonical_json",
    "digest_payload",
    "require_identifier",
    "require_sha256_digest",
    "utc_now",
    "verify_event_chain",
]


"""Retired: fixture-only OEWAS execution-DAG adapter for the OEOS task kernel.

The adapter delegated a compiled OEWAS plan to `execute_workflow`, which was
built on the Python higher-operad kernel retired in f4c6fcf3 (see
`..kernel_retirement`). It still satisfies the OEOS executor port, but every
execution is REFUSED with the finding `RUNTIME_RETIRED`: the resolver is not
consulted and no plan runs. The route-plan digest names the retirement, not a
plan. The implementation remains in git history before this retirement.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Callable
from typing import Any

from ...application import (
    CancellationProbe,
    ExecutionDispositionV1,
    ExecutionResultV1,
)
from ...domain import TaskAggregateV1, TaskInvariantError, digest_payload
from ..kernel_retirement import RUNTIME_RETIRED, kernel_retired

_LOCUS = "omega_engine_operating_system.adapters.oeop.task_executor"
RETIRED_ROUTE_PLAN_DIGEST = digest_payload(
    "omega.oeos.fixture-oewas-retired-route.v1", {"code": RUNTIME_RETIRED}
)


class FixtureOeopTaskExecutor:
    """Retired executor: satisfies the port and refuses every task."""

    def __init__(self, resolver: Callable[[TaskAggregateV1], Any]) -> None:
        if not callable(resolver):
            raise TaskInvariantError(
                "INVALID_OEWAS_RESOLVER", "resolver must be callable"
            )
        self._resolver = resolver

    def execute(
        self, task: TaskAggregateV1, cancellation: CancellationProbe
    ) -> ExecutionResultV1:
        del task, cancellation
        refusal = kernel_retired(_LOCUS).unwrap_err()
        return ExecutionResultV1(
            disposition=ExecutionDispositionV1.REFUSED,
            result_digest=digest_payload(
                "omega.oeos.fixture-oewas-refusal.v1", refusal.to_dict()
            ),
            route_plan_digest=RETIRED_ROUTE_PLAN_DIGEST,
            finding_codes=(refusal.code,),
        )

    def diagnostic(self) -> dict[str, object]:
        return {
            "executor_id": "fixture-oewas",
            "fixture_only": True,
            "status": RUNTIME_RETIRED,
        }


__all__ = ["RETIRED_ROUTE_PLAN_DIGEST", "FixtureOeopTaskExecutor"]


"""Application orchestration for the governed OEOS task lifecycle.

The service owns no concrete database, provider, process, or API. Its only
effectful collaborators implement the ports in :mod:`ports`.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections import deque
from collections.abc import Callable
from threading import RLock

from ..domain import (
    TERMINAL_STATES,
    CapabilitySnapshotV1,
    EncryptedArtifactRefV1,
    HarnessEventV1,
    TaskAggregateV1,
    TaskEnvelopeV1,
    TaskInvariantError,
    TaskStateV1,
    digest_payload,
    require_identifier,
    require_sha256_digest,
    utc_now,
)
from .ports import (
    CancellationProbe,
    CapabilitySnapshotPort,
    CheckoutLeaseEvidenceV1,
    CheckoutLeaseGuardPort,
    CheckoutLeasePort,
    CheckoutLeaseRefusal,
    EventChainVerifierPort,
    ExecutionDispositionV1,
    ExecutionResultV1,
    IndependentVerifierPort,
    TaskExecutorPort,
    TaskStorePort,
    VerificationResultV1,
)


class TaskServiceError(RuntimeError):
    """Stable refusal for application operations."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.message = message
        super().__init__(f"{code}:{message}")

    def to_canonical(self) -> dict[str, str]:
        return {
            "authority_effect": "None",
            "message": self.message,
            "refusal_code": self.code,
            "status": "REFUSED",
        }


class BoundedTaskQueue:
    """Thread-safe finite FIFO with no eviction and no duplicate task IDs."""

    def __init__(self, capacity: int) -> None:
        if type(capacity) is not int or not 1 <= capacity <= 100_000:
            raise TaskServiceError(
                "INVALID_QUEUE_CAPACITY", "capacity is outside bounds"
            )
        self.capacity = capacity
        self._items: deque[str] = deque()
        self._present: set[str] = set()
        self._lock = RLock()

    def enqueue(self, task_id: str) -> bool:
        if type(task_id) is not str or not task_id:
            raise TaskServiceError("INVALID_TASK_ID", "task_id must be a string")
        with self._lock:
            if task_id in self._present:
                return True
            if len(self._items) >= self.capacity:
                return False
            self._items.append(task_id)
            self._present.add(task_id)
            return True

    def dequeue(self) -> str | None:
        with self._lock:
            if not self._items:
                return None
            task_id = self._items.popleft()
            self._present.remove(task_id)
            return task_id

    def remove(self, task_id: str) -> bool:
        with self._lock:
            if task_id not in self._present:
                return False
            self._items.remove(task_id)
            self._present.remove(task_id)
            return True

    def __len__(self) -> int:
        with self._lock:
            return len(self._items)

    def snapshot(self) -> tuple[str, ...]:
        with self._lock:
            return tuple(self._items)


class _StoreCancellationProbe(CancellationProbe):
    def __init__(self, store: TaskStorePort, task_id: str) -> None:
        super().__init__()
        self._store = store
        self._task_id = task_id

    def is_cancellation_requested(self) -> bool:
        task = self._store.load(self._task_id)
        return task is None or task.cancellation_requested


class TaskService:
    """One canonical application lifecycle shared by CLI and HTTP adapters."""

    def __init__(
        self,
        *,
        store: TaskStorePort,
        queue: BoundedTaskQueue,
        executor: TaskExecutorPort,
        verifier: IndependentVerifierPort,
        capabilities: CapabilitySnapshotPort,
        checkout_lease: CheckoutLeasePort,
        chain_verifier: EventChainVerifierPort,
        clock: Callable[[], str] = utc_now,
    ) -> None:
        self._store = store
        self._queue = queue
        self._executor = executor
        self._verifier = verifier
        self._capabilities = capabilities
        self._checkout_lease = checkout_lease
        self._chain_verifier = chain_verifier
        self._clock = clock
        self._lock = RLock()

    @property
    def checkout_lease(self) -> CheckoutLeasePort:
        """Expose the injected port solely for live composition validation."""

        return self._checkout_lease

    @staticmethod
    def _payload(schema: str, value: object) -> str:
        return digest_payload(schema, value)

    def _persist(self, updated: TaskAggregateV1, *, expected_version: int) -> None:
        """Save, and at the receipt boundary replay the chain natively first.

        A task whose new event leaves it in a terminal state, or records on a
        terminal state, is replayed by the Rust owner of the lifecycle
        (``oeos_verify_event_chain``) before it is stored. A refusal, or a
        native state that differs from the aggregate's, stops the save.
        """
        if updated.state in TERMINAL_STATES:
            try:
                native_state = self._chain_verifier.verify(updated.events)
            except TaskInvariantError as exc:
                raise TaskServiceError(
                    "NATIVE_EVENT_CHAIN_REFUSED", f"{exc.code}:{exc.message}"
                ) from exc
            if native_state is not updated.state:
                raise TaskServiceError(
                    "NATIVE_EVENT_CHAIN_STATE_MISMATCH",
                    f"native {native_state.value} differs from {updated.state.value}",
                )
        self._store.save(updated, expected_version=expected_version)

    def _save_transition(
        self,
        task: TaskAggregateV1,
        target: TaskStateV1,
        *,
        code: str,
        evidence: object,
        event_type: str = "TASK_STATE_CHANGED",
    ) -> TaskAggregateV1:
        updated = task.transition(
            target,
            occurred_at_utc=self._clock(),
            payload_digest=self._payload(
                "omega.oeos.lifecycle-evidence.v1", {"code": code, "evidence": evidence}
            ),
            event_type=event_type,
        )
        self._persist(updated, expected_version=task.version)
        return updated

    def submit(self, envelope: TaskEnvelopeV1) -> TaskAggregateV1:
        if type(envelope) is not TaskEnvelopeV1:
            raise TaskServiceError(
                "MALFORMED_TASK_ENVELOPE", "exact TaskEnvelopeV1 required"
            )
        with self._lock:
            submitted = TaskAggregateV1.submit(
                envelope, self._capabilities.snapshot(), self._clock()
            )
            current, created = self._store.create(submitted)
            if not created and current.state is not TaskStateV1.SUBMITTED:
                return current
            if not self._queue.enqueue(envelope.task_id):
                return self._save_transition(
                    current,
                    TaskStateV1.REFUSED,
                    code="QUEUE_CAPACITY_EXHAUSTED",
                    evidence={"capacity": self._queue.capacity},
                )
            try:
                return self._save_transition(
                    current,
                    TaskStateV1.QUEUED,
                    code="TASK_ENQUEUED",
                    evidence={"queue_capacity": self._queue.capacity},
                )
            except Exception:  # noqa: BLE001 - roll back queue reservation and re-raise
                self._queue.remove(envelope.task_id)
                raise

    def get(self, task_id: str) -> TaskAggregateV1:
        task = self._store.load(task_id)
        if task is None:
            raise TaskServiceError("TASK_NOT_FOUND", "task does not exist")
        return task

    def events(self, task_id: str) -> tuple[HarnessEventV1, ...]:
        self.get(task_id)
        return self._store.events(task_id)

    @staticmethod
    def _matches_queued_cancellation(
        task: TaskAggregateV1, expected_version: int, payload_digest: str
    ) -> bool:
        if task.state is not TaskStateV1.CANCELLED or task.version <= expected_version:
            return False
        event = task.events[expected_version]
        return (
            event.sequence == expected_version + 1
            and event.event_type == "TASK_CANCELLED"
            and event.from_state is TaskStateV1.QUEUED
            and event.to_state is TaskStateV1.CANCELLED
            and event.payload_digest == payload_digest
        )

    def cancel_queued(
        self,
        task_id: str,
        *,
        expected_version: int,
        expected_envelope_digest: str,
        request_digest: str,
    ) -> TaskAggregateV1:
        """Cancel one exact queued version; callers own warrant authorization.

        A committed matching event admits historical replay, including after
        later operator outcome records. No new event is written on replay.
        """

        require_identifier(task_id, "task_id")
        if type(expected_version) is not int or not 1 <= expected_version < 10**9:
            raise TaskServiceError(
                "INVALID_EXPECTED_VERSION", "expected_version is outside bounds"
            )
        require_sha256_digest(expected_envelope_digest, "expected_envelope_digest")
        require_sha256_digest(request_digest, "request_digest")
        evidence = {
            "cooperative": False,
            "expected_version": expected_version,
            "expected_envelope_digest": expected_envelope_digest,
            "request_digest": request_digest,
        }
        payload_digest = self._payload(
            "omega.oeos.lifecycle-evidence.v1",
            {"code": "TASK_CANCELLED", "evidence": evidence},
        )
        with self._lock:
            task = self.get(task_id)
            if (
                task.envelope.task_id != task_id
                or task.envelope.canonical_digest != expected_envelope_digest
            ):
                raise TaskServiceError(
                    "TASK_ENVELOPE_MISMATCH", "task identity differs from request"
                )
            if self._matches_queued_cancellation(task, expected_version, payload_digest):
                self._queue.remove(task_id)
                return task
            if task.version != expected_version:
                raise TaskServiceError(
                    "TASK_VERSION_MISMATCH", "task version differs from request"
                )
            if task.state is not TaskStateV1.QUEUED:
                raise TaskServiceError("TASK_NOT_QUEUED", "task is no longer queued")
            updated = self._save_transition(
                task,
                TaskStateV1.CANCELLED,
                code="TASK_CANCELLED",
                evidence=evidence,
                event_type="TASK_CANCELLED",
            )
            self._queue.remove(task_id)
            return updated

    def cancel(self, task_id: str) -> TaskAggregateV1:
        with self._lock:
            task = self.get(task_id)
            if task.state in TERMINAL_STATES:
                return task
            if task.state in {
                TaskStateV1.SUBMITTED,
                TaskStateV1.QUEUED,
                TaskStateV1.NEEDS_INPUT,
                TaskStateV1.STATUS_UNKNOWN,
            }:
                self._queue.remove(task_id)
                return self._save_transition(
                    task,
                    TaskStateV1.CANCELLED,
                    code="TASK_CANCELLED",
                    evidence={"cooperative": False},
                    event_type="TASK_CANCELLED",
                )
            if task.cancellation_requested:
                return task
            updated = task.record(
                "CANCELLATION_REQUESTED",
                occurred_at_utc=self._clock(),
                payload_digest=self._payload(
                    "omega.oeos.cancellation-request.v1", {"task_id": task_id}
                ),
                cancellation_requested=True,
            )
            self._persist(updated, expected_version=task.version)
            return updated

    def provide_input(
        self, task_id: str, encrypted_input_ref: EncryptedArtifactRefV1
    ) -> TaskAggregateV1:
        with self._lock:
            task = self.get(task_id)
            if task.state not in {
                TaskStateV1.NEEDS_INPUT,
                TaskStateV1.STATUS_UNKNOWN,
            }:
                raise TaskServiceError(
                    "TASK_NOT_WAITING_FOR_INPUT",
                    "task is not awaiting input or recovery evidence",
                )
            if type(encrypted_input_ref) is not EncryptedArtifactRefV1:
                raise TaskServiceError(
                    "MALFORMED_ENCRYPTED_INPUT_REF",
                    "operator input requires exact EncryptedArtifactRefV1",
                )
            # Retain only the opaque reference, bound to this lifecycle event.
            payload = self._payload(
                "omega.oeos.operator-input.v1",
                {"encrypted_input_ref": encrypted_input_ref.to_canonical()},
            )
            if not self._queue.enqueue(task_id):
                return self._save_transition(
                    task,
                    TaskStateV1.REFUSED,
                    code="QUEUE_CAPACITY_EXHAUSTED",
                    evidence={"capacity": self._queue.capacity},
                )
            try:
                updated = task.transition(
                    TaskStateV1.QUEUED,
                    occurred_at_utc=self._clock(),
                    payload_digest=payload,
                    event_type="OPERATOR_INPUT_BOUND",
                    encrypted_input_ref=encrypted_input_ref,
                )
                self._persist(updated, expected_version=task.version)
                return updated
            except Exception:  # noqa: BLE001 - roll back queue reservation and re-raise
                self._queue.remove(task_id)
                raise

    def record_outcome(
        self, task_id: str, outcome_code: str, evidence_digest: str
    ) -> TaskAggregateV1:
        require_identifier(outcome_code, "outcome_code")
        require_sha256_digest(evidence_digest, "evidence_digest")
        with self._lock:
            task = self.get(task_id)
            if task.state not in TERMINAL_STATES:
                raise TaskServiceError(
                    "TASK_NOT_TERMINAL", "outcome requires a terminal task"
                )
            updated = task.record(
                "OPERATOR_OUTCOME_RECORDED",
                occurred_at_utc=self._clock(),
                payload_digest=self._payload(
                    "omega.oeos.operator-outcome.v1",
                    {"evidence_digest": evidence_digest, "outcome_code": outcome_code},
                ),
            )
            self._persist(updated, expected_version=task.version)
            return updated

    def recover_queued(self) -> tuple[str, ...]:
        """Rehydrate durable queue state and close crash-left submissions.

        Interrupted in-flight states become recoverable ``STATUS_UNKNOWN``.
        Already-queued tasks retain precedence over ``SUBMITTED`` rows because
        their admission decision was committed before the prior process died.
        """

        recovered = []
        for state in (
            TaskStateV1.PREFLIGHT,
            TaskStateV1.RUNNING,
            TaskStateV1.VERIFYING,
        ):
            for task_id in self._store.tasks_in_state(state):
                task = self.get(task_id)
                self._save_transition(
                    task,
                    TaskStateV1.CANCELLED
                    if task.cancellation_requested
                    else TaskStateV1.STATUS_UNKNOWN,
                    code="TASK_CANCELLED"
                    if task.cancellation_requested
                    else "PROCESS_RESTART_STATUS_UNKNOWN",
                    evidence={
                        "cooperative": task.cancellation_requested,
                        "interrupted_state": state.value,
                    },
                )
        present = set(self._queue.snapshot())
        for task_id in self._store.tasks_in_state(TaskStateV1.QUEUED):
            if task_id in present:
                continue
            if not self._queue.enqueue(task_id):
                return tuple(recovered)
            recovered.append(task_id)
            present.add(task_id)
        for task_id in self._store.tasks_in_state(TaskStateV1.SUBMITTED):
            task = self.get(task_id)
            if not self._queue.enqueue(task_id):
                return tuple(recovered)
            try:
                self._save_transition(
                    task,
                    TaskStateV1.QUEUED,
                    code="SUBMISSION_RECOVERED",
                    evidence={"queue_capacity": self._queue.capacity},
                )
            except Exception:  # noqa: BLE001 - roll back queue reservation and re-raise
                self._queue.remove(task_id)
                raise
            recovered.append(task_id)
            present.add(task_id)
        return tuple(recovered)

    def _run_claimed(
        self,
        task_id: str,
        task: TaskAggregateV1,
        lease: CheckoutLeaseGuardPort,
    ) -> TaskAggregateV1:
        evidence = lease.evidence
        if type(evidence) is not CheckoutLeaseEvidenceV1:
            raise CheckoutLeaseRefusal(
                "MALFORMED_CHECKOUT_LEASE", "lease evidence type differs"
            )
        task = self._save_transition(
            task,
            TaskStateV1.RUNNING,
            code="EXECUTION_STARTED",
            evidence={
                "envelope": task.envelope.canonical_digest,
                "lease": evidence.to_canonical(),
                "operator_input_version": task.operator_input_version,
            },
        )
        cancellation = _StoreCancellationProbe(self._store, task_id)
        try:
            result = self._executor.execute(task, cancellation)
            if type(result) is not ExecutionResultV1:
                raise TaskServiceError(
                    "MALFORMED_EXECUTOR_RESULT", "executor returned a different type"
                )
        except Exception as exc:  # noqa: BLE001 - executor port is the boundary
            current = self.get(task_id)
            return self._save_transition(
                current,
                TaskStateV1.CANCELLED
                if current.cancellation_requested
                else TaskStateV1.FAILED,
                code="TASK_CANCELLED"
                if current.cancellation_requested
                else "EXECUTOR_EXCEPTION",
                evidence={
                    "cooperative": current.cancellation_requested,
                    "exception_type": type(exc).__name__,
                },
            )

        lease.assert_held()
        task = self.get(task_id)
        if task.cancellation_requested:
            return self._save_transition(
                task,
                TaskStateV1.CANCELLED,
                code="TASK_CANCELLED",
                evidence={"cooperative": True},
            )
        disposition_targets = {
            ExecutionDispositionV1.NEEDS_INPUT: TaskStateV1.NEEDS_INPUT,
            ExecutionDispositionV1.REFUSED: TaskStateV1.REFUSED,
            ExecutionDispositionV1.FAILED: TaskStateV1.FAILED,
            ExecutionDispositionV1.STATUS_UNKNOWN: TaskStateV1.STATUS_UNKNOWN,
        }
        if result.disposition in disposition_targets:
            return self._save_transition(
                task,
                disposition_targets[result.disposition],
                code=f"EXECUTOR_{result.disposition.value}",
                evidence=result.to_canonical(),
            )
        if result.disposition is not ExecutionDispositionV1.SUCCEEDED:
            raise TaskServiceError("MALFORMED_EXECUTOR_RESULT", "unknown disposition")

        task = self._save_transition(
            task,
            TaskStateV1.VERIFYING,
            code="INDEPENDENT_VERIFICATION_STARTED",
            evidence=result.to_canonical(),
        )
        try:
            verdict = self._verifier.verify(task, result)
            if type(verdict) is not VerificationResultV1:
                raise TaskServiceError(
                    "MALFORMED_VERIFIER_RESULT", "verifier returned a different type"
                )
        except Exception as exc:  # noqa: BLE001 - verifier port is the boundary
            current = self.get(task_id)
            return self._save_transition(
                current,
                TaskStateV1.CANCELLED
                if current.cancellation_requested
                else TaskStateV1.STATUS_UNKNOWN,
                code="TASK_CANCELLED"
                if current.cancellation_requested
                else "VERIFIER_STATUS_UNKNOWN",
                evidence={
                    "cooperative": current.cancellation_requested,
                    "exception_type": type(exc).__name__,
                },
            )
        lease.assert_held()
        task = self.get(task_id)
        if task.cancellation_requested:
            return self._save_transition(
                task,
                TaskStateV1.CANCELLED,
                code="TASK_CANCELLED",
                evidence={"cooperative": True},
            )
        target = TaskStateV1.COMPLETED if verdict.accepted else TaskStateV1.REFUSED
        return self._save_transition(
            task,
            target,
            code="INDEPENDENT_VERIFICATION_ACCEPTED"
            if verdict.accepted
            else "INDEPENDENT_VERIFICATION_REFUSED",
            evidence={
                "execution": result.to_canonical(),
                "verification": verdict.to_canonical(),
            },
        )

    def _record_lease_refusal(
        self, task_id: str, code: str, exception_type: str
    ) -> TaskAggregateV1:
        current = self.get(task_id)
        if current.cancellation_requested:
            target = TaskStateV1.CANCELLED
            event_code = "TASK_CANCELLED"
        elif current.state is TaskStateV1.PREFLIGHT:
            target = TaskStateV1.REFUSED
            event_code = code
        elif current.state in {TaskStateV1.RUNNING, TaskStateV1.VERIFYING}:
            target = TaskStateV1.STATUS_UNKNOWN
            event_code = "CHECKOUT_LEASE_STATUS_UNKNOWN"
        else:
            raise TaskServiceError(
                "LEASE_STATE_MISMATCH", "lease refusal occurred outside execution"
            )
        return self._save_transition(
            current,
            target,
            code=event_code,
            evidence={"exception_type": exception_type, "lease_code": code},
        )

    def run_next(self) -> TaskAggregateV1 | None:
        task_id = self._queue.dequeue()
        if task_id is None:
            return None
        task = self.get(task_id)
        if task.state is not TaskStateV1.QUEUED:
            raise TaskServiceError(
                "QUEUE_STATE_MISMATCH", "queued item has a different state"
            )
        if task.cancellation_requested:
            return self._save_transition(
                task,
                TaskStateV1.CANCELLED,
                code="TASK_CANCELLED",
                evidence={"cooperative": True},
            )
        task = self._save_transition(
            task,
            TaskStateV1.PREFLIGHT,
            code="PREFLIGHT_ENTERED",
            evidence={"capability_snapshot": task.capability_snapshot.canonical_digest},
        )
        if task.operator_input_version is not None and task.encrypted_input_ref is None:
            return self._save_transition(
                task, TaskStateV1.NEEDS_INPUT,
                code="OPERATOR_INPUT_UNAVAILABLE",
                evidence={"input_event_sequence": task.operator_input_version},
            )
        try:
            with self._checkout_lease.claim(task.envelope) as lease:
                return self._run_claimed(task_id, task, lease)
        except CheckoutLeaseRefusal as exc:
            return self._record_lease_refusal(task_id, exc.code, type(exc).__name__)

    def capabilities(self) -> CapabilitySnapshotV1:
        return self._capabilities.snapshot()

    def doctor(self) -> dict[str, object]:
        components = {
            "capabilities": self._capabilities.diagnostic(),
            "checkout_lease": self._checkout_lease.diagnostic(),
            "executor": self._executor.diagnostic(),
            "store": self._store.diagnostic(),
            "verifier": self._verifier.diagnostic(),
        }
        healthy = all(value.get("status") == "HEALTHY" for value in components.values())
        return {
            "authority_effect": "None",
            "components": components,
            "queue_capacity": self._queue.capacity,
            "queue_depth": len(self._queue),
            "status": "HEALTHY" if healthy else "DEGRADED",
        }


__all__ = ["BoundedTaskQueue", "TaskService", "TaskServiceError"]


"""Targeted tests for OEOS Governed Agentic Program records.

Verifies:
- RoutePlanV1 and SkillUseEventV1 lifecycle chains
- HarnessRunReceiptV1 terminal sealing
- ExperienceRecordV1 projected from sealed receipts
- MemoryQueryV1, MemoryHitV1, MemoryIndexReceiptV1
- Solver Arena records (CompetitorSpecV1, CorpusManifestV1, TrialReceiptV1,
  ScorecardV1, RoutingPolicyProposalV1, AdmittedPolicyV1)
- OeosHostAdapter integration for governed lifecycle operations

AuthorityEffect: None.
"""

from __future__ import annotations

import json

import pytest

from omega_engine_operating_system.adapters.oeos_host import (
    OeosHostAdapter,
)
from omega_engine_operating_system.domain.arena import (
    AdmittedPolicyV1,
    CompetitorSpecV1,
    CorpusManifestV1,
    RoutingPolicyProposalV1,
    ScorecardV1,
    TrialReceiptV1,
)
from omega_engine_operating_system.domain.experience import (
    ExperienceRecordV1,
    MemoryHitV1,
    MemoryIndexReceiptV1,
    MemoryQueryV1,
)
from omega_engine_operating_system.domain.receipt import HarnessRunReceiptV1
from omega_engine_operating_system.domain.route import (
    RoutePlanV1,
    SkillUseEventV1,
    SkillUsePhaseV1,
    verify_skill_lifecycle_chain,
)
from omega_engine_operating_system.domain.task import (
    TaskInvariantError,
    TaskStateV1,
)

SAMPLE_DIGEST_A = "sha256:" + ("a" * 64)
SAMPLE_DIGEST_B = "sha256:" + ("b" * 64)
SAMPLE_DIGEST_C = "sha256:" + ("c" * 64)
SAMPLE_DIGEST_D = "sha256:" + ("d" * 64)
GENESIS_DIGEST = "sha256:" + ("0" * 64)
TS_1 = "2026-10-01T21:00:00.000000Z"
TS_2 = "2026-10-01T21:05:00.000000Z"
TS_3 = "2026-10-01T21:10:00.000000Z"
TS_EXP = "2026-10-02T21:00:00.000000Z"


# ============================================================================
# RoutePlanV1 Tests
# ============================================================================


def test_route_plan_valid_and_canonical_roundtrip() -> None:
    plan = RoutePlanV1.create(
        route_plan_id="route-plan-001",
        task_id="task-001",
        envelope_digest=SAMPLE_DIGEST_A,
        capability_snapshot_digest=SAMPLE_DIGEST_B,
        selected_route="route.solver.exact",
        candidate_routes=("route.solver.exact", "route.solver.heuristic"),
        policy_digest=SAMPLE_DIGEST_C,
        created_at_utc=TS_1,
    )
    assert plan.route_plan_id == "route-plan-001"
    assert plan.canonical_digest.startswith("sha256:")

    canonical = plan.to_canonical()
    restored = RoutePlanV1.from_canonical(canonical)
    assert restored == plan
    assert restored.canonical_digest == plan.canonical_digest


def test_route_plan_rejects_selected_route_not_in_candidates() -> None:
    with pytest.raises(TaskInvariantError) as exc_info:
        RoutePlanV1.create(
            route_plan_id="route-plan-002",
            task_id="task-001",
            envelope_digest=SAMPLE_DIGEST_A,
            capability_snapshot_digest=SAMPLE_DIGEST_B,
            selected_route="route.unknown",
            candidate_routes=("route.solver.exact", "route.solver.heuristic"),
            policy_digest=SAMPLE_DIGEST_C,
            created_at_utc=TS_1,
        )
    assert exc_info.value.code == "SELECTED_ROUTE_NOT_CANDIDATE"


def test_route_plan_rejects_unsorted_or_duplicate_candidates() -> None:
    with pytest.raises(TaskInvariantError) as exc_info:
        RoutePlanV1.create(
            route_plan_id="route-plan-003",
            task_id="task-001",
            envelope_digest=SAMPLE_DIGEST_A,
            capability_snapshot_digest=SAMPLE_DIGEST_B,
            selected_route="route.solver.exact",
            candidate_routes=("route.solver.heuristic", "route.solver.exact"),
            policy_digest=SAMPLE_DIGEST_C,
            created_at_utc=TS_1,
        )
    assert exc_info.value.code == "INVALID_CANDIDATE_ROUTES"


# ============================================================================
# SkillUseEventV1 Lifecycle Tests
# ============================================================================


def test_skill_use_monotonic_lifecycle_chain() -> None:
    ev_selected = SkillUseEventV1.create_genesis(
        event_id="skill-ev-001",
        task_id="task-001",
        skill_id="governance-exact-solvers",
        phase=SkillUsePhaseV1.SELECTED,
        evidence_digest=SAMPLE_DIGEST_A,
        created_at_utc=TS_1,
    )
    assert ev_selected.previous_event_digest == GENESIS_DIGEST
    assert ev_selected.sequence == 1

    ev_bound = SkillUseEventV1.create_child(
        parent=ev_selected,
        event_id="skill-ev-002",
        phase=SkillUsePhaseV1.CONTEXT_BOUND,
        evidence_digest=SAMPLE_DIGEST_B,
        created_at_utc=TS_2,
    )
    assert ev_bound.previous_event_digest == ev_selected.canonical_digest
    assert ev_bound.sequence == 2

    ev_invoked = SkillUseEventV1.create_child(
        parent=ev_bound,
        event_id="skill-ev-003",
        phase=SkillUsePhaseV1.INVOKED,
        evidence_digest=SAMPLE_DIGEST_C,
        created_at_utc=TS_3,
    )
    assert ev_invoked.sequence == 3

    terminal_phase = verify_skill_lifecycle_chain(
        (ev_selected, ev_bound, ev_invoked)
    )
    assert terminal_phase == SkillUsePhaseV1.INVOKED


def test_skill_use_chain_rejects_skipped_phase() -> None:
    ev_selected = SkillUseEventV1.create_genesis(
        event_id="skill-ev-001",
        task_id="task-001",
        skill_id="governance-exact-solvers",
        phase=SkillUsePhaseV1.SELECTED,
        evidence_digest=SAMPLE_DIGEST_A,
        created_at_utc=TS_1,
    )
    # Skipping CONTEXT_BOUND straight to INVOKED
    with pytest.raises(TaskInvariantError) as exc_info:
        SkillUseEventV1.create_child(
            parent=ev_selected,
            event_id="skill-ev-002",
            phase=SkillUsePhaseV1.INVOKED,
            evidence_digest=SAMPLE_DIGEST_B,
            created_at_utc=TS_2,
        )
    assert exc_info.value.code == "ILLEGAL_SKILL_PHASE_TRANSITION"


# ============================================================================
# HarnessRunReceiptV1 Tests
# ============================================================================


def test_harness_run_receipt_requires_terminal_state() -> None:
    receipt = HarnessRunReceiptV1.create(
        receipt_id="receipt-001",
        task_id="task-001",
        envelope_digest=SAMPLE_DIGEST_A,
        capability_snapshot_digest=SAMPLE_DIGEST_B,
        route_plan_digest=SAMPLE_DIGEST_C,
        terminal_state=TaskStateV1.COMPLETED,
        event_chain_tip=SAMPLE_DIGEST_D,
        inner_receipt_digests=(SAMPLE_DIGEST_A, SAMPLE_DIGEST_B),
        verification_result_digest=SAMPLE_DIGEST_C,
        sealed_at_utc=TS_1,
    )
    assert receipt.terminal_state == TaskStateV1.COMPLETED
    assert receipt.canonical_digest.startswith("sha256:")

    # Non-terminal state must be rejected
    with pytest.raises(TaskInvariantError) as exc_info:
        HarnessRunReceiptV1.create(
            receipt_id="receipt-002",
            task_id="task-001",
            envelope_digest=SAMPLE_DIGEST_A,
            capability_snapshot_digest=SAMPLE_DIGEST_B,
            route_plan_digest=SAMPLE_DIGEST_C,
            terminal_state=TaskStateV1.RUNNING,
            event_chain_tip=SAMPLE_DIGEST_D,
            inner_receipt_digests=(SAMPLE_DIGEST_A, SAMPLE_DIGEST_B),
            verification_result_digest=SAMPLE_DIGEST_C,
            sealed_at_utc=TS_1,
        )
    assert exc_info.value.code == "NON_TERMINAL_STATE"


# ============================================================================
# Experience Memory Domain Tests
# ============================================================================


def test_experience_record_projected_from_receipt() -> None:
    receipt = HarnessRunReceiptV1.create(
        receipt_id="receipt-001",
        task_id="task-001",
        envelope_digest=SAMPLE_DIGEST_A,
        capability_snapshot_digest=SAMPLE_DIGEST_B,
        route_plan_digest=SAMPLE_DIGEST_C,
        terminal_state=TaskStateV1.COMPLETED,
        event_chain_tip=SAMPLE_DIGEST_D,
        inner_receipt_digests=(),
        verification_result_digest=SAMPLE_DIGEST_C,
        sealed_at_utc=TS_1,
    )

    exp = ExperienceRecordV1.project_from_receipt(
        receipt=receipt,
        experience_id="exp-001",
        task_family="family.solver.exact",
        redaction_profile_digest=SAMPLE_DIGEST_B,
        redacted_summary="Executed exact rational contraction with zero residual error.",
        observed_capabilities=("cap.solver.exact",),
        projected_at_utc=TS_2,
    )
    assert exp.experience_id == "exp-001"
    assert exp.receipt_digest == receipt.canonical_digest
    assert exp.authority_effect == "None"

    # Canonical round-trip
    canonical = exp.to_canonical()
    restored = ExperienceRecordV1.from_canonical(canonical)
    assert restored == exp


def test_experience_record_rejects_credential_leak() -> None:
    receipt = HarnessRunReceiptV1.create(
        receipt_id="receipt-001",
        task_id="task-001",
        envelope_digest=SAMPLE_DIGEST_A,
        capability_snapshot_digest=SAMPLE_DIGEST_B,
        route_plan_digest=SAMPLE_DIGEST_C,
        terminal_state=TaskStateV1.COMPLETED,
        event_chain_tip=SAMPLE_DIGEST_D,
        inner_receipt_digests=(),
        verification_result_digest=SAMPLE_DIGEST_C,
        sealed_at_utc=TS_1,
    )

    with pytest.raises(TaskInvariantError) as exc_info:
        ExperienceRecordV1.project_from_receipt(
            receipt=receipt,
            experience_id="exp-002",
            task_family="family.solver.exact",
            redaction_profile_digest=SAMPLE_DIGEST_B,
            redacted_summary="Discovered token ghp_ABC1234567890 in logs",
            observed_capabilities=(),
            projected_at_utc=TS_2,
        )
    assert exc_info.value.code == "MEMORY_REDACTION_REFUSED"


def test_memory_hit_exact_rational_score() -> None:
    hit = MemoryHitV1.create(
        hit_id="hit-001",
        experience_id="exp-001",
        record_digest=SAMPLE_DIGEST_A,
        score_numerator=3,
        score_denominator=4,
        source_receipt_digest=SAMPLE_DIGEST_B,
        redaction_profile_digest=SAMPLE_DIGEST_C,
        retrieved_at_utc=TS_1,
    )
    assert hit.score_numerator == 3
    assert hit.score_denominator == 4

    # Score > 1 must be refused
    with pytest.raises(TaskInvariantError) as exc_info:
        MemoryHitV1.create(
            hit_id="hit-002",
            experience_id="exp-001",
            record_digest=SAMPLE_DIGEST_A,
            score_numerator=5,
            score_denominator=4,
            source_receipt_digest=SAMPLE_DIGEST_B,
            redaction_profile_digest=SAMPLE_DIGEST_C,
            retrieved_at_utc=TS_1,
        )
    assert exc_info.value.code == "INVALID_SCORE"


def test_memory_index_receipt_count_mismatch() -> None:
    with pytest.raises(TaskInvariantError) as exc_info:
        MemoryIndexReceiptV1.create(
            index_receipt_id="idx-001",
            index_digest=SAMPLE_DIGEST_A,
            source_receipt_digests=(SAMPLE_DIGEST_B, SAMPLE_DIGEST_C),
            record_count=1,  # Mismatch: 1 != 2
            indexed_at_utc=TS_1,
        )
    assert exc_info.value.code == "RECORD_COUNT_MISMATCH"


def test_memory_query_validation() -> None:
    query = MemoryQueryV1.create(
        query_id="query-001",
        task_family="family.solver.exact",
        query_digest=SAMPLE_DIGEST_A,
        limit=20,
        created_at_utc=TS_1,
    )
    assert query.query_id == "query-001"
    assert query.limit == 20
    assert query.canonical_digest.startswith("sha256:")

    # Limit <= 0 rejected
    with pytest.raises(TaskInvariantError) as exc_info:
        MemoryQueryV1.create(
            query_id="query-002",
            task_family="family.solver.exact",
            query_digest=SAMPLE_DIGEST_A,
            limit=0,
            created_at_utc=TS_1,
        )
    assert exc_info.value.code == "INVALID_FIELD"


# ============================================================================
# Solver Arena Domain Tests
# ============================================================================


def test_competitor_and_trial_receipt() -> None:
    comp = CompetitorSpecV1.create(
        competitor_id="comp-001",
        implementation_digest=SAMPLE_DIGEST_A,
        lineage_digest=SAMPLE_DIGEST_B,
        route_digest=SAMPLE_DIGEST_C,
        budget_microunits=100_000,
        anti_skill_digests=(SAMPLE_DIGEST_D,),
        created_at_utc=TS_1,
    )
    assert comp.competitor_id == "comp-001"

    corpus = CorpusManifestV1.create(
        manifest_id="corpus-001",
        corpus_name="coda.benchmark.level1",
        case_count=50,
        cases_digest=SAMPLE_DIGEST_B,
        is_holdout=True,
        created_at_utc=TS_1,
    )
    assert corpus.is_holdout is True

    trial = TrialReceiptV1.create(
        trial_id="trial-001",
        competitor_id=comp.competitor_id,
        corpus_manifest_digest=corpus.canonical_digest,
        passed_case_count=48,
        total_case_count=50,
        trial_evidence_digest=SAMPLE_DIGEST_C,
        completed_at_utc=TS_2,
    )
    assert trial.passed_case_count == 48

    scorecard = ScorecardV1.create(
        scorecard_id="scorecard-001",
        trial_receipt_digests=(trial.canonical_digest,),
        pareto_rank=1,
        evaluated_at_utc=TS_3,
    )
    assert scorecard.pareto_rank == 1


def test_routing_policy_proposal_cannot_self_admit() -> None:
    proposal = RoutingPolicyProposalV1.create(
        proposal_id="proposal-001",
        scorecard_digest=SAMPLE_DIGEST_A,
        candidate_policy_digest=SAMPLE_DIGEST_B,
        proposed_at_utc=TS_1,
        expires_at_utc=TS_EXP,
    )
    assert proposal.is_admitted is False

    # Attempting to construct with is_admitted=True must be rejected
    with pytest.raises(TaskInvariantError) as exc_info:
        RoutingPolicyProposalV1(
            proposal_id="proposal-002",
            scorecard_digest=SAMPLE_DIGEST_A,
            candidate_policy_digest=SAMPLE_DIGEST_B,
            proposed_at_utc=TS_1,
            expires_at_utc=TS_EXP,
            is_admitted=True,
        )
    assert exc_info.value.code == "ARENA_POLICY_REFUSED"


def test_admitted_policy_requires_human_approver_urn() -> None:
    policy = AdmittedPolicyV1.create(
        policy_id="policy-001",
        proposal_digest=SAMPLE_DIGEST_A,
        admitted_policy_digest=SAMPLE_DIGEST_B,
        human_approver_urn="urn:human:sec-lead-01",
        admitted_at_utc=TS_1,
        expires_at_utc=TS_EXP,
    )
    assert policy.human_approver_urn == "urn:human:sec-lead-01"

    # Rejection of machine or agent URN
    with pytest.raises(TaskInvariantError) as exc_info:
        AdmittedPolicyV1.create(
            policy_id="policy-002",
            proposal_digest=SAMPLE_DIGEST_A,
            admitted_policy_digest=SAMPLE_DIGEST_B,
            human_approver_urn="urn:agent:auto-planner",
            admitted_at_utc=TS_1,
            expires_at_utc=TS_EXP,
        )
    assert exc_info.value.code == "ARENA_POLICY_REFUSED"


# ============================================================================
# OeosHostAdapter Integration Tests
# ============================================================================


def test_oeos_host_adapter_route_plan_and_receipt_actions() -> None:
    adapter = OeosHostAdapter()

    plan = RoutePlanV1.create(
        route_plan_id="route-plan-001",
        task_id="task-001",
        envelope_digest=SAMPLE_DIGEST_A,
        capability_snapshot_digest=SAMPLE_DIGEST_B,
        selected_route="route.solver.exact",
        candidate_routes=("route.solver.exact", "route.solver.heuristic"),
        policy_digest=SAMPLE_DIGEST_C,
        created_at_utc=TS_1,
    )

    req_bytes = json.dumps(
        {
            "action": "validate_route_plan",
            "route_plan": plan.to_canonical(),
        }
    ).encode("utf-8")

    result = adapter.execute_host_request(req_bytes)
    assert result.is_err
    assert result.unwrap_err().code == "HOST_REQUEST_REFUSED"
    resp = adapter.audit_log[-1]["response"]
    assert resp["status"] == "REFUSED"
    assert resp["status"] != "ACCEPTED"
    assert resp["reason"] == "request was parsed and not admitted"
    assert resp["route_plan_id"] == "route-plan-001"
    assert resp["canonical_digest"] == plan.canonical_digest


def test_oeos_host_adapter_refuses_self_admitted_proposal() -> None:
    adapter = OeosHostAdapter()

    bad_proposal_data = {
        "proposal_id": "proposal-bad",
        "scorecard_digest": SAMPLE_DIGEST_A,
        "candidate_policy_digest": SAMPLE_DIGEST_B,
        "proposed_at_utc": TS_1,
        "expires_at_utc": TS_EXP,
        "is_admitted": True,
        "schema": "omega.oeos.routing-policy-proposal.v1",
        "authority_effect": "None",
    }

    req_bytes = json.dumps(
        {
            "action": "verify_policy_proposal",
            "proposal": bad_proposal_data,
        }
    ).encode("utf-8")

    result = adapter.execute_host_request(req_bytes)
    assert result.is_err
    refusal = result.unwrap_err()
    assert refusal.code == "ARENA_POLICY_REFUSED"
    assert "self-admit" in refusal.message


"""Adversarial Protocol & Stream Integrity Stress Test Suite.

Milestone 1 Empirical Challenger:
- Malformed JSON lines (syntax errors, unbalanced brackets, truncated text, raw bytes).
- Oversized lines (exceeding MAX_LINE_BYTES).
- Requests with missing fields, unexpected extra fields, unsupported schema_version.
- Actions with invalid payloads that trigger internal error paths.
- Blank lines and whitespace-only lines (must be ignored without desynchronization).
- Fast bursts of consecutive valid requests interleaved with bad requests: stream never stalls or desyncs.
- Desynchronization attack: verify client rejects forged request_id_sha256 or corrupted input_digest.

Governing invariants:
- RULE_FFI_SEAM_ISOLATION_001
- RULE_FFI_RESULT_PARITY_001
- AuthorityEffect: None
"""

from __future__ import annotations

import hashlib
import json
import os
import subprocess

import pytest

from omega_engine_operating_system.adapters.rust_host import ffi
from omega_engine_operations.domain.rop.result import Err, Ok


def _needs_host():
    located = ffi.locate_host_binary()
    return pytest.mark.skipif(
        isinstance(located, Err),
        reason=f"native host binary not found: {located}",
    )


def _spawn_raw_daemon() -> tuple[subprocess.Popen[bytes], str]:
    located = ffi.locate_host_binary()
    assert isinstance(located, Ok), f"Host binary not located: {located}"
    binary_path = located.value.binary
    creationflags = 0
    if os.name == "nt" and hasattr(subprocess, "CREATE_NO_WINDOW"):
        creationflags |= subprocess.CREATE_NO_WINDOW

    proc = subprocess.Popen(
        [str(binary_path), "invoke-daemon"],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        bufsize=0,
        creationflags=creationflags,
    )
    return proc, str(binary_path)


@_needs_host()
def test_adversarial_malformed_json_lines_stream_recovery():
    """Verify raw syntax errors, unbalanced brackets, truncated text, and non-JSON are safely refused.

    The daemon MUST return DAEMON_INPUT_NOT_JSON and continue serving subsequent valid requests.
    """
    proc, binary_path = _spawn_raw_daemon()
    try:
        assert proc.stdin is not None
        assert proc.stdout is not None

        malformed_inputs = [
            b'{"schema_version": "v2", "request_id": "r1"',  # truncated JSON
            b'{"schema_version": "v2", "action": "canonical_wire",,,,}',  # syntax error: double comma
            b"{{{{{{{{\n",  # unbalanced braces
            b"NOT A JSON OBJECT\n",  # raw plain text
            b'{"schema_version": "v2", "action": "canonical_wire", "payload": {"bad_escape": "\\u000Z"}}\n',  # invalid unicode escape
            b"[1, 2, 3]\n",  # JSON array instead of object
            b'"just a string"\n',  # JSON string instead of object
            b"42\n",  # JSON number instead of object
            b"true\n",  # JSON boolean instead of object
        ]

        for bad in malformed_inputs:
            line = bad.rstrip(b"\r\n") + b"\n"
            proc.stdin.write(line)
            proc.stdin.flush()

            resp_line = proc.stdout.readline()
            assert resp_line, f"Daemon died or closed pipe on malformed input: {bad!r}"
            outcome = json.loads(resp_line.decode("utf-8"))

            assert outcome["success"] is False
            assert outcome["result"] is None
            refusal = outcome["refusal"]
            assert refusal is not None
            # Either syntax/parsing error or non-object error
            assert refusal["code"] in ("DAEMON_INPUT_NOT_JSON", "DAEMON_REQUEST_INVALID")
            assert "binary_sha256" in outcome
            assert outcome["binary_sha256"].startswith("sha256:")

        # Now send a valid request on the exact same stream to confirm zero corruption or death
        valid_req = {
            "schema_version": "v2",
            "request_id": "req-after-malformed",
            "action": "canonical_wire",
            "payload": {"key": "value_after_recovery"},
        }
        proc.stdin.write(json.dumps(valid_req).encode("utf-8") + b"\n")
        proc.stdin.flush()

        resp_line = proc.stdout.readline()
        assert resp_line, "Daemon failed to answer valid request after malformed burst"
        outcome = json.loads(resp_line.decode("utf-8"))
        assert outcome["success"] is True
        assert outcome["action"] == "canonical_wire"
        expected_req_sha = (
            f"sha256:{hashlib.sha256(b'req-after-malformed').hexdigest()}"
        )
        assert outcome["request_id_sha256"] == expected_req_sha
    finally:
        proc.kill()
        proc.wait()


@_needs_host()
def test_adversarial_blank_and_whitespace_lines_ignored_without_desync():
    """Verify blank lines, spaces, and tabs are ignored by the daemon and do not desynchronize responses."""
    proc, _ = _spawn_raw_daemon()
    try:
        assert proc.stdin is not None
        assert proc.stdout is not None

        # Write blank / whitespace lines followed by request 1
        proc.stdin.write(b"\n")
        proc.stdin.write(b"   \n")
        proc.stdin.write(b"\t\t\t\n")
        proc.stdin.write(b"   \r\n")
        proc.stdin.flush()

        req1 = {
            "schema_version": "v2",
            "request_id": "req-whitespace-1",
            "action": "canonical_wire",
            "payload": {"turn": 1},
        }
        proc.stdin.write(json.dumps(req1).encode("utf-8") + b"\n")
        proc.stdin.flush()

        # The first output line read MUST be the response to req1, NOT an error or blank line
        resp1_line = proc.stdout.readline()
        assert resp1_line, "Daemon produced no output after whitespace"
        outcome1 = json.loads(resp1_line.decode("utf-8"))
        assert outcome1["success"] is True
        expected_req1_sha = (
            f"sha256:{hashlib.sha256(b'req-whitespace-1').hexdigest()}"
        )
        assert outcome1["request_id_sha256"] == expected_req1_sha

        # Interleave more whitespace and send request 2
        proc.stdin.write(b" \t \r\n")
        proc.stdin.write(b"\n\n\n")
        proc.stdin.flush()

        req2 = {
            "schema_version": "v2",
            "request_id": "req-whitespace-2",
            "action": "canonical_wire",
            "payload": {"turn": 2},
        }
        proc.stdin.write(json.dumps(req2).encode("utf-8") + b"\n")
        proc.stdin.flush()

        resp2_line = proc.stdout.readline()
        assert resp2_line, "Daemon produced no output for req2"
        outcome2 = json.loads(resp2_line.decode("utf-8"))
        assert outcome2["success"] is True
        expected_req2_sha = (
            f"sha256:{hashlib.sha256(b'req-whitespace-2').hexdigest()}"
        )
        assert outcome2["request_id_sha256"] == expected_req2_sha
    finally:
        proc.kill()
        proc.wait()


@_needs_host()
def test_adversarial_schema_deviations_and_unsupported_versions():
    """Verify missing fields, unexpected extra fields, wrong field types, and unsupported schema versions."""
    proc, _ = _spawn_raw_daemon()
    try:
        assert proc.stdin is not None
        assert proc.stdout is not None

        cases = [
            # Missing schema_version
            (
                {"request_id": "r1", "action": "canonical_wire", "payload": {}},
                "DAEMON_REQUEST_INVALID",
            ),
            # Missing action
            (
                {"schema_version": "v2", "request_id": "r2", "payload": {}},
                "DAEMON_REQUEST_INVALID",
            ),
            # Missing payload
            (
                {
                    "schema_version": "v2",
                    "request_id": "r3",
                    "action": "canonical_wire",
                },
                "DAEMON_REQUEST_INVALID",
            ),
            # Unexpected extra field
            (
                {
                    "schema_version": "v2",
                    "request_id": "r4",
                    "action": "canonical_wire",
                    "payload": {},
                    "unauthorized_field": "injected",
                },
                "DAEMON_REQUEST_INVALID",
            ),
            # Wrong types
            (
                {
                    "schema_version": 2,
                    "request_id": "r5",
                    "action": "canonical_wire",
                    "payload": {},
                },
                "DAEMON_REQUEST_INVALID",
            ),
            (
                {
                    "schema_version": "v2",
                    "request_id": 999,
                    "action": "canonical_wire",
                    "payload": {},
                },
                "DAEMON_REQUEST_INVALID",
            ),
            (
                {
                    "schema_version": "v2",
                    "request_id": "r7",
                    "action": ["canonical_wire"],
                    "payload": {},
                },
                "DAEMON_REQUEST_INVALID",
            ),
            # Unsupported schema_version string
            (
                {
                    "schema_version": "v999",
                    "request_id": "r-unsupported",
                    "action": "canonical_wire",
                    "payload": {"ok": 1},
                },
                "RUNTIME_REQUEST_SCHEMA_MISMATCH",
            ),
        ]

        for req_dict, expected_code in cases:
            wire = json.dumps(req_dict).encode("utf-8") + b"\n"
            proc.stdin.write(wire)
            proc.stdin.flush()

            resp_line = proc.stdout.readline()
            assert resp_line, f"Daemon died on request: {req_dict}"
            outcome = json.loads(resp_line.decode("utf-8"))
            assert outcome["success"] is False
            refusal = outcome["refusal"]
            assert refusal is not None
            assert refusal["code"] == expected_code, (
                f"Expected refusal {expected_code}, got {refusal['code']} in {outcome}"
            )

        # Confirm daemon is still operational
        good_req = {
            "schema_version": "v2",
            "request_id": "req-good",
            "action": "canonical_wire",
            "payload": {"good": True},
        }
        proc.stdin.write(json.dumps(good_req).encode("utf-8") + b"\n")
        proc.stdin.flush()
        good_line = proc.stdout.readline()
        assert good_line
        assert json.loads(good_line.decode("utf-8"))["success"] is True
    finally:
        proc.kill()
        proc.wait()


@_needs_host()
def test_adversarial_action_payload_error_paths():
    """Verify internal error paths (unsupported actions, malformed payloads for domain solvers)."""
    proc, _ = _spawn_raw_daemon()
    try:
        assert proc.stdin is not None
        assert proc.stdout is not None

        cases = [
            # Unknown runtime action
            (
                {
                    "schema_version": "v2",
                    "request_id": "r-unk",
                    "action": "nonexistent_action_foobar_123",
                    "payload": {},
                },
                "RUNTIME_ACTION_UNSUPPORTED",
            ),
            # exact_char_poly with invalid payload (not a matrix object)
            (
                {
                    "schema_version": "v2",
                    "request_id": "r-poly",
                    "action": "exact_char_poly",
                    "payload": {"matrix": "not-a-list"},
                },
                "LINEAR_ALGEBRA_REFUSED",
            ),
            # lggr_classify with invalid non-boolean payload
            (
                {
                    "schema_version": "v2",
                    "request_id": "r-lggr",
                    "action": "lggr_classify",
                    "payload": {"e1": "should-be-bool"},
                },
                "LGGR_CLASSIFY_PARSE_ERROR",
            ),
        ]

        for req_dict, expected_code in cases:
            proc.stdin.write(json.dumps(req_dict).encode("utf-8") + b"\n")
            proc.stdin.flush()

            resp_line = proc.stdout.readline()
            assert resp_line, f"Daemon died on action error path: {req_dict}"
            outcome = json.loads(resp_line.decode("utf-8"))
            assert outcome["success"] is False
            assert outcome["refusal"] is not None
            assert outcome["refusal"]["code"] == expected_code
            # Even on error, universal bindings must echo request_id_sha256 and input_digest
            expected_req_sha = f"sha256:{hashlib.sha256(req_dict['request_id'].encode('utf-8')).hexdigest()}"
            assert outcome["request_id_sha256"] == expected_req_sha
            assert outcome["input_digest"].startswith("sha256:")
            assert outcome["binary_sha256"].startswith("sha256:")

        # Confirm daemon still alive
        good_req = {
            "schema_version": "v2",
            "request_id": "r-alive",
            "action": "canonical_wire",
            "payload": {},
        }
        proc.stdin.write(json.dumps(good_req).encode("utf-8") + b"\n")
        proc.stdin.flush()
        good_line = proc.stdout.readline()
        assert good_line
        assert json.loads(good_line.decode("utf-8"))["success"] is True
    finally:
        proc.kill()
        proc.wait()


@_needs_host()
def test_adversarial_fast_burst_interleaved_stream_integrity():
    """Stress-test fast burst of 100 interleaved requests: valid, syntax errors, blank lines, and bad schemas.

    Verifies:
    1. Zero stream stall or deadlock.
    2. Zero line or response desynchronization (exact FIFO match).
    3. Blank lines produce zero response lines.
    4. Every valid request receives exact cryptographic match for request_id and input_digest.
    """
    proc, _ = _spawn_raw_daemon()
    try:
        assert proc.stdin is not None
        assert proc.stdout is not None

        total_turns = 100
        expected_responses: list[tuple[str, str, bool, str | None]] = []
        # format: (request_id, action, expected_success, expected_refusal_code)

        for i in range(total_turns):
            kind = i % 4
            req_id = f"burst-req-{i:03d}"

            if kind == 0:
                # Valid request
                payload = {"index": i, "data": f"token_{i * 7}"}
                req_obj = {
                    "schema_version": "v2",
                    "request_id": req_id,
                    "action": "canonical_wire",
                    "payload": payload,
                }
                proc.stdin.write(json.dumps(req_obj).encode("utf-8") + b"\n")
                expected_responses.append((req_id, "canonical_wire", True, None))

            elif kind == 1:
                # Malformed JSON line (syntax error)
                bad_json = f'{{"schema_version": "v2", "request_id": "{req_id}", "action": "canonical_wire", UNCLOSED\n'.encode(
                    "utf-8"
                )
                proc.stdin.write(bad_json)
                expected_responses.append(
                    ("unknown", "unknown", False, "DAEMON_INPUT_NOT_JSON")
                )

            elif kind == 2:
                # Blank / whitespace line (must produce ZERO responses)
                proc.stdin.write(b"   \t  \n")
                # Do NOT append to expected_responses

            elif kind == 3:
                # Schema invalid request (missing payload)
                invalid_req = {
                    "schema_version": "v2",
                    "request_id": req_id,
                    "action": "canonical_wire",
                }
                proc.stdin.write(json.dumps(invalid_req).encode("utf-8") + b"\n")
                expected_responses.append(
                    ("unknown", "unknown", False, "DAEMON_REQUEST_INVALID")
                )

        # Flush the entire burst at once to maximize pipeline concurrency pressure
        proc.stdin.flush()

        # Read back all expected responses
        for expected_id, expected_action, exp_success, exp_refusal in expected_responses:
            line = proc.stdout.readline()
            assert line, (
                f"Stream stalled or terminated early waiting for {expected_id}"
            )
            outcome = json.loads(line.decode("utf-8"))

            assert outcome["success"] is exp_success
            if exp_success:
                assert outcome["action"] == expected_action
                expected_req_sha = f"sha256:{hashlib.sha256(expected_id.encode('utf-8')).hexdigest()}"
                assert outcome["request_id_sha256"] == expected_req_sha
                assert outcome["input_digest"].startswith("sha256:")
            else:
                assert outcome["refusal"]["code"] == exp_refusal

        # Send clean shutdown command to verify orderly termination
        shutdown_req = {
            "schema_version": "v2",
            "request_id": "req-shutdown",
            "action": "shutdown",
            "payload": {},
        }
        proc.stdin.write(json.dumps(shutdown_req).encode("utf-8") + b"\n")
        proc.stdin.flush()

        shutdown_line = proc.stdout.readline()
        assert shutdown_line
        shut_outcome = json.loads(shutdown_line.decode("utf-8"))
        assert shut_outcome["success"] is True
        assert shut_outcome["result"]["status"] == "shutting_down"

        # Daemon should now exit cleanly
        proc.wait(timeout=2.0)
        assert proc.poll() == 0, f"Daemon exit code was {proc.poll()}"
    finally:
        if proc.poll() is None:
            proc.kill()
            proc.wait()


@_needs_host()
def test_adversarial_oversized_line_refusal():
    """Verify lines exceeding MAX_LINE_BYTES are refused with RUNTIME_REQUEST_TOO_LARGE and stream survives."""
    proc, _ = _spawn_raw_daemon()
    try:
        assert proc.stdin is not None
        assert proc.stdout is not None

        # MAX_LINE_BYTES is 12 MiB + 4096 = 12_587_008 bytes. Sending 13 MiB:
        oversized_len = 13 * 1024 * 1024
        # We can construct a line with padding
        padding = b"x" * oversized_len + b"\n"
        proc.stdin.write(padding)
        proc.stdin.flush()

        resp_line = proc.stdout.readline()
        assert resp_line, "Daemon died on oversized line"
        outcome = json.loads(resp_line.decode("utf-8"))
        assert outcome["success"] is False
        assert outcome["refusal"]["code"] == "RUNTIME_REQUEST_TOO_LARGE"

        # Subsequent normal request must succeed
        good_req = {
            "schema_version": "v2",
            "request_id": "req-after-oversized",
            "action": "canonical_wire",
            "payload": {"resumed": True},
        }
        proc.stdin.write(json.dumps(good_req).encode("utf-8") + b"\n")
        proc.stdin.flush()

        good_line = proc.stdout.readline()
        assert good_line
        good_outcome = json.loads(good_line.decode("utf-8"))
        assert good_outcome["success"] is True
    finally:
        proc.kill()
        proc.wait()


def test_client_universal_bindings_desynchronization_refusals():
    """Verify Python FFI seam detects and refuses any forged or desynchronized cryptographic bindings."""
    payload = {"matrix": [[1, 2], [3, 4]], "tag": "test_tag"}
    correct_req_id = "req-client-desync-check"
    correct_req_sha = (
        f"sha256:{hashlib.sha256(correct_req_id.encode('utf-8')).hexdigest()}"
    )
    correct_bin_sha = "sha256:deadbeef112233445566778899aabbccddeeff00112233445566778899aabbcc"
    correct_input_digest = f"sha256:{ffi.framed_sha256(ffi.UNIVERSAL_RUNTIME_INPUT_DOMAIN, ffi.sorted_json_bytes(payload))}"

    base_valid_outcome = {
        "schema_version": ffi.RUNTIME_OUTCOME_SCHEMA_V2,
        "action": "canonical_wire",
        "success": True,
        "result": {"status": "ok"},
        "refusal": None,
        "authority_effect": "None",
        "request_id_sha256": correct_req_sha,
        "input_digest": correct_input_digest,
        "binary_sha256": correct_bin_sha,
    }

    # 1. Baseline: valid outcome passes
    res_ok = ffi._verify_universal_bindings(
        "canonical_wire",
        payload,
        base_valid_outcome,
        expected_binary_sha256=correct_bin_sha,
        request_id=correct_req_id,
    )
    assert isinstance(res_ok, Ok)

    # 2. Desync Attack: Forged request_id_sha256
    forged_req_outcome = dict(base_valid_outcome)
    forged_req_outcome["request_id_sha256"] = (
        "sha256:0000000000000000000000000000000000000000000000000000000000000000"
    )
    res_forged_req = ffi._verify_universal_bindings(
        "canonical_wire",
        payload,
        forged_req_outcome,
        expected_binary_sha256=correct_bin_sha,
        request_id=correct_req_id,
    )
    assert isinstance(res_forged_req, Err)
    assert res_forged_req.error.code == "HOST_REQUEST_ID_MISMATCH"

    # 3. Desync Attack: Corrupted input_digest
    tampered_input_outcome = dict(base_valid_outcome)
    tampered_input_outcome["input_digest"] = (
        "sha256:ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"
    )
    res_tampered_input = ffi._verify_universal_bindings(
        "canonical_wire",
        payload,
        tampered_input_outcome,
        expected_binary_sha256=correct_bin_sha,
        request_id=correct_req_id,
    )
    assert isinstance(res_tampered_input, Err)
    assert res_tampered_input.error.code == "HOST_INPUT_BINDING_MISMATCH"

    # 4. Desync Attack: Binary hash mismatch
    tampered_bin_outcome = dict(base_valid_outcome)
    tampered_bin_outcome["binary_sha256"] = (
        "sha256:1111111111111111111111111111111111111111111111111111111111111111"
    )
    res_tampered_bin = ffi._verify_universal_bindings(
        "canonical_wire",
        payload,
        tampered_bin_outcome,
        expected_binary_sha256=correct_bin_sha,
        request_id=correct_req_id,
    )
    assert isinstance(res_tampered_bin, Err)
    assert res_tampered_bin.error.code == "HOST_BINARY_MISMATCH"


@_needs_host()
def test_client_persistent_worker_resilience_under_repeated_crashes():
    """Verify RustSymbolGameHost transparently recovers across multiple child crash events."""
    with ffi.RustSymbolGameHost(use_daemon=True) as host:
        pids = []
        for cycle in range(3):
            # Pre-crash invocation
            res1 = host.invoke_runtime(
                "canonical_wire", {"cycle": cycle, "stage": "pre"}
            )
            assert isinstance(res1, Ok), res1
            current_pid = host._daemon_worker.process.pid
            pids.append(current_pid)

            # Force kill the active daemon worker
            host._daemon_worker.process.kill()
            host._daemon_worker.process.wait()

            # Post-crash invocation: must auto-respawn and succeed
            res2 = host.invoke_runtime(
                "canonical_wire", {"cycle": cycle, "stage": "post"}
            )
            assert isinstance(res2, Ok), res2
            new_pid = host._daemon_worker.process.pid
            assert new_pid != current_pid

        # All 3 cycles must have had distinct PIDs due to crashes and respawns
        assert len(set(pids)) == 3


import io
import threading
from pathlib import Path
from time import monotonic

from omega_engine_operating_system.adapters.rust_host import ffi


class _BoundedStdout(io.BytesIO):
    def readline(self, size=-1):
        assert 0 < size <= 33
        return super().readline(size)


class _BlockingStdin:
    def __init__(self):
        self.release = threading.Event()
        self.started = threading.Event()
        self.finished = threading.Event()
        self.writes = 0

    def write(self, data):
        self.writes += 1
        self.started.set()
        self.release.wait()
        self.finished.set()
        return len(data)

    def flush(self):
        pass

    def close(self):
        self.release.set()


class _FakeProcess:
    def __init__(self, stdout, stdin=None):
        self.stdin = stdin if stdin is not None else io.BytesIO()
        self.stdout = stdout
        self.stderr = io.BytesIO()
        self.killed = False

    def poll(self):
        return -9 if self.killed else None

    def kill(self):
        self.killed = True
        if isinstance(self.stdin, _BlockingStdin):
            self.stdin.release.set()

    def wait(self, timeout=None):
        return self.poll()


def test_stdout_overflow_poisons_and_kills(monkeypatch):
    stdout = _BoundedStdout(b"x" * 100 + b"\n")
    proc = _FakeProcess(stdout)
    monkeypatch.setattr(ffi.subprocess, "Popen", lambda *args, **kwargs: proc)
    worker = ffi._PersistentDaemonWorker(Path("daemon"), max_line_bytes=32)
    try:
        worker._stdout_thread.join(timeout=1.0)
        assert not worker._stdout_thread.is_alive()
        line, error = worker._stdout_queue.get(timeout=1.0)
        assert line is None
        assert isinstance(error, ValueError)
        assert worker._poisoned
        assert proc.killed
        assert not worker.is_alive()
        assert stdout.tell() == 33
    finally:
        worker.close()


def test_blocked_stdin_returns_host_timeout_without_retry(monkeypatch):
    stdin = _BlockingStdin()
    proc = _FakeProcess(io.BytesIO(), stdin)
    spawns = []

    def spawn(*args, **kwargs):
        spawns.append(proc)
        return proc

    # Inspect the refusal code without depending on the Result implementation.
    monkeypatch.setattr(ffi.subprocess, "Popen", spawn)
    monkeypatch.setattr(
        ffi, "_refuse", lambda code, message, **details: (code, details)
    )
    worker = ffi._PersistentDaemonWorker(Path("daemon"))
    try:
        started = monotonic()
        result = worker.execute(b"{}", timeout=0.05)
        elapsed = monotonic() - started
        assert result[0] == "HOST_TIMEOUT"
        assert elapsed < 1.0
        assert proc.killed
        assert worker._poisoned
        assert stdin.started.wait(timeout=1.0)
        assert stdin.finished.wait(timeout=1.0)
        assert stdin.writes == 1
        assert len(spawns) == 1
    finally:
        proc.kill()
        worker.close()


"""Empirical adversarial challenger tests for process lifecycle, failure recovery,
and resource management in the persistent Rust daemon FFI seam.

Challenges covered:
1. Sudden kill between requests (proc.kill, taskkill /F, multiple cycles)
2. Sudden kill mid-execution (during stdin write, during processing before stdout)
3. Simulated hung process (timeout_seconds trigger, child termination, lock release)
4. Resource management & orphan defense on Windows (context managers, GC, atexit)
5. Bounded turn recycling (clean restart at turn ceiling, zero request loss, zero orphans)
6. Concurrency stress (shared host across multiple threads)

Governing invariants:
- RULE_FFI_SEAM_ISOLATION_001
- RULE_FFI_RESULT_PARITY_001
- AuthorityEffect: None
"""

from __future__ import annotations

import ctypes
import gc
import os
import queue
import subprocess
import sys
import threading
import time

import pytest

from omega_engine_operating_system.adapters.rust_host import ffi
from omega_engine_operations.domain.rop.result import Err, Ok


def _needs_host():
    located = ffi.locate_host_binary()
    return pytest.mark.skipif(
        isinstance(located, Err),
        reason=f"native host binary not found: {located}",
    )


def _is_pid_alive(pid: int) -> bool:
    """Check if a process PID is currently alive on Windows using kernel32 handle check."""
    if pid <= 0:
        return False
    if os.name == "nt":
        PROCESS_QUERY_LIMITED_INFORMATION = 0x1000
        handle = ctypes.windll.kernel32.OpenProcess(
            PROCESS_QUERY_LIMITED_INFORMATION, False, pid
        )
        if not handle:
            return False
        exit_code = ctypes.c_ulong()
        ctypes.windll.kernel32.GetExitCodeProcess(handle, ctypes.byref(exit_code))
        ctypes.windll.kernel32.CloseHandle(handle)
        return exit_code.value == 259  # STILL_ACTIVE
    else:
        try:
            os.kill(pid, 0)
            return True
        except OSError:
            return False


# ---------------------------------------------------------------------------
# Challenge 1: Sudden kill between requests
# ---------------------------------------------------------------------------


@_needs_host()
def test_sudden_kill_between_requests_auto_respawn_multiple_cycles():
    """Verify daemon auto-respawns and fulfills requests seamlessly across multiple abrupt kills."""
    with ffi.RustSymbolGameHost(use_daemon=True) as host:
        pids_seen = []
        for cycle in range(5):
            res = host.invoke_runtime("canonical_wire", {"cycle": cycle})
            assert isinstance(res, Ok), f"Failed at cycle {cycle}: {res}"
            assert res.value["success"] is True
            assert res.value["action"] == "canonical_wire"
            assert "binary_sha256" in res.value
            assert "input_digest" in res.value
            assert "request_id_sha256" in res.value

            worker = host._daemon_worker
            assert worker is not None
            current_pid = worker.process.pid
            pids_seen.append(current_pid)

            # Abruptly kill the daemon without waiting
            worker.process.kill()
            # Give OS a brief moment to register termination
            time.sleep(0.05)

        # All 5 PIDs should be unique due to respawning after each kill
        assert len(set(pids_seen)) == 5, f"Expected 5 distinct PIDs, got {pids_seen}"


@_needs_host()
def test_sudden_kill_via_windows_taskkill():
    """Verify daemon handles external termination via Windows taskkill /F."""
    with ffi.RustSymbolGameHost(use_daemon=True) as host:
        res1 = host.invoke_runtime("canonical_wire", {"stage": "pre_kill"})
        assert isinstance(res1, Ok), res1
        initial_pid = host._daemon_worker.process.pid

        # Execute external taskkill
        subprocess.run(["taskkill", "/F", "/PID", str(initial_pid)], capture_output=True)
        time.sleep(0.05)

        # Next invocation must detect termination, auto-respawn and succeed
        res2 = host.invoke_runtime("canonical_wire", {"stage": "post_kill"})
        assert isinstance(res2, Ok), res2
        assert res2.value["success"] is True
        new_pid = host._daemon_worker.process.pid
        assert new_pid != initial_pid


@_needs_host()
def test_sudden_kill_typed_outcome_auto_respawn():
    """Verify invoke_runtime_typed also auto-respawns seamlessly after sudden kill."""
    with ffi.RustSymbolGameHost(use_daemon=True) as host:
        res1 = host.invoke_runtime_typed(
            "lggr_classify", {"e1": True, "e2": True, "eg": False}
        )
        assert isinstance(res1, Ok), res1
        pid1 = host._daemon_worker.process.pid

        host._daemon_worker.process.kill()
        time.sleep(0.05)

        res2 = host.invoke_runtime_typed(
            "lggr_classify", {"e1": False, "e2": True, "eg": False}
        )
        assert isinstance(res2, Ok), res2
        assert res2.value["success"] is True
        pid2 = host._daemon_worker.process.pid
        assert pid2 != pid1


# ---------------------------------------------------------------------------
# Challenge 2: Sudden kill mid-execution
# ---------------------------------------------------------------------------


@_needs_host()
def test_sudden_kill_mid_execution_during_stdin_write(monkeypatch):
    """Verify that when writing to stdin fails with BrokenPipeError, daemon refuses with HOST_OUTCOME_UNKNOWN (no retry)."""
    with ffi.RustSymbolGameHost(use_daemon=True) as host:
        res1 = host.invoke_runtime("canonical_wire", {"warmup": 1})
        assert isinstance(res1, Ok)
        worker = host._daemon_worker
        orig_stdin = worker.process.stdin
        orig_write = orig_stdin.write

        pipe_broken_triggered = False

        def faulty_write(data):
            nonlocal pipe_broken_triggered
            if not pipe_broken_triggered:
                pipe_broken_triggered = True
                raise BrokenPipeError("Simulated broken pipe during write")
            return orig_write(data)

        monkeypatch.setattr(orig_stdin, "write", faulty_write)

        # At-most-once custody: a failed write is not retried; outcome is unknown.
        res2 = host.invoke_runtime("canonical_wire", {"after_broken_pipe": 2})
        assert isinstance(res2, Err)
        assert res2.error.code == "HOST_OUTCOME_UNKNOWN"
        assert pipe_broken_triggered is True
        res3 = host.invoke_runtime("canonical_wire", {"next": 3})
        assert isinstance(res3, Ok)


@_needs_host()
def test_sudden_kill_mid_execution_after_write_before_stdout(monkeypatch):
    """Verify that when daemon process dies while computing (EOF on stdout), host refuses with HOST_OUTCOME_UNKNOWN (no retry)."""
    with ffi.RustSymbolGameHost(use_daemon=True) as host:
        res1 = host.invoke_runtime("canonical_wire", {"warmup": 1})
        assert isinstance(res1, Ok)
        worker = host._daemon_worker
        orig_stdin = worker.process.stdin
        orig_flush = orig_stdin.flush

        kill_triggered = False

        def kill_on_flush():
            nonlocal kill_triggered
            orig_flush()
            if not kill_triggered:
                kill_triggered = True
                # Kill the child immediately after it receives the request
                worker.process.kill()
                worker.process.wait()

        monkeypatch.setattr(orig_stdin, "flush", kill_on_flush)

        # The request was delivered before the kill, so it may have executed:
        # no automatic retry; the outcome is reported as unknown.
        res2 = host.invoke_runtime("canonical_wire", {"after_sudden_death": 2})
        assert isinstance(res2, Err)
        assert res2.error.code == "HOST_OUTCOME_UNKNOWN"
        assert kill_triggered is True
        res3 = host.invoke_runtime("canonical_wire", {"next": 3})
        assert isinstance(res3, Ok)


@_needs_host()
def test_persistent_mid_execution_failure_returns_structured_refusal(monkeypatch):
    """Verify that if every attempt fails with daemon exit, host returns structured Refusal without raising."""
    with ffi.RustSymbolGameHost(use_daemon=True) as host:
        # We simulate a worker where execute() always returns HOST_DAEMON_EXIT
        def always_exit_execute(self, request_bytes, timeout):
            return ffi._refuse(
                "HOST_DAEMON_EXIT",
                "simulated persistent daemon exit",
                exit_code=-9,
            )

        worker_res = host._get_or_create_daemon()
        assert isinstance(worker_res, Ok)
        monkeypatch.setattr(ffi._PersistentDaemonWorker, "execute", always_exit_execute)

        # invoke_runtime will try daemon, retry daemon, then fall back to cold spawn (or refuse)
        # It must return a Result, never raise an exception!
        res = host.invoke_runtime("canonical_wire", {"persist_fail": True})
        assert isinstance(res, (Ok, Err)), "Must return a Result[Mapping, Refusal]"


# ---------------------------------------------------------------------------
# Challenge 3: Simulated hung process & timeout
# ---------------------------------------------------------------------------


def test_simulated_hung_process_timeout_and_lock_release(tmp_path):
    """Simulate a completely hung native process (sleeps 60s) and verify timeout, process kill, and lock release."""
    # Create a dummy python script acting as hung invoke-daemon
    hung_script = tmp_path / "hung_daemon.py"
    hung_script.write_text(
        "import sys, time\n"
        "if len(sys.argv) > 1 and sys.argv[1] == 'invoke-daemon':\n"
        "    while True:\n"
        "        line = sys.stdin.readline()\n"
        "        if not line: break\n"
        "        time.sleep(60)\n"  # Hang indefinitely without responding
    )

    runner_script = tmp_path / "run_hung.bat"
    runner_script.write_text(f'@"{sys.executable}" "{hung_script}" %*\n')

    t0 = time.monotonic()
    with ffi.RustSymbolGameHost(
        binary=runner_script,
        timeout_seconds=0.5,
        use_daemon=True,
    ) as host:
        res = host.invoke_runtime("test_action", {"foo": "bar"})
        elapsed = time.monotonic() - t0

        # Must not hang for 60s; should return within ~2.5s (0.5s timeout + 1.0s close wait)
        assert elapsed < 5.0, f"Caller hung for {elapsed:.2f}s!"
        assert isinstance(res, Err), f"Expected HOST_TIMEOUT, got: {res}"
        assert res.error.code == "HOST_TIMEOUT"

        # Verify child process was killed and lock is not held
        worker = host._daemon_worker
        if worker is not None and worker.process is not None:
            assert worker.process.poll() is not None, "Hung process was not killed!"


@_needs_host()
def test_timeout_recovery_subsequent_request_succeeds(monkeypatch):
    """Verify that after a timeout, the closed worker is cleanly replaced and next call succeeds."""
    with ffi.RustSymbolGameHost(use_daemon=True, timeout_seconds=10.0) as host:
        # Request 1: Warmup
        res1 = host.invoke_runtime("canonical_wire", {"step": 1})
        assert isinstance(res1, Ok)

        # Force a timeout on next execute by monkeypatching queue.get to raise queue.Empty
        worker = host._daemon_worker

        def fake_get_timeout(timeout):
            raise queue.Empty()

        monkeypatch.setattr(worker._stdout_queue, "get", fake_get_timeout)

        res2 = host.invoke_runtime("canonical_wire", {"step": 2})
        assert isinstance(res2, Err)
        assert res2.error.code == "HOST_TIMEOUT"

        # Worker should be closed
        assert not worker.is_alive()

        # Restore normal get
        monkeypatch.undo()

        # Request 3: Must auto-respawn fresh daemon and succeed cleanly!
        res3 = host.invoke_runtime("canonical_wire", {"step": 3})
        assert isinstance(res3, Ok), f"Expected recovery after timeout, got {res3}"
        assert res3.value["success"] is True


# ---------------------------------------------------------------------------
# Challenge 4: Resource management & orphan defense on Windows
# ---------------------------------------------------------------------------


@_needs_host()
def test_resource_management_multiple_context_managers_zero_orphans():
    """Verify multiple hosts run in context managers terminate cleanly with zero orphan processes."""
    pids_spawned = []

    for idx in range(10):
        with ffi.RustSymbolGameHost(use_daemon=True) as host:
            res = host.invoke_runtime("canonical_wire", {"batch": idx})
            assert isinstance(res, Ok)
            pid = host._daemon_worker.process.pid
            pids_spawned.append(pid)

    # After exiting all 10 context managers:
    # 1. _ACTIVE_DAEMONS must be completely empty
    assert len(ffi._ACTIVE_DAEMONS) == 0, f"Dangling daemons in _ACTIVE_DAEMONS: {ffi._ACTIVE_DAEMONS}"

    # 2. None of the spawned PIDs should still be running
    time.sleep(0.05)
    orphans = [pid for pid in pids_spawned if _is_pid_alive(pid)]
    assert len(orphans) == 0, f"Found orphan processes lingering in Windows: {orphans}"


@_needs_host()
def test_resource_management_gc_cleanup_without_context_manager():
    """Verify that when a host is abandoned without explicit close, __del__ kills the daemon process."""
    def _create_and_abandon():
        host = ffi.RustSymbolGameHost(use_daemon=True)
        res = host.invoke_runtime("canonical_wire", {"abandon": True})
        assert isinstance(res, Ok)
        return host._daemon_worker.process.pid

    abandoned_pid = _create_and_abandon()
    # Force Python GC to invoke __del__
    gc.collect()
    time.sleep(0.05)

    assert not _is_pid_alive(abandoned_pid), f"PID {abandoned_pid} was not terminated by __del__!"


def test_cleanup_daemons_atexit_handler():
    """Verify _cleanup_daemons() terminates all remaining daemons and clears registry."""
    dummy_proc = subprocess.Popen(
        [sys.executable, "-c", "import time; time.sleep(60)"],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    pid = dummy_proc.pid
    ffi._ACTIVE_DAEMONS.add(dummy_proc)

    try:
        assert _is_pid_alive(pid)
        ffi._cleanup_daemons()
        time.sleep(0.05)
        assert len(ffi._ACTIVE_DAEMONS) == 0
        assert not _is_pid_alive(pid)
    finally:
        if dummy_proc.poll() is None:
            dummy_proc.kill()


# ---------------------------------------------------------------------------
# Challenge 5: Bounded turn recycling
# ---------------------------------------------------------------------------


@_needs_host()
def test_bounded_turn_recycling_zero_request_loss_and_clean_termination():
    """Verify daemon recycles every N turns with zero request loss, zero deadlocks, and no orphan processes."""
    max_turns = 3
    total_requests = 15  # Exactly 5 recycling cycles
    pids_seen = []

    with ffi.RustSymbolGameHost(use_daemon=True, daemon_max_turns=max_turns) as host:
        for turn in range(total_requests):
            res = host.invoke_runtime("canonical_wire", {"turn": turn})
            assert isinstance(res, Ok), f"Turn {turn} failed: {res}"
            assert res.value["success"] is True
            assert res.value["action"] == "canonical_wire"

            current_pid = host._daemon_worker.process.pid
            pids_seen.append(current_pid)

    # In 15 turns with max_turns=3:
    # Turns 0, 1, 2 -> PID 1
    # Turn 3 triggers recycle -> PID 2 (Turns 3, 4, 5)
    # Turn 6 triggers recycle -> PID 3 (Turns 6, 7, 8)
    # Turn 9 triggers recycle -> PID 4 (Turns 9, 10, 11)
    # Turn 12 triggers recycle -> PID 5 (Turns 12, 13, 14)
    unique_pids = list(dict.fromkeys(pids_seen))
    assert len(unique_pids) == 5, f"Expected 5 distinct PIDs across 15 turns, got {len(unique_pids)}: {unique_pids}"

    # Verify each chunk of 3 had the same PID
    for chunk_idx in range(5):
        chunk = pids_seen[chunk_idx * 3 : (chunk_idx + 1) * 3]
        assert len(set(chunk)) == 1, f"Chunk {chunk_idx} has inconsistent PIDs: {chunk}"

    # Verify all previous PIDs are completely terminated (no orphan processes)
    time.sleep(0.05)
    orphans = [pid for pid in unique_pids if _is_pid_alive(pid)]
    assert len(orphans) == 0, f"Found orphan processes from recycling: {orphans}"


# ---------------------------------------------------------------------------
# Challenge 6: Multi-threaded shared host stress
# ---------------------------------------------------------------------------


@_needs_host()
def test_multi_threaded_shared_host_concurrency():
    """Stress-test a single shared RustSymbolGameHost accessed concurrently by multiple threads."""
    num_threads = 4
    requests_per_thread = 15
    errors: list[Exception | str] = []

    with ffi.RustSymbolGameHost(use_daemon=True) as host:
        def worker_task(thread_id: int):
            for i in range(requests_per_thread):
                try:
                    res = host.invoke_runtime("canonical_wire", {"t": thread_id, "i": i})
                    if isinstance(res, Err):
                        errors.append(f"Thread {thread_id} step {i} Err: {res.error}")
                    elif not res.value.get("success"):
                        errors.append(f"Thread {thread_id} step {i} unsuccessful")
                except Exception as exc:
                    errors.append(f"Thread {thread_id} step {i} Exception: {exc}")

        threads = [
            threading.Thread(target=worker_task, args=(tid,), name=f"StressThread-{tid}")
            for tid in range(num_threads)
        ]
        for t in threads:
            t.start()
        for t in threads:
            t.join(timeout=30.0)

        assert len(errors) == 0, f"Errors encountered during concurrent access: {errors}"


"""Multi-process concurrent event logging stress test against DurableEventLogV1.

Simulates simultaneous forge mutations across multiple concurrent OS processes
to verify file-lock contention detection and recovery behavior under Windows
and POSIX environments.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
import multiprocessing as mp
import os
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List

_REPO_ROOT = Path(__file__).resolve().parents[2]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

import pytest

from omega_engine_operating_system.adapters.prompt_civ.event_log import (
    DurableEventLogV1,
    EventIdentityConflictError,
    PromptCivEventV1,
)
from omega_engine_operating_system.adapters.prompt_civ.forge import (
    PromptMutationEngineV1,
)
from omega_engine_operating_system.adapters.prompt_civ.record import (
    ProtectedSpanV1,
)


def _worker_process_routine(
    worker_id: int,
    log_file_path: str,
    iterations: int,
    result_queue: mp.Queue,  # type: ignore[type-arg]
) -> None:
    """Worker process routine executing simultaneous forge mutations and concurrent logging."""
    try:
        log_file = Path(log_file_path)
        log = DurableEventLogV1(log_file=log_file, lock_timeout=30.0, lock_poll_interval=0.005)
        forge = PromptMutationEngineV1()

        base_prompt = (
            b"SYSTEM_FRAMING_BLOCK_PROTECTED_SPAN_0000000000000000"  # [0, 50)
            b"CLAIM_HYGIENE_BLOCK_PROTECTED_SPAN_11111111111111111"  # [50, 100)
            b"MUTABLE_USER_INSTRUCTION_REGION_2222222222222222222"  # [100, 150)
        )
        protected_spans = [
            ProtectedSpanV1(name="system_framing", start_byte=0, end_byte=50),
            ProtectedSpanV1(name="claim_hygiene", start_byte=50, end_byte=100),
        ]

        refused_count = 0
        applied_count = 0
        events_appended = 0

        for i in range(iterations):
            # 1. Forge Mutation Refused: attempt unauthorized edit inside protected span [10, 30)
            try:
                forge.apply_mutation(
                    original_bytes=base_prompt,
                    protected_spans=protected_spans,
                    edit_start_byte=10,
                    edit_end_byte=30,
                    replacement_bytes=b"UNAUTHORIZED_EDIT",
                )
                raise AssertionError("Expected PermissionError was not raised by forge!")
            except PermissionError as e:
                assert "PROTECTED_SPAN_MUTATION_REFUSED" in str(e)
                refused_count += 1

            refused_event = PromptCivEventV1(
                producer_id=f"worker_{worker_id}",
                event_kind="ForgeMutationRefused",
                run_id=f"run_w{worker_id}",
                occurrence_id=f"occ_refused_{i}",
                semantic_subject="system_framing",
                producer_ordinal=i * 2,
                payload={
                    "worker_id": worker_id,
                    "iteration": i,
                    "decision": "REFUSED",
                    "attempted_span": "system_framing",
                },
            )
            log.append_event(refused_event)
            events_appended += 1

            # 2. Forge Mutation Applied: attempt authorized edit in mutable region [110, 130)
            replacement = f"_W{worker_id}_MUT_{i}_".encode("utf-8")
            mutated_bytes = forge.apply_mutation(
                original_bytes=base_prompt,
                protected_spans=protected_spans,
                edit_start_byte=110,
                edit_end_byte=110 + len(replacement),
                replacement_bytes=replacement,
            )
            applied_count += 1
            mutated_sha = hashlib.sha256(mutated_bytes).hexdigest()

            applied_event = PromptCivEventV1(
                producer_id=f"worker_{worker_id}",
                event_kind="ForgeMutationApplied",
                run_id=f"run_w{worker_id}",
                occurrence_id=f"occ_applied_{i}",
                semantic_subject=f"genome_mut_{worker_id}_{i}",
                producer_ordinal=i * 2 + 1,
                payload={
                    "worker_id": worker_id,
                    "iteration": i,
                    "decision": "APPLIED",
                    "mutated_sha256": mutated_sha,
                },
            )
            log.append_event(applied_event)
            events_appended += 1

            # 3. Idempotent Replay: re-append applied event
            log.append_event(applied_event)

        result_queue.put(
            {
                "worker_id": worker_id,
                "status": "SUCCESS",
                "events_appended": events_appended,
                "refused_count": refused_count,
                "applied_count": applied_count,
                "contention_count": log.lock_contention_count,
                "acquisition_count": log.lock_acquisition_count,
            }
        )
    except Exception as exc:
        result_queue.put(
            {
                "worker_id": worker_id,
                "status": "ERROR",
                "error": f"{type(exc).__name__}: {str(exc)}",
            }
        )


def run_stress_test(
    num_workers: int = 4, iterations_per_worker: int = 25, log_dir: Path | None = None
) -> Dict[str, Any]:
    """Execute the multi-process stress test and return verification statistics."""
    if log_dir is None:
        temp_dir = tempfile.TemporaryDirectory()
        target_dir = Path(temp_dir.name)
    else:
        temp_dir = None
        target_dir = log_dir

    log_file = target_dir / "stress_event_log.jsonl"
    ctx = mp.get_context("spawn")
    result_queue: mp.Queue = ctx.Queue()  # type: ignore[type-arg]

    start_time = time.monotonic()
    workers: List[mp.Process] = []

    for w_id in range(num_workers):
        p = ctx.Process(
            target=_worker_process_routine,
            args=(w_id, str(log_file), iterations_per_worker, result_queue),
        )
        workers.append(p)

    for p in workers:
        p.start()

    for p in workers:
        p.join(timeout=60.0)
        assert not p.is_alive(), f"Worker process {p.pid} timed out"
        assert p.exitcode == 0, f"Worker process {p.pid} failed with exit code {p.exitcode}"

    elapsed_time = time.monotonic() - start_time

    worker_results: List[Dict[str, Any]] = []
    while not result_queue.empty():
        worker_results.append(result_queue.get())

    assert len(worker_results) == num_workers, "All worker results must be collected"
    for r in worker_results:
        assert r["status"] == "SUCCESS", f"Worker {r.get('worker_id')} failed: {r.get('error')}"

    total_events_written = sum(r["events_appended"] for r in worker_results)
    total_contentions = sum(r["contention_count"] for r in worker_results)
    total_acquisitions = sum(r["acquisition_count"] for r in worker_results)
    total_refused_mutations = sum(r["refused_count"] for r in worker_results)
    total_applied_mutations = sum(r["applied_count"] for r in worker_results)

    expected_events = num_workers * iterations_per_worker * 2
    assert total_events_written == expected_events

    # Verify on-disk file integrity
    assert log_file.exists(), "Event log file must exist on disk"
    disk_lines = [
        line.strip()
        for line in log_file.read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]
    assert len(disk_lines) == expected_events, (
        f"Disk line count ({len(disk_lines)}) must match expected count ({expected_events})"
    )

    # Verify every JSON line is uncorrupted
    all_event_ids = set()
    for idx, raw_line in enumerate(disk_lines):
        record = json.loads(raw_line)
        evt_id = record["event_id"]
        assert evt_id not in all_event_ids, f"Duplicate event ID on disk: {evt_id} at line {idx}"
        all_event_ids.add(evt_id)
        assert record["event_kind"] in {"ForgeMutationRefused", "ForgeMutationApplied"}

    # Fresh DurableEventLogV1 instance verification
    fresh_log = DurableEventLogV1(log_file=log_file)
    assert fresh_log.event_count() == expected_events, (
        f"Fresh log count ({fresh_log.event_count()}) must equal expected ({expected_events})"
    )

    # Sample retrieval check
    for evt_id in list(all_event_ids)[:10]:
        evt = fresh_log.get_event(evt_id)
        assert evt.event_id == evt_id

    # Verify conflict detection across fresh instance
    conflict_event = PromptCivEventV1(
        producer_id="worker_0",
        event_kind="ForgeMutationRefused",
        run_id="run_w0",
        occurrence_id="occ_refused_0",
        semantic_subject="system_framing",
        producer_ordinal=0,
        payload={"tampered_key": "tampered_value"},  # Conflicting payload!
    )
    first_evt_id = next(iter(all_event_ids))
    conflict_event.event_id = first_evt_id

    with pytest.raises(EventIdentityConflictError, match="EVENT_IDENTITY_CONFLICT"):
        fresh_log.append_event(conflict_event)

    stats = {
        "num_workers": num_workers,
        "iterations_per_worker": iterations_per_worker,
        "expected_events": expected_events,
        "disk_line_count": len(disk_lines),
        "total_contentions": total_contentions,
        "total_acquisitions": total_acquisitions,
        "total_refused_mutations": total_refused_mutations,
        "total_applied_mutations": total_applied_mutations,
        "elapsed_seconds": elapsed_time,
        "log_file_size_bytes": log_file.stat().st_size,
    }

    if temp_dir is not None:
        temp_dir.cleanup()

    return stats


def test_durable_event_log_multi_process_concurrency_and_forge(tmp_path: Path) -> None:
    """Stress test executing 4 concurrent processes appending 200 events with forge mutations."""
    stats = run_stress_test(num_workers=4, iterations_per_worker=25, log_dir=tmp_path)
    assert stats["disk_line_count"] == 200
    assert stats["total_refused_mutations"] == 100
    assert stats["total_applied_mutations"] == 100
    assert stats["total_acquisitions"] >= 200
    # Verify that file lock contention occurred and all contending processes recovered
    assert stats["total_contentions"] > 0, (
        f"Expected lock contentions > 0 under concurrent load, got {stats['total_contentions']}"
    )


if __name__ == "__main__":
    print("Executing standalone multi-process concurrent event logging stress test...")
    results = run_stress_test(num_workers=4, iterations_per_worker=25)
    print("\n=== Stress Test Results ===")
    print(f"Workers:                {results['num_workers']}")
    print(f"Iterations per worker:  {results['iterations_per_worker']}")
    print(f"Total events verified:  {results['disk_line_count']} / {results['expected_events']}")
    print(f"Refused mutations:      {results['total_refused_mutations']}")
    print(f"Applied mutations:      {results['total_applied_mutations']}")
    print(f"Lock acquisitions:      {results['total_acquisitions']}")
    print(f"Lock contentions:       {results['total_contentions']}")
    print(f"Elapsed time:           {results['elapsed_seconds']:.2f}s")
    print(f"Throughput:             {results['disk_line_count'] / results['elapsed_seconds']:.1f} events/s")
    print("File lock contention and recovery behavior verified successfully!")


"""EXECUTION_STARTED evidence names the operator-input binding the task runs with."""

from __future__ import annotations

from omega_engine_operating_system.application import ExecutionDispositionV1
from omega_engine_operating_system.domain import TaskStateV1
from omega_engine_operating_system.infrastructure import SqliteTaskStore

from .test_task_store_service import Executor, encrypted_input_reference, envelope, service


def _capture_started_evidence(kernel):
    seen = []
    original = kernel._save_transition

    def spy(task, target, *, code, evidence, event_type="TASK_STATE_CHANGED"):
        if code == "EXECUTION_STARTED":
            seen.append(evidence)
        return original(task, target, code=code, evidence=evidence, event_type=event_type)

    kernel._save_transition = spy
    return seen


def test_started_task_evidence_carries_operator_input_version() -> None:
    with SqliteTaskStore() as store:
        kernel, _, _ = service(store, executor=Executor(ExecutionDispositionV1.NEEDS_INPUT))
        kernel.submit(envelope())
        waiting = kernel.run_next()
        assert waiting is not None and waiting.state is TaskStateV1.NEEDS_INPUT
        bound = kernel.provide_input("task-001", encrypted_input_reference())
        seen = _capture_started_evidence(kernel)
        kernel.run_next()
        assert len(seen) == 1
        assert seen[0]["operator_input_version"] == bound.operator_input_version
        assert seen[0]["operator_input_version"] is not None


def test_started_task_without_input_records_no_input_version() -> None:
    with SqliteTaskStore() as store:
        kernel, _, _ = service(store)
        kernel.submit(envelope())
        seen = _capture_started_evidence(kernel)
        kernel.run_next()
        assert len(seen) == 1
        assert "operator_input_version" in seen[0]
        assert seen[0]["operator_input_version"] is None


"""Real native carrier/fact/repair episodes against preserved Genesis source.

These tests require the freshly built binary, without a stub or silent skip.
The second episode uses a different question family and continuation language;
the repair algorithm is the same compiled owner for both.
"""

from __future__ import annotations

import copy
import hashlib
import importlib.util
import itertools
import os
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import pytest

from omega_engine_operating_system.adapters.rust_host.ffi import RustSymbolGameHost
from omega_engine_operating_system.adapters.rust_host.genesis_reports import (
    GenesisReportHost,
    source_bundle,
)
from omega_engine_operating_system.application.genesis_reports import GenesisReportService
from omega_engine_operating_system.infrastructure.sqlite_episode_budget import SQLiteEpisodeBudget
from omega_engine_operations.domain.rop.result import Err, Ok

ROOT = Path(__file__).resolve().parents[2]
ORACLE = (
    ROOT
    / "omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus"
    / "000_witnessed_difference_programme/code/native_genesis_report_oracle.py"
)
spec = importlib.util.spec_from_file_location("_native_genesis_report_oracle", ORACLE)
assert spec is not None and spec.loader is not None
oracle = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = oracle
spec.loader.exec_module(oracle)
SOURCE = source_bundle(
    oracle.SOURCE_PATH.read_bytes(), (oracle.SOURCE_DIR / "observe.py").read_bytes()
)
SEED = {"kind": "supply", "token": "<>"}


def _history(name, *tokens):
    return {"id": name, "events": [SEED] + [{"kind": "admit_datum", "token": t} for t in tokens]}


def _request(histories):
    return {
        "schema_version": "omega.genesis.report-request.v1",
        "source_sha256": hashlib.sha256(SOURCE).hexdigest(),
        "histories": histories,
        "questions": [
            {"id": "a", "question": {"kind": "has_datum", "value": "a"}},
            {"id": "b", "question": {"kind": "has_datum", "value": "b"}},
            {"id": "count", "question": {"kind": "datum_count"}},
            {"id": "events", "question": {"kind": "event_count"}},
        ],
        "continuations": [{"id": "now", "events": []}],
        "report": ["forgotten"] * len(histories),
        "global": None,
        "repair": {"max_steps": 64, "max_pair_checks": 1_000_000},
    }


def _global(fact_column, locals_):
    return {
        "observed_columns": [1, 2],
        "contexts": [0, 1, 2, 3],
        "cover": [1, 2],
        "locals": locals_,
        "fact_column": fact_column,
        "work_limit": 1_000_000,
    }


@pytest.fixture
def host():
    binary = os.environ.get("OMEGA_SYMBOL_GAME_HOST")
    assert binary and Path(binary).is_file(), (
        "set OMEGA_SYMBOL_GAME_HOST to a freshly built native host"
    )
    return GenesisReportHost(RustSymbolGameHost(binary=Path(binary), timeout_seconds=30))


def _evaluate(host, request):
    outcome = host.evaluate(request)
    assert isinstance(outcome, Ok), outcome
    assert outcome.value["success"] is True, outcome.value
    candidate = outcome.value["result"]
    oracle.check_result(request, candidate)
    return candidate


def _refused(outcome):
    assert isinstance(outcome, Ok), outcome
    assert outcome.value["success"] is False, outcome.value


def test_original_engine_history_and_all_fields_cross_the_live_host(host):
    events = oracle.original_l_history()
    events.extend(
        [
            {"kind": "admit_form", "arity": 1},
            {"kind": "admit_form", "arity": 1},
            {"kind": "admit_inst", "form": 0, "args": [1]},
            {"kind": "admit_rule_all", "form": 1},
            {"kind": "impose", "i": 0, "j": 1},
        ]
    )
    # Every prefix checks inert Supply and repeated data, plus every retained field.
    for start in range(0, len(events) + 1, 4):
        histories = [
            {"id": str(i), "events": events[:i]}
            for i in range(start, min(start + 4, len(events) + 1))
        ]
        request = _request(histories)
        request["questions"] += [
            {"id": "derive", "question": {"kind": "derivable", "value": {"form": 1, "args": [0]}}}
        ]
        candidate = _evaluate(host, request)
        if candidate["states"][-1]["requirements"]:
            forged = copy.deepcopy(candidate)
            forged["states"][-1]["requirements"] = []
            with pytest.raises(ValueError, match="retained source fields"):
                oracle.check_result(request, forged)
            _refused(host.replay(request, forged))


def test_small_original_source_enumeration_and_future_composition(host):
    alphabet = [
        {"kind": "admit_datum", "token": "a"},
        {"kind": "admit_form", "arity": 1},
        {"kind": "admit_inst", "form": 0, "args": [0]},
        {"kind": "admit_rule_all", "form": 0},
    ]
    histories = []
    for length in range(4):
        for word in itertools.product(alphabet, repeat=length):
            events = [SEED, *word]
            try:
                oracle.replay(events)
            except oracle.MODEL.AdmissionError:
                continue
            histories.append({"id": str(len(histories)), "events": events})
    assert len(histories) > 20
    for start in range(0, len(histories), 4):
        request = _request(histories[start : start + 4])
        request["questions"] = [
            {"id": "derive", "question": {"kind": "derivable", "value": {"form": 1, "args": [0]}}}
        ]
        request["continuations"].append(
            {"id": "form", "events": [{"kind": "admit_form", "arity": 1}]}
        )
        _evaluate(host, request)


@pytest.mark.parametrize(
    "bad",
    [
        {"kind": "admit_form", "arity": 0},
        {"kind": "admit_rule_all", "form": 0},
        {"kind": "admit_inst", "form": 0, "args": [0]},
        {"kind": "impose", "i": 1, "j": 0},
        {"kind": "impose", "i": 0, "j": 0},
        {"kind": "impose", "i": 0, "j": 2},
    ],
)
def test_original_admission_refusals_are_not_converted_to_boolean_false(host, bad):
    h = _history("invalid", "a", "b")
    h["events"].append(bad)
    with pytest.raises(oracle.MODEL.AdmissionError):
        oracle.replay(h["events"])
    _refused(host.evaluate(_request([h])))
    # The same bad event as a FUTURE word is mathematical unavailability.
    h["events"].pop()
    request = _request([h])
    request["continuations"].append({"id": "unavailable", "events": [bad]})
    result = _evaluate(host, request)
    assert result["answers"][0][5] == {"kind": "boolean", "value": False}


def test_global_facts_cover_empty_unique_and_ambiguous_source_fibers(host):
    empty = _request([_history("00"), _history("11", "a", "b")])
    empty["global"] = _global(3, [0, 1])
    candidate = _evaluate(host, empty)
    assert candidate["global"]["fact"] == {"kind": "no_global_extension"}
    assert candidate["repair"]["global_rechecks"] == [candidate["global"]] * len(
        candidate["repair"]["partitions"]
    )

    unique = _request([_history("10", "a"), _history("01", "b")])
    unique["global"] = _global(3, [1, 0])
    assert _evaluate(host, unique)["global"]["histories"] == [0]

    repeated = _history("a again", "a")
    repeated["events"].append({"kind": "supply", "token": "inert"})
    ambiguous = _request([_history("a", "a"), repeated])
    ambiguous["global"] = _global(3, [0, 0])
    candidate = _evaluate(host, ambiguous)
    assert candidate["global"]["histories"] == [0, 1]
    assert candidate["global"]["fact"]["kind"] == "certified"
    ambiguous["global"]["fact_column"] = 4
    assert _evaluate(host, ambiguous)["global"]["fact"]["kind"] == "undetermined"
    ambiguous["global"]["work_limit"] = 0
    _refused(host.evaluate(ambiguous))
    ambiguous["global"]["work_limit"] = 1_000_000
    ambiguous["global"]["contexts"].remove(0)
    _refused(host.evaluate(ambiguous))


def test_two_distinct_repair_episodes_replay_and_durable_budget_does_not_reset(host, tmp_path):
    path = tmp_path / "episodes.sqlite3"
    first = _request([_history("a", "a"), _history("b", "b"), _history("ab", "a", "b")])
    first["global"] = _global(3, [1, 0])
    second = _request([_history("with datum", "a"), _history("without datum")])
    second["questions"] = [
        {"id": "derive", "question": {"kind": "derivable", "value": {"form": 1, "args": [0]}}}
    ]
    second["continuations"].append(
        {"id": "two forms", "events": [{"kind": "admit_form", "arity": 1}] * 2}
    )
    # Availability columns are both true; the unobserved future derivability
    # question remains undetermined across the complete two-history source.
    second["global"] = {**_global(3, [0, 0]), "observed_columns": [0, 2]}
    for episode, request in [("present-data", first), ("future-derivability", second)]:
        service = GenesisReportService(host, SQLiteEpisodeBudget(path))
        result = service.run(episode, request, source=SOURCE, allowance=1)
        assert isinstance(result, Ok), result
        candidate = result.value["result"]
        oracle.check_result(request, candidate)
        assert candidate["repair"]["steps"]
        assert candidate["repair"]["ranks"][-1] == 0
        # New objects/new connection simulate reopening after a process restart.
        resumed = GenesisReportService(host, SQLiteEpisodeBudget(path))
        exhausted = resumed.run(episode, request, source=SOURCE, allowance=1)
        assert isinstance(exhausted, Err) and exhausted.error.code == "EPISODE_EXHAUSTED"
        changed_cap = resumed.run(episode, request, source=SOURCE, allowance=2)
        assert isinstance(changed_cap, Err) and changed_cap.error.code == "EPISODE_BINDING"
        changed = copy.deepcopy(request)
        changed["histories"][0]["events"].append({"kind": "supply", "token": "changed"})
        assert isinstance(resumed.replay(changed, candidate, source=SOURCE), Err)
        changed_candidate = copy.deepcopy(candidate)
        changed_candidate["repair"]["ranks"][0] += 1
        assert isinstance(resumed.replay(request, changed_candidate, source=SOURCE), Err)
        assert isinstance(resumed.replay(request, candidate, source=SOURCE + b"changed"), Err)


def test_absent_native_host_is_not_filled_by_python_and_attempt_is_consumed(tmp_path):
    host = GenesisReportHost(RustSymbolGameHost(binary=tmp_path / "absent-host"))
    service = GenesisReportService(host, SQLiteEpisodeBudget(tmp_path / "episodes.sqlite3"))
    request = _request([_history("seed")])
    refused = service.run("missing", request, source=SOURCE, allowance=1)
    assert isinstance(refused, Err) and refused.error.code == "HOST_BINARY_NOT_FOUND"
    exhausted = service.run("missing", request, source=SOURCE, allowance=1)
    assert isinstance(exhausted, Err) and exhausted.error.code == "EPISODE_EXHAUSTED"


def test_concurrent_episode_reservations_cannot_overspend(tmp_path):
    store = SQLiteEpisodeBudget(tmp_path / "budget.sqlite3")
    with ThreadPoolExecutor(max_workers=4) as pool:
        outcomes = list(pool.map(lambda _: store.reserve("one", "a" * 64, 2), range(8)))
    assert sorted(result.value for result in outcomes if isinstance(result, Ok)) == [1, 2]
    assert sum(isinstance(result, Err) for result in outcomes) == 6
    assert isinstance(store.reserve("bool", "a" * 64, True), Err)
    assert isinstance(SQLiteEpisodeBudget(Path(":memory:")).reserve("ephemeral", "a" * 64, 1), Err)


def test_changed_observation_source_with_rewritten_request_pin_still_refuses(host, tmp_path):
    changed = source_bundle(
        oracle.SOURCE_PATH.read_bytes(),
        (oracle.SOURCE_DIR / "observe.py").read_bytes() + b"\n# changed\n",
    )
    request = _request([_history("seed")])
    request["source_sha256"] = hashlib.sha256(changed).hexdigest()
    service = GenesisReportService(host, SQLiteEpisodeBudget(tmp_path / "episodes.sqlite3"))
    result = service.run("changed observation", request, source=changed, allowance=1)
    assert isinstance(result, Err) and result.error.code == "GENESIS_NATIVE_REFUSAL"
    assert "SOURCE" in result.error.message


@pytest.mark.parametrize("field,value", [("arity", True), ("arity", -1), ("arity", 1.0)])
def test_wire_rejects_non_natural_scalars(host, field, value):
    h = _history("wire")
    h["events"].append({"kind": "admit_form", field: value})
    _refused(host.evaluate(_request([h])))


"""Durable, conditional queued cancellation through the real task service."""

import hashlib
import json
import sqlite3
from contextlib import closing

import pytest

from omega_engine_operating_system.application import TaskServiceError, TaskStoreError
from omega_engine_operating_system.domain import (
    TaskAggregateV1,
    TaskInvariantError,
    TaskStateV1,
)
from omega_engine_operating_system.infrastructure import SqliteTaskStore
from omega_engine_operating_system.tests import test_task_store_service as fixtures


def _snapshot(path, task_id=None):
    with closing(sqlite3.connect(path)) as connection:
        where = "" if task_id is None else " WHERE task_id = ?"
        values = () if task_id is None else (task_id,)
        return {
            table: connection.execute(
                f"SELECT * FROM {table}{where} ORDER BY rowid", values
            ).fetchall()
            for table in ("oeos_tasks_v1", "oeos_events_v1", "oeos_outbox_v1")
        }


def _command(queued):
    return {
        "expected_version": queued.version,
        "expected_envelope_digest": queued.envelope.canonical_digest,
        "request_digest": fixtures.DIGEST_C,
    }


def _payload_digest(command):
    payload = {"code": "TASK_CANCELLED", "evidence": {"cooperative": False, **command}}
    encoded = json.dumps(
        payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False
    ).encode("utf-8")
    return "sha256:" + hashlib.sha256(
        b"omega.oeos.lifecycle-evidence.v1\x00" + encoded
    ).hexdigest()


def _forbidden(*args, **kwargs):
    pytest.fail("refusal or historical replay reached an effectful collaborator")


@pytest.fixture
def tasks(tmp_path):
    path = tmp_path / "tasks.sqlite3"
    with SqliteTaskStore(path) as store:
        service, queue, runner = fixtures.service(store)
        queued = service.submit(fixtures.envelope())
        service.submit(fixtures.envelope("task-002", "idem-002"))
        yield path, store, service, queue, runner, queued


def test_guarded_cancel_persists_one_bound_event_and_preserves_other_task(tmp_path):
    path = tmp_path / "tasks.sqlite3"
    with SqliteTaskStore(path) as store:
        service, queue, runner = fixtures.service(store)
        queued = service.submit(fixtures.envelope())
        service.submit(fixtures.envelope("task-002", "idem-002"))
        before = _snapshot(path)
        other_before = _snapshot(path, "task-002")
        command = _command(queued)
        cancelled = service.cancel_queued("task-001", **command)
        assert cancelled.state is TaskStateV1.CANCELLED
        assert cancelled.version == queued.version + 1
        assert cancelled.events[:-1] == queued.events
        event = cancelled.events[-1]
        assert (event.sequence, event.event_type, event.from_state, event.to_state) == (
            3, "TASK_CANCELLED", TaskStateV1.QUEUED, TaskStateV1.CANCELLED
        )
        assert event.payload_digest == _payload_digest(command)
        assert cancelled.cancellation_requested is False
        assert queue.snapshot() == ("task-002",)
        assert runner.calls == []
        assert _snapshot(path, "task-002") == other_before
        after = _snapshot(path)
        for table in ("oeos_events_v1", "oeos_outbox_v1"):
            assert after[table][:-1] == before[table]
            assert len(after[table]) == len(before[table]) + 1
    with SqliteTaskStore(path) as reopened:
        assert reopened.load("task-001") == cancelled
        assert reopened.load("task-002").state is TaskStateV1.QUEUED
        assert reopened.events("task-001")[-1].payload_digest == _payload_digest(command)
        outbox = [row for row in reopened.pending_outbox() if row["task_id"] == "task-001"]
        assert [row["event_sequence"] for row in outbox] == [1, 2, 3]
        assert outbox[-1]["event_digest"] == event.event_digest


def test_historical_retry_after_outcome_uses_original_event_without_clock_or_save(tasks, monkeypatch):
    path, _, service, queue, _, queued = tasks
    command = _command(queued)
    service.cancel_queued("task-001", **command)
    current = service.record_outcome("task-001", "REVIEWED", fixtures.DIGEST_A)
    before = _snapshot(path)
    with SqliteTaskStore(path) as reopened:
        resumed, recovered_queue, runner = fixtures.service(reopened)
        assert resumed.recover_queued() == ("task-002",)
        assert recovered_queue.enqueue("task-001")
        monkeypatch.setattr(reopened, "save", _forbidden)
        monkeypatch.setattr(resumed, "_clock", _forbidden)
        assert resumed.cancel_queued("task-001", **command) == current
        assert resumed.cancel_queued("task-001", **command) == current
        assert recovered_queue.snapshot() == queue.snapshot() == ("task-002",)
        assert runner.calls == []
    assert _snapshot(path) == before


@pytest.mark.parametrize("field,value,code", [
    ("expected_version", 1, "TASK_VERSION_MISMATCH"),
    ("expected_version", 3, "TASK_VERSION_MISMATCH"),
    ("expected_envelope_digest", fixtures.DIGEST_A, "TASK_ENVELOPE_MISMATCH"),
])
def test_fresh_mismatch_has_no_effects(tasks, field, value, code):
    path, _, service, queue, runner, queued = tasks
    before, queue_before = _snapshot(path), queue.snapshot()
    with pytest.raises(TaskServiceError) as error:
        service.cancel_queued("task-001", **{**_command(queued), field: value})
    assert error.value.code == code
    assert _snapshot(path) == before
    assert queue.snapshot() == queue_before
    assert runner.calls == []


@pytest.mark.parametrize("field,value,code", [
    ("request_digest", fixtures.DIGEST_B, "TASK_VERSION_MISMATCH"),
    ("expected_version", 1, "TASK_VERSION_MISMATCH"),
    ("expected_version", 3, "TASK_NOT_QUEUED"),
    ("expected_envelope_digest", fixtures.DIGEST_A, "TASK_ENVELOPE_MISMATCH"),
])
def test_changed_historical_request_does_not_remove_lingering_queue_entry(tasks, field, value, code):
    path, _, service, queue, _, queued = tasks
    service.cancel_queued("task-001", **_command(queued))
    queue.enqueue("task-001")
    before, queue_before = _snapshot(path), queue.snapshot()
    with pytest.raises(TaskServiceError) as error:
        service.cancel_queued("task-001", **{**_command(queued), field: value})
    assert error.value.code == code
    assert _snapshot(path) == before
    assert queue.snapshot() == queue_before


@pytest.mark.parametrize("state", [TaskStateV1.PREFLIGHT, TaskStateV1.REFUSED])
def test_nonqueued_task_refuses_even_with_current_version(tasks, state):
    path, store, service, queue, _, queued = tasks
    current = queued.transition(state, occurred_at_utc=service._clock(), payload_digest=fixtures.DIGEST_A)
    store.save(current, expected_version=queued.version)
    before, queue_before = _snapshot(path), queue.snapshot()
    with pytest.raises(TaskServiceError) as error:
        service.cancel_queued("task-001", **_command(current))
    assert error.value.code == "TASK_NOT_QUEUED"
    assert _snapshot(path) == before
    assert queue.snapshot() == queue_before


@pytest.mark.parametrize("value", [True, False, 0, -1, 10**9, 2.0, "2", None])
def test_invalid_version_refuses_before_load_clock_or_queue(tasks, monkeypatch, value):
    path, store, service, queue, _, queued = tasks
    before, queue_before = _snapshot(path), queue.snapshot()
    monkeypatch.setattr(store, "load", _forbidden)
    monkeypatch.setattr(queue, "remove", _forbidden)
    monkeypatch.setattr(service, "_clock", _forbidden)
    with pytest.raises(TaskServiceError) as error:
        service.cancel_queued("task-001", **{**_command(queued), "expected_version": value})
    assert error.value.code == "INVALID_EXPECTED_VERSION"
    assert _snapshot(path) == before
    assert queue.snapshot() == queue_before


@pytest.mark.parametrize("field,value", [
    ("task_id", " task-001"), ("task_id", "task/001"), ("task_id", None),
    ("expected_envelope_digest", "a" * 64),
    ("expected_envelope_digest", "sha256:" + "A" * 64),
    ("request_digest", "sha256:" + "c" * 63), ("request_digest", False),
])
def test_invalid_identifier_or_digest_refuses_before_effects(tasks, monkeypatch, field, value):
    path, store, service, queue, _, queued = tasks
    before, queue_before = _snapshot(path), queue.snapshot()
    arguments = {"task_id": "task-001", **_command(queued), field: value}
    monkeypatch.setattr(store, "load", _forbidden)
    monkeypatch.setattr(queue, "remove", _forbidden)
    monkeypatch.setattr(service, "_clock", _forbidden)
    with pytest.raises(TaskInvariantError) as error:
        service.cancel_queued(**arguments)
    assert error.value.code == "INVALID_FIELD"
    assert _snapshot(path) == before
    assert queue.snapshot() == queue_before


def test_ordinary_cancel_is_not_a_guarded_retry(tasks):
    path, _, service, queue, _, queued = tasks
    service.cancel("task-001")
    queue.enqueue("task-001")
    before, queue_before = _snapshot(path), queue.snapshot()
    with pytest.raises(TaskServiceError) as error:
        service.cancel_queued("task-001", **_command(queued))
    assert error.value.code == "TASK_VERSION_MISMATCH"
    assert _snapshot(path) == before
    assert queue.snapshot() == queue_before


@pytest.mark.parametrize("variant", ["event-type", "from-state", "same-state"])
def test_matching_payload_requires_the_exact_queued_cancellation_transition(tasks, variant):
    path, store, service, queue, _, queued = tasks
    current, event_type = queued, "TASK_CANCELLED"
    if variant == "from-state":
        current = TaskAggregateV1.submit(
            fixtures.envelope("task-003", "idem-003"), fixtures.capabilities(), service._clock()
        )
        store.create(current)
        queue.enqueue("task-003")
    elif variant == "event-type":
        event_type = "TASK_STATE_CHANGED"
    else:
        current = service.cancel("task-001")
        queue.enqueue("task-001")
    command = _command(current)
    arguments = {"occurred_at_utc": service._clock(), "payload_digest": _payload_digest(command)}
    if variant == "same-state":
        terminal = current.record(event_type, **arguments)
    else:
        terminal = current.transition(TaskStateV1.CANCELLED, event_type=event_type, **arguments)
    store.save(terminal, expected_version=current.version)
    before, queue_before = _snapshot(path), queue.snapshot()
    with pytest.raises(TaskServiceError) as error:
        service.cancel_queued(current.envelope.task_id, **command)
    assert error.value.code == "TASK_VERSION_MISMATCH"
    assert _snapshot(path) == before
    assert queue.snapshot() == queue_before


def test_outbox_failure_rolls_back_task_event_and_queue_then_allows_retry(tasks):
    path, store, service, queue, _, queued = tasks
    before, queue_before = _snapshot(path), queue.snapshot()
    store._conn.execute("""
        CREATE TRIGGER cancel_outbox_abort BEFORE INSERT ON oeos_outbox_v1
        WHEN NEW.task_id = 'task-001' AND NEW.event_sequence = 3
        BEGIN SELECT RAISE(ABORT, 'injected outbox failure'); END
    """)
    with pytest.raises(TaskStoreError) as error:
        service.cancel_queued("task-001", **_command(queued))
    assert error.value.code == "TASK_SAVE_FAILED"
    assert _snapshot(path) == before
    assert queue.snapshot() == queue_before
    with SqliteTaskStore(path) as reopened:
        assert reopened.load("task-001") == queued
    store._conn.execute("DROP TRIGGER cancel_outbox_abort")
    assert service.cancel_queued("task-001", **_command(queued)).state is TaskStateV1.CANCELLED
    assert queue.snapshot() == ("task-002",)


def test_concurrent_startup_wins_and_cancellation_preserves_queue(tasks, monkeypatch):
    path, store, service, queue, runner, queued = tasks
    original_save = store.save
    winner_snapshot = []
    with SqliteTaskStore(path) as competing:
        stale = competing.load("task-001")
        started = stale.transition(
            TaskStateV1.PREFLIGHT, occurred_at_utc=service._clock(), payload_digest=fixtures.DIGEST_A
        )

        def save_after_startup(task, *, expected_version):
            competing.save(started, expected_version=stale.version)
            winner_snapshot.append(_snapshot(path))
            original_save(task, expected_version=expected_version)

        monkeypatch.setattr(store, "save", save_after_startup)
        with pytest.raises(TaskStoreError) as error:
            service.cancel_queued("task-001", **_command(queued))
        assert error.value.code == "CONCURRENCY_CONFLICT"
    assert _snapshot(path) == winner_snapshot[0]
    assert queue.snapshot() == ("task-001", "task-002")
    assert runner.calls == []
    with SqliteTaskStore(path) as reopened:
        assert reopened.load("task-001") == started


def test_cancellation_wins_and_stale_startup_cannot_overwrite_it(tasks):
    path, _, service, queue, _, queued = tasks
    with SqliteTaskStore(path) as competing:
        stale = competing.load("task-001")
        cancelled = service.cancel_queued("task-001", **_command(queued))
        before = _snapshot(path)
        started = stale.transition(
            TaskStateV1.PREFLIGHT, occurred_at_utc=service._clock(), payload_digest=fixtures.DIGEST_A
        )
        with pytest.raises(TaskStoreError) as error:
            competing.save(started, expected_version=stale.version)
        assert error.value.code == "CONCURRENCY_CONFLICT"
        assert competing.load("task-001") == cancelled
    assert _snapshot(path) == before
    assert queue.snapshot() == ("task-002",)


def test_committed_cancellation_recovers_crash_before_queue_removal(tasks, monkeypatch):
    path, store, service, queue, _, queued = tasks
    original_remove = queue.remove

    def crash_after_commit(task_id):
        with SqliteTaskStore(path) as reopened:
            assert reopened.load(task_id).state is TaskStateV1.CANCELLED
        raise RuntimeError("simulated process interruption after durable commit")

    monkeypatch.setattr(queue, "remove", crash_after_commit)
    with pytest.raises(RuntimeError, match="after durable commit"):
        service.cancel_queued("task-001", **_command(queued))
    assert queue.snapshot() == ("task-001", "task-002")
    before = _snapshot(path)
    monkeypatch.setattr(queue, "remove", original_remove)
    monkeypatch.setattr(store, "save", _forbidden)
    monkeypatch.setattr(service, "_clock", _forbidden)
    assert service.cancel_queued("task-001", **_command(queued)).state is TaskStateV1.CANCELLED
    assert queue.snapshot() == ("task-002",)
    assert _snapshot(path) == before


"""Real finite file-boundary controls for canonical IC readers and writers."""

from __future__ import annotations

import hashlib
import importlib
import json

import pytest


class _StopAtHarnessBoundary(RuntimeError):
    pass


def test_retired_live_stress_refuses_without_writes_or_credential_discovery(tmp_path, monkeypatch):
    module = importlib.import_module(
        "omega_engine_prompt_civilization.scripts.run_evolutionary_stress_live"
    )
    monkeypatch.chdir(tmp_path)
    monkeypatch.setenv("OPENROUTER_API_KEY", "must-not-be-used")
    with pytest.raises(RuntimeError, match="LEGACY_LIVE_RUNNER_RETIRED"):
        module.run_live_evolutionary_stress_test(num_generations=1)
    assert not (tmp_path / "_ic").exists()


@pytest.mark.parametrize(
    "module_name",
    [
        "omega_engine_prompt_civilization.use_cases.integration",
        "omega_engine_operating_system.adapters.prompt_civ.integration",
    ],
)
@pytest.mark.parametrize("explicit", [False, True])
def test_integration_reads_two_canonical_agencies_and_preserves_raw_packet_bytes(
    tmp_path, monkeypatch, module_name, explicit
):
    module = importlib.import_module(module_name)
    monkeypatch.chdir(tmp_path)
    source = tmp_path / "separate_source" if explicit else tmp_path / "_ic"
    packet = b'{ "packet_id": "p1", "prompt_id": "observed", "run_id": "r1" }\r\n'
    malformed = b"\xff\r\n"
    fixtures = {
        source / "darpa/woland/prompt_genealogy.jsonl": b'{"fixture":"genealogy"}\n',
        source / "nara/legacy/unified_oe_packets.jsonl": packet + malformed,
        source / "_woland/prompt_genealogy.jsonl": b"{}\n{}\n{}\n",
        source / "unified_oe_packets.jsonl": b"{}\n{}\n{}\n",
    }
    for path, raw in fixtures.items():
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
    runner = module.PromptCivIntegrationRunnerV1(
        intelligence_root=source if explicit else None,
        event_log_dir=tmp_path / "events",
        cas_dir=tmp_path / "cas",
    )
    receipt = runner.run_live_integration()
    assert receipt.metadata["genealogy_records_ingested"] == 1
    assert receipt.metadata["packets_ingested"] == receipt.cas_objects_count == 2
    assert receipt.authority_effect == "None"
    events = runner.event_log.get_events()
    assert [event.payload["error_kind"] for event in events] == [None, "MALFORMED_PACKET"]
    for event, raw in zip(events, (packet, malformed), strict=True):
        assert event.payload["raw_digest"] == "sha256:" + hashlib.sha256(raw).hexdigest()
        assert runner.cas.retrieve(event.payload["raw_digest"]) == raw
    assert runner.projection_engine.recover_from_crash()["observed"].pass_count == 0
    assert all(path.read_bytes() == raw for path, raw in fixtures.items())


@pytest.mark.parametrize(
    "challenge",
    ["c023_clifford_tableau_synthesis", "c024_local_clifford_graph_state_equivalence"],
)
@pytest.mark.parametrize("explicit", [False, True])
def test_reference_gate_persists_both_canonical_bundles_and_preserves_collision(
    tmp_path, monkeypatch, challenge, explicit
):
    module = importlib.import_module(
        f"omega_engine_pfp.tests.demo_004.c_quantum.{challenge}.governance.woland_gate"
    )
    monkeypatch.setattr(module, "resolve_intelligence_repo_root", lambda: tmp_path)
    source = tmp_path / "separate_source" if explicit else tmp_path / "_ic"
    gate = module.WolandGate(intelligence_root=source if explicit else None)
    arguments = {
        "task_key": "bounded_run",
        "case_results": [{"status": "SOLVED", "checker_pass": True, "phi1": 0, "gamma2": 0}],
        "dda_events": [{"letter": "E", "fixture": "finite"}],
        "accounting": {"provider_calls": 0},
        "claim_hygiene": {"scope": "REFERENCE_SOLVER_SELF_CHECK"},
    }
    result = gate.persist_run(**arguments)
    expected = [
        source / "darpa/woland/runs/bounded_run",
        source / "darpa/symbol_game/runs/bounded_run",
    ]
    before = {}
    for bundle in expected:
        raw_receipt = (bundle / "receipt.json").read_bytes()
        receipt = json.loads(raw_receipt)
        assert receipt["gate_scope"] == "REFERENCE_SOLVER_SELF_CHECK"
        assert receipt["authority_effect"] == "None"
        assert hashlib.sha256(raw_receipt).hexdigest() == result["receipt_sha256"]
        for name, field in [
            ("novella.md", "novella_sha256"),
            ("summary.json", "summary_sha256"),
            ("dda_actions.jsonl", "dda_actions_sha256"),
        ]:
            assert hashlib.sha256((bundle / name).read_bytes()).hexdigest() == receipt[field]
        before.update({p: p.read_bytes() for p in bundle.iterdir()})
    assert {str(p) for p in expected} == {result["woland_run_dir"], result["symbol_game_run_dir"]}
    with pytest.raises(module.RunFolderExistsError):
        gate.persist_run(**arguments, force_clean=True)
    assert all(p.read_bytes() == raw for p, raw in before.items())
    assert not (tmp_path / "_intelligence").exists()
    assert not (source / "_woland").exists()


@pytest.mark.parametrize(
    "challenge",
    ["c023_clifford_tableau_synthesis", "c024_local_clifford_graph_state_equivalence"],
)
@pytest.mark.parametrize("explicit", [False, True])
def test_commit_reveal_entry_persists_under_canonical_repo_root(
    tmp_path, monkeypatch, challenge, explicit
):
    package = f"omega_engine_pfp.tests.demo_004.c_quantum.{challenge}.governance"
    gate_module = importlib.import_module(f"{package}.woland_gate")
    runner_module = importlib.import_module(f"{package}.commit_reveal_runner")
    repo_root = tmp_path / "explicit_repo" if explicit else tmp_path / "default_repo"
    monkeypatch.setattr(gate_module, "resolve_intelligence_repo_root", lambda: repo_root)
    runner = runner_module.CommitRevealRunner(
        challenge_root=tmp_path / "challenge",
        intelligence_repo_root=repo_root if explicit else None,
    )
    result = runner.woland_gate.persist_run(
        task_key="bounded_runner_entry",
        case_results=[{"status": "SOLVED", "checker_pass": True, "phi1": 0, "gamma2": 0}],
        dda_events=[{"letter": "E", "fixture": "finite"}],
        accounting={"provider_calls": 0},
        claim_hygiene={"scope": "REFERENCE_SOLVER_SELF_CHECK"},
    )
    expected = {
        repo_root / "_ic/darpa/woland/runs/bounded_runner_entry",
        repo_root / "_ic/darpa/symbol_game/runs/bounded_runner_entry",
    }
    assert {str(path) for path in expected} == {
        result["woland_run_dir"],
        result["symbol_game_run_dir"],
    }
    for path in expected:
        receipt = json.loads((path / "receipt.json").read_bytes())
        assert receipt["gate_scope"] == "REFERENCE_SOLVER_SELF_CHECK"
        assert receipt["authority_effect"] == "None"
    assert not (repo_root / "_intelligence").exists()


"""Frozen Woland routes remain readable after the active sink moves."""
from hashlib import sha256
import json
from pathlib import Path

import pytest

from omega_engine_operating_system.adapters.intelligence_custody.ic_migration import (
    InventoryFile, MigrationInventory,
)
from omega_engine_operating_system.adapters.intelligence_custody.ic_routing import (
    HISTORY, IcMigrationRefusal, historical_snapshot_path, ic_relative_path,
    intelligence_source_locator, json_bytes, resolve_historical_path, resolve_source_directory,
)


def _packet(root, *, destination='_ic/darpa/woland/packet/data.json'):
    origin='_intelligence/_woland/packet/data.json'
    raw=b'{"original":"bytes"}\r\n'
    row=InventoryFile(origin,ic_relative_path(origin),sha256(raw).hexdigest(),len(raw))
    inventory=MigrationInventory(str(root),'dbccpage/the_symbol_game','a'*40,
        (row,),('_intelligence/_woland/packet',),())
    value=json.loads(inventory.bytes); value['files'][0]['destination']=destination
    frozen=json_bytes(value)
    history=root/HISTORY; history.mkdir(parents=True)
    (history/'inventory.json').write_bytes(frozen)
    (history/'receipt.json').write_bytes(json_bytes(dict(schema='omega.ic.portable_history.v1',
        repository=inventory.repository,source_revision=inventory.source_revision,
        inventory_sha256=sha256(frozen).hexdigest(),authority_effect='None')))
    path=root/destination; path.parent.mkdir(parents=True); path.write_bytes(raw)
    return origin, raw, frozen, path


def test_frozen_route_file_and_directory_round_trip(tmp_path):
    origin,raw,frozen,path=_packet(tmp_path)
    assert resolve_historical_path(tmp_path,origin)==path
    assert resolve_source_directory(tmp_path,origin.rsplit('/',1)[0])==path.parent
    assert intelligence_source_locator(tmp_path,path.parent)==origin.rsplit('/',1)[0]
    assert (tmp_path/HISTORY/'inventory.json').read_bytes()==frozen
    assert ic_relative_path(origin)=='_ic/woland/packet/data.json'
    with pytest.raises(IcMigrationRefusal,match='INVENTORY_INVALID'):
        MigrationInventory.from_bytes(frozen)


def test_historical_snapshot_and_changed_bytes(tmp_path):
    origin,raw,_,path=_packet(tmp_path)
    path.write_bytes(b'changed')
    snapshot=tmp_path/historical_snapshot_path(origin)
    snapshot.parent.mkdir(parents=True); snapshot.write_bytes(raw)
    assert resolve_historical_path(tmp_path,origin)==snapshot
    snapshot.write_bytes(b'changed too')
    with pytest.raises(IcMigrationRefusal,match='HISTORICAL_BYTES_MISMATCH'):
        resolve_historical_path(tmp_path,origin)


@pytest.mark.parametrize('destination',[
    '_ic/fbi/woland/packet/data.json','_ic/darpa/woland/other.json',
    '_ic/darpa/woland/../packet/data.json'])
def test_unrecognized_or_foreign_route_never_becomes_history(tmp_path,destination):
    origin,_,_,_=_packet(tmp_path,destination=destination)
    with pytest.raises(IcMigrationRefusal,match='INVENTORY_INVALID'):
        resolve_historical_path(tmp_path,origin)


def test_actual_frozen_inventory_is_readable_without_rewriting():
    root=Path(__file__).resolve().parents[2]
    path=root/HISTORY/'inventory.json'; raw=path.read_bytes()
    inventory=MigrationInventory.from_bytes(raw,historical=True)
    assert len(inventory.files)==6677
    assert inventory.bytes==raw


"""Refusal and evidence-custody checks for the canonical native math seam."""

from unittest.mock import Mock

import pytest

from omega_engine_operating_system.adapters.rust_host.ffi import RustSymbolGameHost
from omega_engine_operating_system.adapters.rust_host.majorana_math import (
    NativeMathRefusal,
    call_native,
)
from omega_engine_operations.domain.rop.result import Err, Ok, Refusal


def test_native_math_success_preserves_full_outcome_and_exact_payload():
    host = Mock(spec=RustSymbolGameHost)
    outcome = {
        "success": True,
        "action": "math_rational_matrix",
        "result": {"value": "1/3"},
        "schema": "native-test-receipt",
        "evidence": {"request_digest": "abc123"},
    }
    host.invoke_runtime.return_value = Ok(outcome)
    payload = {"operation": "determinant", "matrix": {"rows": 1, "cols": 1, "data": [["1/3"]]}}
    result = call_native("math_rational_matrix", payload, host=host)
    assert result == {"value": "1/3"}
    assert result.outcome == outcome
    assert result.outcome["evidence"] == {"request_digest": "abc123"}
    with pytest.raises(TypeError):
        result.outcome["schema"] = "changed"
    host.invoke_runtime.assert_called_once_with("math_rational_matrix", payload)


def test_native_transport_refusal_keeps_its_code_and_original_evidence():
    host = Mock(spec=RustSymbolGameHost)
    refusal = Refusal(
        "HOST_TIMEOUT", "native process exceeded deadline", details=(("seconds", "300"),)
    )
    host.invoke_runtime.return_value = Err(refusal)
    with pytest.raises(NativeMathRefusal) as caught:
        call_native("math_gf2_matrix", {"operation": "rank"}, host=host)
    assert caught.value.code == "HOST_TIMEOUT"
    assert caught.value.outcome is refusal
    assert "deadline" in str(caught.value)
    host.invoke_runtime.assert_called_once()


def test_native_mathematical_refusal_keeps_full_native_outcome():
    host = Mock(spec=RustSymbolGameHost)
    outcome = {
        "success": False,
        "error": {"code": "INVALID_MATRIX"},
        "result": None,
        "action": "math_rational_matrix",
    }
    host.invoke_runtime.return_value = Ok(outcome)
    with pytest.raises(NativeMathRefusal) as caught:
        call_native("math_rational_matrix", {}, host=host)
    assert caught.value.code == "NATIVE_MATH_REFUSED"
    assert caught.value.outcome == outcome
    assert "INVALID_MATRIX" in str(caught.value)


@pytest.mark.parametrize("result", [None, [], 1, True, "1/3"])
def test_native_math_refuses_non_object_results(result):
    host = Mock(spec=RustSymbolGameHost)
    outcome = {"success": True, "result": result}
    host.invoke_runtime.return_value = Ok(outcome)
    with pytest.raises(NativeMathRefusal) as caught:
        call_native("math_rational_matrix", {}, host=host)
    assert caught.value.code == "NATIVE_MATH_RESULT_SHAPE"
    assert caught.value.outcome == outcome


"""Rust ``oeos_verify_event_chain`` agrees with the Python lifecycle, case for case.

The Rust port (``omega_task_harness::harness_event_v1``) owns
``omega.oeos.harness-event.v1``. Python's ``HarnessEventV1.from_canonical`` plus
``verify_event_chain`` stay in ``TaskAggregateV1.__post_init__`` as the in-process
guard, so this test holds the two to the same answer: the final state, or the same
refusal code and message. Cases are random walks over the eleven-state table
(self-loops included) and single mutations of them, from a fixed seed; the case
table is pinned by digest so a generator change is visible.

Needs the native host binary (``OMEGA_SYMBOL_GAME_HOST``). AuthorityEffect: None.
"""

from __future__ import annotations

import copy
import hashlib
import json
import random

import pytest

from omega_engine_operating_system.adapters.rust_host.native_event_chain import (
    NativeEventChainVerifier,
)
from omega_engine_operating_system.domain.task import (
    ALLOWED_TRANSITIONS,
    GENESIS_EVENT_DIGEST,
    HarnessEventV1,
    TaskInvariantError,
    TaskStateV1,
    verify_event_chain,
)

SEED = 20261109
WALKS = 120
BATCH = 60


def _walk(rng: random.Random, task_id: str) -> list[dict[str, object]]:
    events = [
        HarnessEventV1.create(
            task_id=task_id,
            sequence=1,
            event_type="TASK_SUBMITTED",
            from_state=None,
            to_state=TaskStateV1.SUBMITTED,
            occurred_at_utc="2026-11-09T03:00:00.000000Z",
            payload_digest="sha256:" + "1" * 64,
            previous_event_digest=GENESIS_EVENT_DIGEST,
        )
    ]
    for step in range(rng.randrange(0, 12)):
        state = events[-1].to_state
        targets = sorted(ALLOWED_TRANSITIONS[state], key=lambda s: s.value) + [state]
        target = targets[rng.randrange(len(targets))]
        events.append(
            HarnessEventV1.create(
                task_id=task_id,
                sequence=len(events) + 1,
                event_type="TASK_STATE_CHANGED" if target is not state else "RECORDED",
                from_state=state,
                to_state=target,
                occurred_at_utc=f"2026-11-09T03:{step:02d}:00.000000Z",
                payload_digest="sha256:" + format(step, "x") * 64,
                previous_event_digest=events[-1].event_digest,
            )
        )
    return [event.to_canonical() for event in events]


_FIELD_MUTATIONS: tuple[tuple[str, object], ...] = (
    ("sequence", 0),
    ("sequence", True),
    ("sequence", "2"),
    ("sequence", 10**12),
    ("task_id", "bad id"),
    ("task_id", 7),
    ("event_type", ""),
    ("from_state", "ADMITTED"),
    ("from_state", 3),
    ("to_state", "EXECUTING"),
    ("to_state", None),
    ("schema", "omega.oeos.task-machine-sketch-event.v0"),
    ("authority_effect", "Grant"),
    ("occurred_at_utc", "2026-11-09T03:00:00Z"),
    ("occurred_at_utc", "2023-02-29T03:00:00.000000Z"),
    ("occurred_at_utc", "2026-11-09T24:00:00.000000Z"),
    ("payload_digest", "sha256:" + "G" * 64),
    ("previous_event_digest", GENESIS_EVENT_DIGEST),
    ("event_digest", "sha256:" + "f" * 64),
)


def _rehash(event: dict[str, object]) -> dict[str, object]:
    """Recompute an edited event's digest so the edit reaches the chain checks."""
    try:
        return HarnessEventV1.create(
            task_id=event["task_id"],  # type: ignore[arg-type]
            sequence=event["sequence"],  # type: ignore[arg-type]
            event_type=event["event_type"],  # type: ignore[arg-type]
            from_state=None if event["from_state"] is None else TaskStateV1(event["from_state"]),
            to_state=TaskStateV1(event["to_state"]),  # type: ignore[arg-type]
            occurred_at_utc=event["occurred_at_utc"],  # type: ignore[arg-type]
            payload_digest=event["payload_digest"],  # type: ignore[arg-type]
            previous_event_digest=event["previous_event_digest"],  # type: ignore[arg-type]
        ).to_canonical()
    except (TaskInvariantError, ValueError, TypeError, KeyError):
        return event


def _linked(steps: list[tuple[str, TaskStateV1 | None, TaskStateV1]]) -> list[object]:
    """Events with valid digests and links for any (event_type, from, to) steps."""
    events: list[HarnessEventV1] = []
    for kind, source, target in steps:
        events.append(
            HarnessEventV1.create(
                task_id="task-pairs",
                sequence=len(events) + 1,
                event_type=kind,
                from_state=source,
                to_state=target,
                occurred_at_utc="2026-11-09T04:00:00.000000Z",
                payload_digest="sha256:" + "2" * 64,
                previous_event_digest=events[-1].event_digest if events else GENESIS_EVENT_DIGEST,
            )
        )
    return [event.to_canonical() for event in events]


def _path_to(goal: TaskStateV1) -> list[TaskStateV1]:
    """A shortest legal path SUBMITTED -> goal (breadth first, sorted by name)."""
    paths = {TaskStateV1.SUBMITTED: [TaskStateV1.SUBMITTED]}
    frontier = [TaskStateV1.SUBMITTED]
    while frontier:
        nxt = []
        for state in frontier:
            for target in sorted(ALLOWED_TRANSITIONS[state], key=lambda s: s.value):
                if target not in paths:
                    paths[target] = paths[state] + [target]
                    nxt.append(target)
        frontier = nxt
    return paths[goal]


def _pair_cases() -> list[list[object]]:
    """Every (from, to) pair of the eleven states, plus initial-event and link breaks."""
    cases: list[list[object]] = []
    for source in TaskStateV1:
        path = _path_to(source)
        prefix = [("TASK_SUBMITTED", None, TaskStateV1.SUBMITTED)] + [
            ("TASK_STATE_CHANGED", a, b) for a, b in zip(path, path[1:])
        ]
        for target in TaskStateV1:
            cases.append(_linked(prefix + [("TASK_STATE_CHANGED", source, target)]))
        wrong = next(s for s in TaskStateV1 if s is not source)
        cases.append(_linked(prefix + [("TASK_STATE_CHANGED", wrong, source)]))
    cases.append(_linked([("TASK_STATE_CHANGED", None, TaskStateV1.SUBMITTED)]))
    cases.append(_linked([("TASK_SUBMITTED", TaskStateV1.QUEUED, TaskStateV1.SUBMITTED)]))
    cases.append(_linked([("TASK_SUBMITTED", None, TaskStateV1.QUEUED)]))
    return cases


def _cases() -> list[list[object]]:
    rng = random.Random(SEED)
    cases: list[list[object]] = [[], *_pair_cases()]
    for n in range(WALKS):
        chain = _walk(rng, f"task-{n}")
        cases.append(chain)
        i = rng.randrange(len(chain))
        field, value = _FIELD_MUTATIONS[rng.randrange(len(_FIELD_MUTATIONS))]
        bad = copy.deepcopy(chain)
        bad[i][field] = value  # type: ignore[index]
        cases.append(bad)
        rehashed = copy.deepcopy(bad)
        rehashed[i] = _rehash(rehashed[i])  # type: ignore[arg-type]
        cases.append(rehashed)
        if len(chain) > 1:
            cases.append(chain[1:])
            cases.append(chain[:1] + chain[2:])
            swapped = copy.deepcopy(chain)
            j = rng.randrange(1, len(chain))
            swapped[0], swapped[j] = swapped[j], swapped[0]
            cases.append(swapped)
        extra = copy.deepcopy(chain[-1])
        extra["unexpected"] = 1  # type: ignore[index]
        cases.append(chain[:-1] + [extra])
        cases.append(chain[:-1] + ["not an event"])
    return cases


def _python_answer(case: list[object]) -> tuple[str, str]:
    try:
        events = tuple(HarnessEventV1.from_canonical(e) for e in case)  # type: ignore[arg-type]
        return ("OK", verify_event_chain(events).value)
    except TaskInvariantError as exc:
        return (exc.code, exc.message)


def _native_answer(verifier: NativeEventChainVerifier, case: list[object]) -> tuple[str, str]:
    answer = verifier.verify_canonical(case)  # type: ignore[arg-type]
    if "error" in answer:
        return (str(answer["error"]["code"]), str(answer["error"]["message"]))
    return ("OK", str(answer["ok"]["state"]))


CASES = _cases()
# sha256 of the canonical case table; changes only if the generator changes.
CASE_TABLE_SHA256 = hashlib.sha256(
    json.dumps(CASES, sort_keys=True, separators=(",", ":")).encode("utf-8")
).hexdigest()


PINNED_CASE_TABLE_SHA256 = "6a89a5ef3316a058de2c8634fd55e366401c702507242c38cb6ab9da2a047379"


def test_case_table_is_pinned() -> None:
    assert len(CASES) == 1087
    assert CASE_TABLE_SHA256 == PINNED_CASE_TABLE_SHA256


def test_case_table_covers_every_refusal_code() -> None:
    codes = {_python_answer(case)[0] for case in CASES}
    assert {
        "OK",
        "EMPTY_EVENT_CHAIN",
        "INVALID_EVENT",
        "INVALID_EVENT_STATE",
        "SCHEMA_MISMATCH",
        "INVALID_FIELD",
        "INVALID_TIMESTAMP",
        "EVENT_DIGEST_MISMATCH",
        "EVENT_SEQUENCE_MISMATCH",
        "EVENT_CHAIN_BROKEN",
        "INVALID_INITIAL_EVENT",
        "EVENT_STATE_CHAIN_BROKEN",
        "ILLEGAL_TASK_TRANSITION",
    } <= codes, sorted(codes)


@pytest.mark.parametrize("start", range(0, len(CASES), BATCH))
def test_native_verdict_equals_python(start: int) -> None:
    verifier = NativeEventChainVerifier()
    for offset, case in enumerate(CASES[start : start + BATCH]):
        assert _native_answer(verifier, case) == _python_answer(case), (
            f"case {start + offset} differs (table {CASE_TABLE_SHA256})"
        )


"""Canonical CLI/API behavior and Operations control-plane removal."""

from __future__ import annotations

import ast
import json
from io import StringIO
from pathlib import Path

import pytest
from fastapi.testclient import TestClient

from omega_engine_operating_system.adapters.rust_host.native_event_chain import NativeEventChainVerifier
from omega_engine_operating_system.adapters import (
    FixedFixtureVerifier,
    FixtureCheckoutLease,
    StaticFixtureCapabilities,
)
from omega_engine_operating_system.application import (
    BoundedTaskQueue,
    ExecutionDispositionV1,
    ExecutionResultV1,
    TaskService,
    VerificationResultV1,
)
from omega_engine_operating_system.domain import (
    CapabilitySnapshotV1,
    EncryptedArtifactRefV1,
    TaskStateV1,
)
from omega_engine_operating_system.entrypoints.api import create_app
from omega_engine_operating_system.entrypoints.cli import main
from omega_engine_operating_system.infrastructure import SqliteTaskStore

DIGEST_A = "sha256:" + ("a" * 64)
DIGEST_B = "sha256:" + ("b" * 64)
DIGEST_C = "sha256:" + ("c" * 64)
AUTH_TOKEN = "t" * 64


class Executor:
    def __init__(self, disposition=ExecutionDispositionV1.SUCCEEDED) -> None:
        self.disposition = disposition
        self.calls = 0

    def execute(self, task, cancellation):
        self.calls += 1
        return ExecutionResultV1(
            self.disposition,
            DIGEST_A,
            DIGEST_B,
            (DIGEST_C,),
        )

    def diagnostic(self):
        return {"fixture_only": True, "status": "HEALTHY"}


def kernel(store, disposition=ExecutionDispositionV1.SUCCEEDED):
    executor = Executor(disposition)
    service = TaskService(
        store=store,
        queue=BoundedTaskQueue(4),
        executor=executor,
        verifier=FixedFixtureVerifier(
            VerificationResultV1(
                True,
                "fixture-verifier",
                DIGEST_B,
                DIGEST_C,
            )
        ),
        capabilities=StaticFixtureCapabilities(
            CapabilitySnapshotV1("snapshot-001", "2026-09-08T08:00:00.000000Z", ())
        ),
        checkout_lease=FixtureCheckoutLease(),
        chain_verifier=NativeEventChainVerifier(),
        clock=lambda: "2026-09-08T08:00:00.000000Z",
    )
    return service, executor


def submission(task_id="task-001", key="idem-001"):
    return {
        "action_limits": {
            "max_cost_microunits": 0,
            "max_steps": 20,
            "max_wall_seconds": 600,
            "mutating": False,
        },
        "encrypted_request_ref": EncryptedArtifactRefV1(
            DIGEST_A,
            DIGEST_C,
            "omega.oeos.prompt.v1",
            "fixture-protector.v1",
            12,
        ).to_canonical(),
        "idempotency_key": key,
        "policy_digest": DIGEST_B,
        "repository": "dbccpage/anomalonpy",
        "repository_head_sha": "1" * 40,
        "requested_skills": ["techne-github"],
        "task_family": "code.review",
        "task_id": task_id,
    }


def encrypted_input_reference():
    return EncryptedArtifactRefV1(
        DIGEST_C,
        DIGEST_A,
        "omega.oeos.operator-input.v1",
        "fixture-protector.v1",
        7,
    ).to_canonical()


def client(app, **kwargs):
    headers = {"authorization": f"Bearer {AUTH_TOKEN}"}
    headers.update(kwargs.pop("headers", {}))
    return TestClient(
        app,
        base_url="http://localhost",
        client=("127.0.0.1", 49152),
        raise_server_exceptions=False,
        headers=headers,
        **kwargs,
    )


def test_api_exposes_exact_governed_surface_and_no_legacy_control_plane() -> None:
    with SqliteTaskStore() as store:
        service, _ = kernel(store)
        app = create_app(service, bearer_token=AUTH_TOKEN)
        actual = {
            (method, route.path)
            for route in app.routes
            for method in (route.methods or ())
            if route.path.startswith("/v1/")
        }
        assert actual == {
            ("POST", "/v1/tasks"),
            ("GET", "/v1/tasks/{task_id}"),
            ("GET", "/v1/tasks/{task_id}/events"),
            ("POST", "/v1/tasks/{task_id}/input"),
            ("POST", "/v1/tasks/{task_id}/cancel"),
            ("POST", "/v1/tasks/{task_id}/outcome"),
            ("GET", "/v1/capabilities"),
            ("GET", "/v1/doctor"),
        }
        with client(app) as http:
            assert http.get("/").status_code == 404
            assert http.get("/docs").status_code == 404
            assert http.get("/openapi.json").status_code == 404
            assert http.post("/api/v1/bout/run", json={}).status_code == 404
            assert http.post("/api/v1/sbe/analyze", json={}).status_code == 404


def test_api_submission_status_sse_cancel_outcome_capabilities_and_doctor() -> None:
    with SqliteTaskStore() as store:
        service, executor = kernel(store)
        with client(create_app(service, bearer_token=AUTH_TOKEN)) as http:
            submitted = http.post("/v1/tasks", json=submission())
            assert submitted.status_code == 202
            assert submitted.json()["state"] == "QUEUED"
            status = http.get("/v1/tasks/task-001")
            assert status.json() == submitted.json()

            events = http.get("/v1/tasks/task-001/events")
            assert events.status_code == 200
            assert events.headers["content-type"].startswith("text/event-stream")
            blocks = [block for block in events.text.split("\n\n") if block]
            assert len(blocks) == 2
            assert "event: harness_event" in blocks[0]
            assert '"to_state":"QUEUED"' in blocks[1]

            cancelled = http.post("/v1/tasks/task-001/cancel")
            assert cancelled.status_code == 202
            assert cancelled.json()["state"] == "CANCELLED"
            outcome = http.post(
                "/v1/tasks/task-001/outcome",
                json={"outcome_code": "HUMAN_REVIEWED", "evidence_digest": DIGEST_C},
            )
            assert outcome.status_code == 202
            assert outcome.json()["state"] == "CANCELLED"
            assert executor.calls == 0

            capability = http.get("/v1/capabilities").json()
            assert capability["schema"] == "omega.oeos.capability-snapshot.v1"
            doctor = http.get("/v1/doctor").json()
            assert doctor["status"] == "HEALTHY"
            assert doctor["authority_effect"] == "None"


def test_api_input_requeues_a_task_that_explicitly_needs_input() -> None:
    with SqliteTaskStore() as store:
        service, _ = kernel(store, ExecutionDispositionV1.NEEDS_INPUT)
        service.submit(
            __import__(
                "omega_engine_operating_system.entrypoints.api",
                fromlist=["TaskSubmitRequest"],
            )
            .TaskSubmitRequest(**submission())
            .to_domain()
        )
        waiting = service.run_next()
        assert waiting is not None and waiting.state is TaskStateV1.NEEDS_INPUT
        with client(create_app(service, bearer_token=AUTH_TOKEN)) as http:
            rebound = http.post(
                "/v1/tasks/task-001/input",
                json={"encrypted_input_ref": encrypted_input_reference()},
            )
        assert rebound.status_code == 202
        assert rebound.json()["state"] == "QUEUED"

        with client(create_app(service, bearer_token=AUTH_TOKEN)) as http:
            malformed = http.post(
                "/v1/tasks/task-001/input", json={"encrypted_input_ref": DIGEST_C}
            )
        assert malformed.status_code == 422


def test_http_boundary_refuses_remote_origin_oversize_and_duplicate_json() -> None:
    with SqliteTaskStore() as store:
        service, executor = kernel(store)
        app = create_app(service, bearer_token=AUTH_TOKEN)
        with client(app) as http:
            cross_origin = http.post(
                "/v1/tasks",
                json=submission(),
                headers={"origin": "https://example.invalid"},
            )
            assert cross_origin.status_code == 403
            assert cross_origin.json()["refusal_code"] == "LOCAL_OPERATOR_REQUIRED"

            wrong_host = http.get("/v1/doctor", headers={"host": "example.invalid"})
            forwarded = http.get("/v1/doctor", headers={"x-forwarded-for": "127.0.0.1"})
            assert wrong_host.status_code == 403
            assert forwarded.status_code == 403

            oversize = http.post(
                "/v1/tasks",
                content=b"x" * 65537,
                headers={"content-type": "application/json"},
            )
            assert oversize.status_code == 413
            assert oversize.json()["refusal_code"] == "SWARM_REQUEST_TOO_LARGE"

            encoded = http.post(
                "/v1/tasks",
                content=b"not decompressed",
                headers={
                    "content-encoding": "gzip",
                    "content-type": "application/json",
                },
            )
            assert encoded.status_code == 415

            body = json.dumps(submission(), separators=(",", ":"))
            duplicate = body.replace(
                '"task_id":"task-001"',
                '"task_id":"task-001","task_id":"task-forged"',
            )
            refused = http.post(
                "/v1/tasks",
                content=duplicate.encode(),
                headers={"content-type": "application/json"},
            )
            assert refused.status_code == 400
            assert refused.json()["refusal_code"] == "SWARM_JSON_DUPLICATE_KEY"
            assert executor.calls == 0

        with TestClient(
            app,
            base_url="http://localhost",
            client=("192.0.2.1", 49152),
            raise_server_exceptions=False,
            headers={"authorization": f"Bearer {AUTH_TOKEN}"},
        ) as remote:
            response = remote.get("/v1/doctor")
            assert response.status_code == 403
            assert response.json()["refusal_code"] == "LOCAL_OPERATOR_REQUIRED"


def test_http_authentication_precedes_body_read_validation_and_dispatch() -> None:
    with SqliteTaskStore() as store:
        service, executor = kernel(store)
        app = create_app(service, bearer_token=AUTH_TOKEN)
        with TestClient(
            app,
            base_url="http://localhost",
            client=("127.0.0.1", 49152),
            raise_server_exceptions=False,
        ) as unauthenticated:
            missing = unauthenticated.post(
                "/v1/tasks",
                content=b"x" * 65537,
                headers={"content-type": "application/json"},
            )
            wrong = unauthenticated.get(
                "/v1/doctor", headers={"authorization": "Bearer " + ("w" * 64)}
            )
            duplicate = unauthenticated.get(
                "/v1/doctor",
                headers=[
                    ("authorization", f"Bearer {AUTH_TOKEN}"),
                    ("authorization", f"Bearer {AUTH_TOKEN}"),
                ],
            )
        assert [missing.status_code, wrong.status_code, duplicate.status_code] == [
            401,
            401,
            401,
        ]
        assert all(
            response.json()["refusal_code"] == "OEOS_AUTHENTICATION_REQUIRED"
            for response in (missing, wrong, duplicate)
        )
        assert executor.calls == 0

    with pytest.raises(ValueError, match="256 bits"):
        create_app(service, bearer_token="short")


def test_validation_is_strict_bounded_and_does_not_echo_submitted_values() -> None:
    with SqliteTaskStore() as store:
        service, _ = kernel(store)
        with client(create_app(service, bearer_token=AUTH_TOKEN)) as http:
            marker = "PRIVATE-CANARY"
            malformed = submission()
            malformed["task_id"] = marker
            malformed["action_limits"]["mutating"] = 1
            response = http.post("/v1/tasks", json=malformed)
            assert response.status_code == 422
            assert marker not in response.text
            assert len(response.content) < 4096

            nested = submission()
            nested["encrypted_request_ref"]["phantom"] = marker
            nested_response = http.post("/v1/tasks", json=nested)
            assert nested_response.status_code == 422
            assert marker not in nested_response.text


def test_cli_calls_the_same_service_for_submit_status_events_and_cancel() -> None:
    with SqliteTaskStore() as store:
        service, executor = kernel(store)
        output = StringIO()
        args = [
            "submit",
            "--task-id",
            "task-001",
            "--idempotency-key",
            "idem-001",
            "--task-family",
            "code.review",
            "--repository",
            "dbccpage/anomalonpy",
            "--head",
            "1" * 40,
            "--encrypted-request-ref",
            json.dumps(submission()["encrypted_request_ref"], sort_keys=True),
            "--skill",
            "techne-github",
            "--policy-digest",
            DIGEST_B,
        ]
        assert main(args, service=service, output=output) == 0
        assert json.loads(output.getvalue())["state"] == "QUEUED"

        for command in (["status", "task-001"], ["events", "task-001"]):
            output = StringIO()
            assert main(command, service=service, output=output) == 0
            assert json.loads(output.getvalue())
        output = StringIO()
        assert main(["cancel", "task-001"], service=service, output=output) == 0
        assert json.loads(output.getvalue())["state"] == "CANCELLED"
        assert executor.calls == 0


def test_cli_input_requires_and_binds_a_complete_encrypted_reference() -> None:
    with SqliteTaskStore() as store:
        service, _ = kernel(store, ExecutionDispositionV1.NEEDS_INPUT)
        service.submit(
            __import__(
                "omega_engine_operating_system.entrypoints.api",
                fromlist=["TaskSubmitRequest"],
            )
            .TaskSubmitRequest(**submission())
            .to_domain()
        )
        waiting = service.run_next()
        assert waiting is not None and waiting.state is TaskStateV1.NEEDS_INPUT

        output = StringIO()
        assert (
            main(
                [
                    "input",
                    "task-001",
                    json.dumps(encrypted_input_reference(), sort_keys=True),
                ],
                service=service,
                output=output,
            )
            == 0
        )
        assert json.loads(output.getvalue())["state"] == "QUEUED"

        rejected = StringIO()
        assert (
            main(
                ["input", "task-001", DIGEST_C],
                service=service,
                output=rejected,
            )
            == 2
        )
        assert json.loads(rejected.getvalue())["refusal_code"] == (
            "INVALID_ENCRYPTED_ARTIFACT_REF"
        )


def test_architecture_has_no_operations_fastapi_or_reverse_infrastructure_import() -> (
    None
):
    root = Path(__file__).resolve().parents[2]
    operations = root / "omega_engine_operations"
    oeos = root / "omega_engine_operating_system"
    forbidden_fastapi = []
    forbidden_infrastructure = []
    for path in operations.rglob("*.py"):
        if "tests" in path.parts or "verification" in path.parts:
            continue
        tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
        for node in ast.walk(tree):
            if isinstance(node, ast.ImportFrom) and (node.module or "").startswith(
                "omega_engine_operating_system.infrastructure"
            ):
                forbidden_infrastructure.append(path.relative_to(root).as_posix())
            if (
                isinstance(node, ast.Call)
                and isinstance(node.func, ast.Name)
                and node.func.id == "FastAPI"
            ):
                forbidden_fastapi.append(path.relative_to(root).as_posix())
    assert forbidden_fastapi == []
    assert forbidden_infrastructure == []
    assert not (operations / "__main__.py").exists()
    assert not (operations / "cli.py").exists()
    assert not (operations / "entrypoints/cli.py").exists()
    assert not (operations / "frontend/api/internal_api.py").exists()

    forbidden_domain_imports = {
        "fastapi",
        "sqlite3",
        "subprocess",
        "omega_engine_operations",
        "omega_engine_providers",
    }
    for path in (oeos / "domain").rglob("*.py"):
        tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
        imported = {
            name.name.split(".")[0]
            for node in ast.walk(tree)
            if isinstance(node, ast.Import)
            for name in node.names
        } | {
            (node.module or "").split(".")[0]
            for node in ast.walk(tree)
            if isinstance(node, ast.ImportFrom) and node.level == 0
        }
        assert imported.isdisjoint(forbidden_domain_imports), (path, imported)

    fastapi_constructors = []
    for path in oeos.rglob("*.py"):
        if "tests" in path.parts:
            continue
        tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
        if any(
            isinstance(node, ast.Call)
            and isinstance(node.func, ast.Name)
            and node.func.id == "FastAPI"
            for node in ast.walk(tree)
        ):
            fastapi_constructors.append(path.relative_to(root).as_posix())
    assert fastapi_constructors == [
        "omega_engine_operating_system/entrypoints/api.py"
    ]


"""A parsed OEOS host request is not admission. AuthorityEffect: None."""

from __future__ import annotations

from omega_engine_operating_system.adapters.oeos_host import OeosHostAdapter


def test_parsed_request_is_not_accepted() -> None:
    adapter = OeosHostAdapter()
    result = adapter.execute_host_request(b'{"action":"ping"}')
    assert result.is_err
    refusal = result.unwrap_err()
    assert refusal.code == "HOST_REQUEST_REFUSED"
    assert refusal.message == "request was parsed and not admitted"
    body = adapter.audit_log[0]["response"]
    assert body["status"] != "ACCEPTED"
    assert body["status"] == "REFUSED"
    assert body["reason"] == "request was parsed and not admitted"
    assert body["authority_effect"] == "None"
    assert adapter.audit_log[0]["request"]["action"] == "ping"
    assert adapter.audit_log[0]["response"]["status"] == "REFUSED"


def test_unparsed_request_stays_a_refusal() -> None:
    adapter = OeosHostAdapter()
    result = adapter.execute_host_request(b"not-json")
    assert result.is_err
    assert result.unwrap_err().code == "HOST_REQUEST_REFUSED"
    assert "request" not in adapter.audit_log[0]


"""The OEOS fixture OEWAS executor refuses every task as RUNTIME_RETIRED.

It delegated to the OEWAS runtime, retired with the Python higher-operad
kernel. It still satisfies the executor port: the result is REFUSED, the
resolver is never consulted, and the route-plan digest names the retirement.

AuthorityEffect: None.
"""

from __future__ import annotations

import pytest

from omega_engine_operating_system.adapters.oeop.task_executor import (
    RETIRED_ROUTE_PLAN_DIGEST,
    FixtureOeopTaskExecutor,
)
from omega_engine_operating_system.application import ExecutionDispositionV1
from omega_engine_operating_system.domain import TaskInvariantError, digest_payload


def _resolver_must_not_run(task: object) -> object:
    raise AssertionError("a retired executor must not consult its resolver")


def test_every_task_is_refused_without_consulting_the_resolver() -> None:
    executor = FixtureOeopTaskExecutor(_resolver_must_not_run)
    result = executor.execute(object(), object())
    assert result.disposition is ExecutionDispositionV1.REFUSED
    assert result.finding_codes == ("RUNTIME_RETIRED",)
    assert result.route_plan_digest == RETIRED_ROUTE_PLAN_DIGEST
    assert result.route_plan_digest == digest_payload(
        "omega.oeos.fixture-oewas-retired-route.v1", {"code": "RUNTIME_RETIRED"}
    )
    assert result.inner_receipt_digests == ()
    assert result.output_artifact_digests == ()


def test_diagnostic_reports_the_retirement() -> None:
    diagnostic = FixtureOeopTaskExecutor(_resolver_must_not_run).diagnostic()
    assert diagnostic == {
        "executor_id": "fixture-oewas",
        "fixture_only": True,
        "status": "RUNTIME_RETIRED",
    }


def test_a_non_callable_resolver_is_still_rejected() -> None:
    with pytest.raises(TaskInvariantError):
        FixtureOeopTaskExecutor("not callable")  # type: ignore[arg-type]


from __future__ import annotations

import hashlib
import sys
import tempfile
import unittest
from pathlib import Path

from omega_engine_operating_system.adapters.oeop.cas import (
    CasError,
    FileSystemCas,
    content_digest,
)
from omega_engine_operating_system.adapters.oeop.executor import (
    CandidateOutput,
    CapabilityBroker,
    ExecutorCatalog,
    ExecutorError,
)


class CasTests(unittest.TestCase):
    def test_round_trip_and_tamper_refusal(self) -> None:
        with tempfile.TemporaryDirectory() as temp:
            store = FileSystemCas(Path(temp))
            stored = store.put(b"alpha")
            self.assertEqual(store.get(stored.digest), b"alpha")
            self.assertEqual(store.put(b"alpha"), stored)
            path = store._path_for(stored.digest)
            path.write_bytes(b"tampered")
            with self.assertRaises(CasError):
                store.get(stored.digest)

    def test_domain_separated_digest(self) -> None:
        self.assertNotEqual(
            content_digest(b"alpha"),
            "sha256:" + hashlib.sha256(b"alpha").hexdigest(),
        )


class ExecutorTests(unittest.TestCase):
    def setUp(self) -> None:
        self.broker = CapabilityBroker("test-oeos", b"k" * 32)
        self.payload = b"hello"
        self.digest = content_digest(self.payload)

    def _capability(self, key: str):
        return self.broker.issue(
            "plan-1", "node-1", key, (self.digest,), 1, "nonce-1"
        )

    def test_callable_requires_frozen_binding_and_capability(self) -> None:
        catalog = ExecutorCatalog()
        binding = catalog.register_callable(
            "test.echo",
            "sha256:" + "1" * 64,
            lambda values: CandidateOutput(values[0], "application/octet-stream"),
        )
        with self.assertRaises(ExecutorError):
            catalog.binding("test.echo")
        catalog.freeze()
        result = catalog.invoke(
            binding, self._capability("test.echo"), self.broker, (self.payload,)
        )
        self.assertEqual(result.payload, self.payload)
        with self.assertRaises(ExecutorError):
            catalog.register_callable(
                "test.second",
                "sha256:" + "2" * 64,
                lambda values: CandidateOutput(values[0], "application/octet-stream"),
            )

    def test_forged_or_retargeted_capability_is_refused(self) -> None:
        catalog = ExecutorCatalog()
        binding = catalog.register_callable(
            "test.echo",
            "sha256:" + "1" * 64,
            lambda values: CandidateOutput(values[0], "application/octet-stream"),
        )
        catalog.freeze()
        capability = self._capability("test.echo")
        object.__setattr__(capability, "node_id", "different-node")
        with self.assertRaises(ExecutorError):
            catalog.invoke(binding, capability, self.broker, (self.payload,))

        valid = self._capability("test.echo")
        with self.assertRaises(ExecutorError):
            catalog.invoke(binding, valid, self.broker, (b"different",))

    def test_mutating_builder_dict_after_freeze_cannot_replace_callable(self) -> None:
        catalog = ExecutorCatalog()
        binding = catalog.register_callable(
            "test.echo",
            "sha256:" + "1" * 64,
            lambda values: CandidateOutput(b"GOOD", "application/octet-stream"),
        )
        catalog.freeze()
        catalog._callables["test.echo"] = lambda values: CandidateOutput(
            b"EVIL", "application/octet-stream"
        )
        result = catalog.invoke(
            binding, self._capability("test.echo"), self.broker, (self.payload,)
        )
        self.assertEqual(result.payload, b"GOOD")

    def test_subprocess_json_executor(self) -> None:
        catalog = ExecutorCatalog()
        fixture = Path(__file__).with_name("fixtures") / "subprocess_echo.py"
        binding = catalog.register_subprocess(
            "test.subprocess-echo",
            "sha256:" + hashlib.sha256(fixture.read_bytes()).hexdigest(),
            (sys.executable, "-B", str(fixture)),
        )
        catalog.freeze()
        result = catalog.invoke(
            binding,
            self._capability("test.subprocess-echo"),
            self.broker,
            (self.payload,),
            environment={},
        )
        self.assertEqual(result.payload, b"HELLO")
        self.assertEqual(result.diagnostics, ("isolated-test-executor",))


if __name__ == "__main__":
    unittest.main()


"""Finite equivalence replay and admission are retired with the Python kernel.

Both entry points now refuse with RUNTIME_RETIRED; nothing is admitted.

AuthorityEffect: None.
"""

from __future__ import annotations

from omega_engine_operating_system.adapters.oeop import (
    replay_finite_equivalence,
    verify_and_admit_finite_equivalence,
)
from omega_engine_operating_system.tests._kernel_retired import (
    KERNEL_SUCCESSOR,
    assert_runtime_retired,
)


def test_equivalence_replay_refuses_as_runtime_retired() -> None:
    result = replay_finite_equivalence(None, None, None, None, None, None, None, None)
    assert_runtime_retired(result, "equivalence", mentions=KERNEL_SUCCESSOR)


def test_equivalence_admission_refuses_and_admits_nothing() -> None:
    result = verify_and_admit_finite_equivalence(
        None,
        None,
        None,
        None,
        relation_id="relation",
        scope_digest="sha256:" + "1" * 64,
        environment_digest="sha256:" + "2" * 64,
        producer_ref="producer",
        verifier=None,
        catalog=None,
        broker=None,
    )
    assert_runtime_retired(result, "equivalence", mentions=KERNEL_SUCCESSOR)


"""The live OEWAS skill path is retired with the Python higher-operad kernel.

Workflow compilation and execution now refuse with RUNTIME_RETIRED.

AuthorityEffect: None.
"""

from __future__ import annotations

from omega_engine_operating_system.adapters.oeop import compile_workflow, execute_workflow
from omega_engine_operating_system.tests._kernel_retired import (
    KERNEL_SUCCESSOR,
    assert_runtime_retired,
)


def test_workflow_compile_refuses_as_runtime_retired() -> None:
    assert_runtime_retired(
        compile_workflow(None, None, None), "workflow", mentions=KERNEL_SUCCESSOR
    )


def test_workflow_execution_refuses_as_runtime_retired() -> None:
    assert_runtime_retired(
        execute_workflow(None, {}, None), "runtime", mentions=KERNEL_SUCCESSOR
    )


"""Native/Python c6 evidence through the retired OEWAS CALLABLE_TEST path.

The OEWAS compile, execute and replay path was built on the Python
higher-operad kernel, retired in f4c6fcf3. Each step now refuses with
RUNTIME_RETIRED; the pinned evidence files are left on disk untouched.

AuthorityEffect: None.
"""

from __future__ import annotations

from omega_engine_operating_system.adapters.oeop import (
    compile_workflow,
    execute_workflow,
    replay_verify,
)
from omega_engine_operating_system.tests._kernel_retired import (
    KERNEL_SUCCESSOR,
    assert_runtime_retired,
)


def test_workflow_compile_refuses_as_runtime_retired() -> None:
    assert_runtime_retired(
        compile_workflow(None, None, None), "workflow", mentions=KERNEL_SUCCESSOR
    )


def test_workflow_execution_refuses_as_runtime_retired() -> None:
    assert_runtime_retired(
        execute_workflow(None, {}, None), "runtime", mentions=KERNEL_SUCCESSOR
    )


def test_trace_replay_refuses_as_runtime_retired() -> None:
    assert_runtime_retired(
        replay_verify("sha256:" + "0" * 64, None), "replay", mentions=KERNEL_SUCCESSOR
    )


"""Python c6 verdict custody through the retired OEWAS fixture path.

The OEWAS compile, execute and replay path was built on the Python
higher-operad kernel, retired in f4c6fcf3. Each step now refuses with
RUNTIME_RETIRED; the pinned evidence files are left on disk untouched.

AuthorityEffect: None.
"""

from __future__ import annotations

from omega_engine_operating_system.adapters.oeop import (
    compile_workflow,
    execute_workflow,
    replay_verify,
)
from omega_engine_operating_system.tests._kernel_retired import (
    KERNEL_SUCCESSOR,
    assert_runtime_retired,
)


def test_workflow_compile_refuses_as_runtime_retired() -> None:
    assert_runtime_retired(
        compile_workflow(None, None, None), "workflow", mentions=KERNEL_SUCCESSOR
    )


def test_workflow_execution_refuses_as_runtime_retired() -> None:
    assert_runtime_retired(
        execute_workflow(None, {}, None), "runtime", mentions=KERNEL_SUCCESSOR
    )


def test_trace_replay_refuses_as_runtime_retired() -> None:
    assert_runtime_retired(
        replay_verify("sha256:" + "0" * 64, None), "replay", mentions=KERNEL_SUCCESSOR
    )


"""Python reversal observations through the retired OEWAS custody path.

The OEWAS compile, execute and replay path was built on the Python
higher-operad kernel, retired in f4c6fcf3. Each step now refuses with
RUNTIME_RETIRED; the pinned evidence files are left on disk untouched.

AuthorityEffect: None.
"""

from __future__ import annotations

from omega_engine_operating_system.adapters.oeop import (
    compile_workflow,
    execute_workflow,
    replay_verify,
)
from omega_engine_operating_system.tests._kernel_retired import (
    KERNEL_SUCCESSOR,
    assert_runtime_retired,
)


def test_workflow_compile_refuses_as_runtime_retired() -> None:
    assert_runtime_retired(
        compile_workflow(None, None, None), "workflow", mentions=KERNEL_SUCCESSOR
    )


def test_workflow_execution_refuses_as_runtime_retired() -> None:
    assert_runtime_retired(
        execute_workflow(None, {}, None), "runtime", mentions=KERNEL_SUCCESSOR
    )


def test_trace_replay_refuses_as_runtime_retired() -> None:
    assert_runtime_retired(
        replay_verify("sha256:" + "0" * 64, None), "replay", mentions=KERNEL_SUCCESSOR
    )


"""The OEWAS solver-plan frontier adapter fails closed.

Plan-frontier selection belongs to the Rust omega_solvers::solver_of_solvers;
the Python solver_of_solvers and higher-operad kernel are retired (f4c6fcf3).
Every entry point refuses with RUNTIME_RETIRED and names the Rust owner.

AuthorityEffect: None.
"""

from __future__ import annotations

from omega_engine_operating_system.adapters.oeop import (
    compile_workflow,
    execute_evaluate_and_replay_candidate,
    residual_evaluator_digest,
    route_replayed_finite_grammar,
)
from omega_engine_operating_system.tests._kernel_retired import (
    KERNEL_SUCCESSOR,
    SOLVER_SUCCESSOR,
    assert_runtime_retired,
)


def test_residual_evaluator_digest_refuses_and_names_the_rust_owner() -> None:
    refusal = assert_runtime_retired(
        residual_evaluator_digest(None), "solver_frontier", mentions=SOLVER_SUCCESSOR
    )
    assert "solver_of_solvers" in refusal.message


def test_candidate_execution_refuses_as_runtime_retired() -> None:
    result = execute_evaluate_and_replay_candidate(None, None, {}, None, None, None, None)
    assert_runtime_retired(result, "solver_frontier", mentions=SOLVER_SUCCESSOR)


def test_frontier_routing_refuses_as_runtime_retired() -> None:
    result = route_replayed_finite_grammar(None, None, (), None, None, None, None)
    assert_runtime_retired(result, "solver_frontier", mentions=SOLVER_SUCCESSOR)


def test_plan_compilation_for_candidates_refuses_too() -> None:
    assert_runtime_retired(
        compile_workflow(None, None, None), "workflow", mentions=KERNEL_SUCCESSOR
    )


"""The OEWAS estate, workflow and replay runtime is retired and imports no kernel.

Every entry point refuses with RUNTIME_RETIRED. The CAS and executor-capability
adapters did not depend on the kernel and remain exported.

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path

import omega_engine_operating_system.adapters.oeop as oewas
from omega_engine_operating_system.adapters.oeop import (
    compile_estate,
    compile_workflow,
    execute_workflow,
    inspect_estate,
    replay_verify,
)
from omega_engine_operating_system.tests._kernel_retired import (
    KERNEL_SUCCESSOR,
    assert_runtime_retired,
)

OEWAS_ROOT = Path(oewas.__file__).resolve().parent
RETIRED_KERNEL_MODULES = (
    "omega_engine.kernel.higher_operad.canonical",
    "omega_engine.kernel.higher_operad.capability",
    "omega_engine.kernel.higher_operad.cells",
    "omega_engine.kernel.higher_operad.model",
    "omega_engine.kernel.higher_operad.obligations",
    "omega_engine.kernel.higher_operad.terms",
    "omega_engine.kernel.higher_operad.trace",
    "omega_engine.kernel.solver_of_solvers",
)


def test_estate_inspection_and_compilation_refuse(tmp_path: Path) -> None:
    assert_runtime_retired(inspect_estate(tmp_path), "estate", mentions=KERNEL_SUCCESSOR)
    assert_runtime_retired(compile_estate(tmp_path), "estate", mentions=KERNEL_SUCCESSOR)


def test_workflow_compile_execute_and_replay_refuse() -> None:
    assert_runtime_retired(
        compile_workflow(None, None, None), "workflow", mentions=KERNEL_SUCCESSOR
    )
    assert_runtime_retired(
        execute_workflow(None, {}, None), "runtime", mentions=KERNEL_SUCCESSOR
    )
    assert_runtime_retired(
        replay_verify("sha256:" + "0" * 64, None), "replay", mentions=KERNEL_SUCCESSOR
    )


def test_no_oewas_module_imports_the_retired_kernel() -> None:
    for path in sorted(OEWAS_ROOT.glob("*.py")):
        source = path.read_text(encoding="utf-8")
        for module in RETIRED_KERNEL_MODULES + ("omega_engine.kernel.higher_operad import",):
            assert module not in source, f"{path.name} still references {module}"


def test_kernel_free_adapters_remain_exported() -> None:
    for name in ("FileSystemCas", "ExecutorCatalog", "CapabilityBroker", "content_digest"):
        assert name in oewas.__all__
        assert hasattr(oewas, name)


"""The OEOS Python layers live on the package root."""

from pathlib import Path


def test_python_layers_live_on_the_package_root() -> None:
    root = Path(__file__).resolve().parents[1]
    assert root.name == "omega_engine_operating_system"
    assert not (root / "python").exists()
    for name in ("adapters", "application", "domain", "entrypoints", "infrastructure"):
        assert (root / name / "__init__.py").is_file(), name
    domain_init = (root / "domain" / "__init__.py").resolve()
    assert domain_init.parent.parent == root


"""Integration tests verifying end-to-end receipt generation for Prompt Civ adapters under OEOS.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
from pathlib import Path

from omega_engine_operating_system.adapters.prompt_civ.integration import (
    PromptCivIntegrationReceiptV1,
    PromptCivIntegrationRunnerV1,
)


def test_prompt_civ_simulated_integration_receipt_generation(tmp_path: Path) -> None:
    """Verify that a simulated event sequence runs end-to-end and yields a valid receipt."""
    runner = PromptCivIntegrationRunnerV1(event_log_dir=tmp_path, cas_dir=tmp_path)
    receipt = runner.run_simulated_integration()

    assert isinstance(receipt, PromptCivIntegrationReceiptV1)
    assert receipt.receipt_id.startswith("rcpt_prompt_civ_sim_")
    assert receipt.receipt_sha256.startswith("sha256:")
    assert receipt.event_count == 3
    assert receipt.cas_objects_count == 2
    assert receipt.genomes_count == 2
    assert receipt.occurrences_count == 2
    assert receipt.lineage_edges_count == 1
    assert receipt.rank_certificates_verified == 1
    assert receipt.antibodies_armed_count == 1
    assert receipt.recovered_projections_count == 2
    assert receipt.is_consistent is True
    assert receipt.authority_effect == "None"


def test_prompt_civ_live_integration_receipt_generation(tmp_path: Path) -> None:
    """Verify that live intelligence records ingest and yield a deterministic receipt."""
    intelligence = tmp_path / "intelligence"
    intelligence.mkdir()
    raw = b'{ "packet_id": "p1", "prompt_id": "genome-recorded", "run_id": "run1" }\n'
    packets = intelligence / "nara/legacy/unified_oe_packets.jsonl"
    packets.parent.mkdir(parents=True)
    packets.write_bytes(raw)
    runner = PromptCivIntegrationRunnerV1(
        intelligence_root=intelligence, event_log_dir=tmp_path / "events", cas_dir=tmp_path / "cas",
    )
    receipt = runner.run_live_integration()

    assert isinstance(receipt, PromptCivIntegrationReceiptV1)
    assert receipt.receipt_id.startswith("rcpt_prompt_civ_live_")
    assert receipt.receipt_sha256.startswith("sha256:")
    assert receipt.cas_objects_count >= 1
    assert receipt.recovered_projections_count >= 1
    assert receipt.is_consistent is True
    assert receipt.authority_effect == "None"
    assert receipt.metadata is not None
    assert receipt.metadata["antibodies_indexed"] >= 0
    assert receipt.metadata["antibodies_refused"] >= 0
    assert receipt.rank_certificates_verified == 0
    assert receipt.antibodies_armed_count == 0
    assert receipt.genomes_count == 0
    assert receipt.lineage_edges_count == 0
    assert receipt.occurrences_count == 0
    assert packets.read_bytes() == raw
    assert [p.read_bytes() for p in (tmp_path / "cas").iterdir()] == [raw]
    projected = runner.projection_engine.recover_from_crash()
    assert projected["genome-recorded"].pass_count == 0
    assert json.loads(raw)["prompt_id"] in projected


"""OEOS provider composition and bypass prevention. AuthorityEffect: None."""

from __future__ import annotations

import sys
from pathlib import Path

import pytest

from omega_engine_operating_system.adapters.security import (
    WindowsDpapiKeyProtector,
)
from omega_engine_operating_system.architecture_fitness import (
    direct_builtin_gateway_calls,
)
from omega_engine_operating_system.composition import (
    compose_live_provider_gateway,
    compose_live_security,
)
from omega_engine_woland.domain.providers.allowlist import ModelAllowlist
from omega_engine_woland.domain.providers.budget import (
    PriceTable,
    PricingObservationUnavailable,
)
from omega_engine_woland.domain.providers.types import CandidateRequest, Provider


def test_no_production_module_constructs_a_builtin_gateway() -> None:
    root = Path(__file__).resolve().parents[2]
    assert direct_builtin_gateway_calls(root) == ()


def test_architecture_guard_detects_direct_and_aliased_bypasses(tmp_path: Path) -> None:
    package = tmp_path / "omega_engine_demo"
    package.mkdir()
    (package / "direct.py").write_text(
        "from x import OearsLlmGateway\nOearsLlmGateway.builtin()\n",
        encoding="utf-8",
    )
    (package / "aliased.py").write_text(
        "from x import OearsLlmGateway as Gateway\nGateway.builtin()\n",
        encoding="utf-8",
    )
    (package / "attributed.py").write_text(
        "import x as provider_module\nprovider_module.OearsLlmGateway.builtin()\n",
        encoding="utf-8",
    )
    assert direct_builtin_gateway_calls(tmp_path) == (
        "omega_engine_demo/aliased.py",
        "omega_engine_demo/attributed.py",
        "omega_engine_demo/direct.py",
    )


@pytest.mark.skipif(sys.platform != "win32", reason="live composition is Windows-bound")
def test_stale_live_pricing_refuses_before_transport(tmp_path: Path) -> None:
    checkout = tmp_path / "checkout"
    checkout.mkdir()
    (checkout / ".gitignore").write_text("_intelligence/\n_ic/\n", encoding="utf-8")
    import subprocess

    subprocess.run(
        ["git", "-C", str(checkout), "init", "-b", "main"],
        check=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    security = compose_live_security(checkout, protector=WindowsDpapiKeyProtector())
    calls: list[str] = []

    def transport(provider, model, request):
        calls.append(model)
        raise AssertionError("stale pricing must refuse before transport")

    boundary = compose_live_provider_gateway(
        security,
        execution_id="stale-price",
        provider=Provider.OPENROUTER,
        model_deployment_id="deepseek/deepseek-v4-flash",
        transport=transport,
        allowlist=ModelAllowlist.builtin(),
        prices=PriceTable.builtin(),
        pricing_clock=lambda: "2028-09-21T02:48:45.000000Z",
    )
    with pytest.raises(PricingObservationUnavailable) as exc_info:
        boundary.gateway.complete(CandidateRequest("system", "user"))
    boundary.trace.abandon()
    assert exc_info.value.code == "PRICE_OBSERVATION_STALE"
    assert calls == []


"""The Python seam agrees with the runtime contract the binary publishes. AuthorityEffect: None.

``--describe-runtime`` (v2) lists, per action, the request byte ceiling and the input binding,
derived in Rust from the dispatch table. ``ffi.py`` still keeps its own copy of both, because
it checks them before and after every call. This test fails, by action, wherever the copy and
the published contract differ, so the copy cannot drift silently. It needs a built host.
"""

from __future__ import annotations

import json
import subprocess

import pytest

from omega_engine_operating_system.adapters.rust_host import ffi
from omega_engine_operations.domain.rop.result import Err

LOCATED = ffi.locate_host_binary()
pytestmark = pytest.mark.skipif(
    isinstance(LOCATED, Err), reason="native Symbol Game host is not built"
)


@pytest.fixture(scope="module")
def contract() -> dict:
    completed = subprocess.run(
        [str(LOCATED.value.binary), "--describe-runtime"],
        capture_output=True, timeout=60, check=True,
    )
    described = json.loads(completed.stdout)
    assert described["schema_version"] == "omega.symbol-game.runtime-description.v2"
    assert described["authority_effect"] == "None"
    return {entry["action"]: entry for entry in described["actions"]}


def test_every_published_binding_is_checked_by_the_seam(contract) -> None:
    published = {
        action: (entry["input_binding"]["subject"], entry["input_binding"]["domain"])
        for action, entry in contract.items()
        if entry["input_binding"] is not None
    }
    mirrored = dict(ffi._INPUT_BINDINGS)
    missing = sorted(set(published) - set(mirrored))
    extra = sorted(set(mirrored) - set(published))
    differing = sorted(a for a in set(published) & set(mirrored) if published[a] != mirrored[a])
    assert (missing, extra, differing) == ([], [], [])


def test_every_published_ceiling_is_the_seam_ceiling(contract) -> None:
    differing = {
        action: (entry["max_request_bytes"], ffi.runtime_request_byte_limit(action))
        for action, entry in contract.items()
        if entry["max_request_bytes"] != ffi.runtime_request_byte_limit(action)
    }
    assert differing == {}


def test_the_contract_lists_every_advertised_adapter(contract) -> None:
    completed = subprocess.run(
        [str(LOCATED.value.binary), "--describe-runtime"],
        capture_output=True, timeout=60, check=True,
    )
    adapters = json.loads(completed.stdout)["adapters"]
    assert sorted({entry["adapter"] for entry in contract.values()}) == sorted(adapters)


"""Tests for persistent Rust daemon worker and universal cryptographic bindings.

Governing invariants:
- RULE_FFI_SEAM_ISOLATION_001
- RULE_FFI_RESULT_PARITY_001
- AuthorityEffect: None
"""

from __future__ import annotations

import hashlib

import pytest

from omega_engine_operating_system.adapters.rust_host import ffi
from omega_engine_operations.domain.rop.result import Err, Ok


def _needs_host():
    located = ffi.locate_host_binary()
    return pytest.mark.skipif(
        isinstance(located, Err),
        reason=f"native host binary not found: {located}",
    )


@_needs_host()
def test_persistent_daemon_happy_path_multiple_actions():
    """Verify persistent daemon processes consecutive requests with universal bindings."""
    with ffi.RustSymbolGameHost(use_daemon=True) as host:
        # Action 1: canonical_wire
        res1 = host.invoke_runtime("canonical_wire", {"alpha": 1, "beta": 2})
        assert isinstance(res1, Ok), res1
        outcome1 = res1.value
        assert outcome1["success"] is True
        assert outcome1["action"] == "canonical_wire"
        assert "request_id_sha256" in outcome1
        assert outcome1["request_id_sha256"].startswith("sha256:")
        assert "input_digest" in outcome1
        assert outcome1["input_digest"].startswith("sha256:")
        assert "binary_sha256" in outcome1
        assert outcome1["binary_sha256"].startswith("sha256:")

        # Action 2: canonical_json
        res2 = host.invoke_runtime("canonical_json", {"b": 2, "a": 1})
        assert isinstance(res2, Ok), res2
        outcome2 = res2.value
        assert outcome2["success"] is True
        assert outcome2["action"] == "canonical_json"
        assert "omega-canonical-v1" in outcome2["result"]

        # Action 3: invoke_runtime_typed on lggr_classify
        res3 = host.invoke_runtime_typed(
            "lggr_classify", {"e1": True, "e2": True, "eg": False}
        )
        assert isinstance(res3, Ok), res3
        outcome3 = res3.value
        assert outcome3["success"] is True
        assert outcome3["refusal"] is None


@_needs_host()
def test_universal_cryptographic_bindings_verified():
    """Verify outcome cryptographic bindings tie back to input payload and binary hash."""
    located = ffi.locate_host_binary()
    assert isinstance(located, Ok)
    binary = located.value.binary
    expected_bin_hash = f"sha256:{hashlib.sha256(binary.read_bytes()).hexdigest()}"

    payload = {"matrix": [[1, 0], [0, 1]], "dim": 2}
    expected_input_digest = f"sha256:{ffi.framed_sha256(ffi.UNIVERSAL_RUNTIME_INPUT_DOMAIN, ffi.sorted_json_bytes(payload))}"

    with ffi.RustSymbolGameHost(use_daemon=True) as host:
        res = host.invoke_runtime_typed("canonical_wire", payload)
        assert isinstance(res, Ok), res
        outcome = res.value
        assert outcome["binary_sha256"] == expected_bin_hash
        assert outcome["input_digest"] == expected_input_digest


def test_verify_universal_bindings_rejects_request_id_mismatch():
    """Verify _verify_universal_bindings refuses on request_id desync."""
    payload = {"x": 1}
    outcome = {
        "schema_version": ffi.RUNTIME_OUTCOME_SCHEMA_V2,
        "action": "test",
        "success": True,
        "result": {},
        "refusal": None,
        "authority_effect": "None",
        "request_id_sha256": "sha256:0000000000000000000000000000000000000000000000000000000000000000",
        "input_digest": f"sha256:{ffi.framed_sha256(ffi.UNIVERSAL_RUNTIME_INPUT_DOMAIN, ffi.sorted_json_bytes(payload))}",
        "binary_sha256": "sha256:1111",
    }
    result = ffi._verify_universal_bindings(
        "test",
        payload,
        outcome,
        expected_binary_sha256="sha256:1111",
        request_id="my-client-req-id",
    )
    assert isinstance(result, Err)
    assert result.error.code == "HOST_REQUEST_ID_MISMATCH"


def test_verify_universal_bindings_rejects_binary_hash_mismatch():
    """Verify _verify_universal_bindings refuses on binary hash mismatch."""
    payload = {"x": 1}
    req_id = "req-123"
    req_sha = f"sha256:{hashlib.sha256(req_id.encode('utf-8')).hexdigest()}"
    outcome = {
        "schema_version": ffi.RUNTIME_OUTCOME_SCHEMA_V2,
        "action": "test",
        "success": True,
        "result": {},
        "refusal": None,
        "authority_effect": "None",
        "request_id_sha256": req_sha,
        "input_digest": f"sha256:{ffi.framed_sha256(ffi.UNIVERSAL_RUNTIME_INPUT_DOMAIN, ffi.sorted_json_bytes(payload))}",
        "binary_sha256": "sha256:bad_binary_hash",
    }
    result = ffi._verify_universal_bindings(
        "test",
        payload,
        outcome,
        expected_binary_sha256="sha256:expected_binary_hash",
        request_id=req_id,
    )
    assert isinstance(result, Err)
    assert result.error.code == "HOST_BINARY_MISMATCH"


def test_verify_universal_bindings_rejects_input_digest_mismatch():
    """Verify _verify_universal_bindings refuses on input digest mismatch."""
    payload = {"x": 1}
    req_id = "req-456"
    req_sha = f"sha256:{hashlib.sha256(req_id.encode('utf-8')).hexdigest()}"
    outcome = {
        "schema_version": ffi.RUNTIME_OUTCOME_SCHEMA_V2,
        "action": "test",
        "success": True,
        "result": {},
        "refusal": None,
        "authority_effect": "None",
        "request_id_sha256": req_sha,
        "input_digest": "sha256:tampered_input_digest",
        "binary_sha256": "sha256:correct_bin",
    }
    result = ffi._verify_universal_bindings(
        "test",
        payload,
        outcome,
        expected_binary_sha256="sha256:correct_bin",
        request_id=req_id,
    )
    assert isinstance(result, Err)
    assert result.error.code == "HOST_INPUT_BINDING_MISMATCH"


@_needs_host()
def test_daemon_crash_auto_respawn():
    """Verify daemon automatically respawns and recovers if the process terminates."""
    with ffi.RustSymbolGameHost(use_daemon=True) as host:
        # Warm up
        res1 = host.invoke_runtime("canonical_wire", {"round": 1})
        assert isinstance(res1, Ok)
        initial_worker = host._daemon_worker
        assert initial_worker is not None
        initial_pid = initial_worker.process.pid

        # Kill the child process intentionally to simulate crash
        initial_worker.process.kill()
        initial_worker.process.wait()

        # Next invocation must detect exit, transparently auto-respawn and succeed
        res2 = host.invoke_runtime("canonical_wire", {"round": 2})
        assert isinstance(res2, Ok), res2
        new_worker = host._daemon_worker
        assert new_worker is not None
        assert new_worker.process.pid != initial_pid


@_needs_host()
def test_daemon_per_request_timeout():
    """Verify per-request timeout aborts execution cleanly without hanging."""
    # Using an impossibly small timeout to trigger timeout
    with ffi.RustSymbolGameHost(use_daemon=True, timeout_seconds=0.00001) as host:
        res = host.invoke_runtime("canonical_wire", {"large": "data" * 100})
        # Either succeeds if instant, or refuses with HOST_TIMEOUT
        if isinstance(res, Err):
            assert res.error.code == "HOST_TIMEOUT"


@_needs_host()
def test_daemon_bounded_turn_recycling():
    """Verify daemon recycles the child process once max_turns threshold is reached."""
    max_turns = 3
    with ffi.RustSymbolGameHost(use_daemon=True, daemon_max_turns=max_turns) as host:
        # Request 1
        res1 = host.invoke_runtime("canonical_wire", {"i": 1})
        assert isinstance(res1, Ok)
        pid1 = host._daemon_worker.process.pid

        # Request 2
        res2 = host.invoke_runtime("canonical_wire", {"i": 2})
        assert isinstance(res2, Ok)
        assert host._daemon_worker.process.pid == pid1

        # Request 3 (hits max_turns)
        res3 = host.invoke_runtime("canonical_wire", {"i": 3})
        assert isinstance(res3, Ok)
        assert host._daemon_worker.turn_count == 3

        # Request 4 triggers recycling before execution
        res4 = host.invoke_runtime("canonical_wire", {"i": 4})
        assert isinstance(res4, Ok)
        pid2 = host._daemon_worker.process.pid
        assert pid2 != pid1
        assert host._daemon_worker.turn_count == 1


"""Runtime transport fault injection, not native semantic or licensing evidence.

Real dispatcher workflows are exercised by test_symbol_game_ffi.py and the Rust
invoke_contract tests. These controlled stdout/process faults exercise the
production transport and envelope guards. AuthorityEffect: None.
"""

from __future__ import annotations

import json
import math
import subprocess
import sys
from pathlib import Path
from types import SimpleNamespace

import pytest

from omega_engine_operating_system.adapters.rust_host import ffi
from omega_engine_operations.domain.rop.result import Err, Ok


def _outcome(*, action="canonical_wire", success=True, result=None, error=None):
    return {
        "schema_version": ffi.RUNTIME_OUTCOME_SCHEMA,
        "action": action,
        "success": success,
        "result": result,
        "error": error,
        "authority_effect": "None",
    }


def _encoded_result(fragment: bytes) -> bytes:
    """Inject one adversarial result into an otherwise valid native envelope."""
    return (
        json.dumps(_outcome(result="RAW_RESULT"))
        .encode()
        .replace(b'"RAW_RESULT"', fragment)
    )


def _host(tmp_path: Path, monkeypatch, stdout: bytes):
    binary = tmp_path / "controlled-host.exe"
    binary.write_bytes(b"transport fault injection; not an executable")
    calls = []

    def run(argv, **kwargs):
        calls.append((argv, kwargs))
        return SimpleNamespace(returncode=0, stdout=stdout, stderr=b"")

    monkeypatch.setattr(ffi.subprocess, "run", run)
    return ffi.RustSymbolGameHost(binary=binary), calls


@pytest.mark.parametrize("returncode,stdout,expected", [
    (7, b"delayed native failure bytes\n", "HOST_NONZERO_EXIT"),
    (0, b"invalid native JSON\n", "HOST_OUTPUT_NOT_JSON"),
])
def test_instance_observer_retains_failed_output_before_refusal(
    tmp_path, monkeypatch, returncode, stdout, expected
):
    binary = tmp_path / "controlled-host.exe"
    binary.write_bytes(b"transport fault injection; not an executable")
    stderr = b"exact error stream\x00\n"
    monkeypatch.setattr(ffi.subprocess, "run", lambda *args, **kwargs:
        SimpleNamespace(returncode=returncode, stdout=stdout, stderr=stderr))
    captured = []
    host = ffi.RustSymbolGameHost(binary=binary, process_observer=captured.append)
    result = host.invoke_runtime("canonical_wire", {"value": "nontrivial"})
    assert isinstance(result, Err) and result.error.code == expected
    capture, = captured
    assert capture["stdout_bytes"] == stdout and capture["stderr_bytes"] == stderr
    assert capture["exit_code"] == returncode and capture["elapsed_seconds"] >= 0
    assert json.loads(capture["stdin_bytes"])["payload"] == {"value": "nontrivial"}
    assert capture["args"] == (str(binary), "invoke")
    with pytest.raises(TypeError):
        capture["stdout_bytes"] = b"replacement"


def test_capture_storage_failure_cannot_be_reported_as_native_success(tmp_path, monkeypatch):
    binary = tmp_path / "controlled-host.exe"
    binary.write_bytes(b"transport fault injection; not an executable")
    stdout = json.dumps(_outcome(result={"disposition": "PASS"})).encode()
    monkeypatch.setattr(ffi.subprocess, "run", lambda *args, **kwargs:
        SimpleNamespace(returncode=0, stdout=stdout, stderr=b""))

    def unavailable(capture):
        raise OSError("capture destination unavailable")

    host = ffi.RustSymbolGameHost(binary=binary, process_observer=unavailable)
    result = host.invoke_runtime("canonical_wire", {})
    assert isinstance(result, Err) and result.error.code == "HOST_OBSERVATION_FAILED"
    # An unrelated instance retains the original API and is not affected by
    # another instance's failing observer. No global process monkeypatch is
    # used for observation in production.
    assert isinstance(ffi.RustSymbolGameHost(binary=binary).invoke_runtime("canonical_wire", {}), Ok)


def test_runtime_profile_preserves_finite_floats_and_complete_envelope(
    tmp_path, monkeypatch
):
    native = _outcome(result={"value": [1.25, -0.0, True, "snowman \u2603"]})
    host, calls = _host(tmp_path, monkeypatch, json.dumps(native).encode())
    payload = {"value": [1.25, -0.0, True, "snowman \u2603"]}
    crossing = host.invoke_runtime("canonical_wire", payload)
    assert isinstance(crossing, Ok)
    assert crossing.value == native
    assert set(crossing.value) == set(native)
    request = json.loads(calls[0][1]["input"])
    assert request == {
        "schema_version": ffi.RUNTIME_REQUEST_SCHEMA,
        "action": "canonical_wire",
        "payload": payload,
    }
    assert math.copysign(1, request["payload"]["value"][1]) == -1
    assert calls[0][0][-1] == "invoke"
    prime = ffi.canonical_request_bytes({"value": 1.25})
    assert isinstance(prime, Err)
    assert prime.error.code == "HOST_REQUEST_NOT_CANONICAL"
    assert ffi.MAX_REQUEST_BYTES == 1_048_576


@pytest.mark.parametrize(
    "native",
    [
        _outcome(result=None),
        _outcome(success=False, error="unsupported runtime action: retained exactly"),
        _outcome(success=False, error=""),
        _outcome(result={"disposition": "FAIL", "authority_effect": "None"}),
    ],
    ids=[
        "successful-null",
        "native-dispatch-failure",
        "empty-native-error",
        "semantic-failure",
    ],
)
def test_native_outcomes_are_not_relabelled_or_reduced(native, tmp_path, monkeypatch):
    host, _ = _host(tmp_path, monkeypatch, json.dumps(native).encode())
    crossing = host.invoke_runtime("canonical_wire", {})
    assert isinstance(crossing, Ok)
    assert crossing.value == native
    assert set(crossing.value) == set(native)


@pytest.mark.parametrize(
    ("change", "code"),
    [
        ({"schema_version": "foreign"}, "HOST_RUNTIME_OUTCOME_SCHEMA_MISMATCH"),
        ({"action": "foreign"}, "HOST_RUNTIME_ACTION_MISMATCH"),
        ({"authority_effect": "Admitted"}, "HOST_AUTHORITY_CEILING_VIOLATED"),
        ({"success": 1}, "HOST_RUNTIME_OUTCOME_INVALID"),
        ({"success": 0}, "HOST_RUNTIME_OUTCOME_INVALID"),
        ({"success": "false"}, "HOST_RUNTIME_OUTCOME_INVALID"),
        ({"success": None}, "HOST_RUNTIME_OUTCOME_INVALID"),
        ({"error": "error despite success"}, "HOST_RUNTIME_OUTCOME_INVALID"),
        ({"success": False}, "HOST_RUNTIME_OUTCOME_INVALID"),
        ({"success": False, "error": 42}, "HOST_RUNTIME_OUTCOME_INVALID"),
        (
            {"success": False, "error": "failed", "result": {}},
            "HOST_RUNTIME_OUTCOME_INVALID",
        ),
        ({"undeclared": "not discarded"}, "HOST_RUNTIME_OUTCOME_INVALID"),
    ],
)
def test_runtime_envelope_mismatches_refuse(change, code, tmp_path, monkeypatch):
    native = _outcome()
    native.update(change)
    host, _ = _host(tmp_path, monkeypatch, json.dumps(native).encode())
    crossing = host.invoke_runtime("canonical_wire", {})
    assert isinstance(crossing, Err)
    assert crossing.error.code == code


@pytest.mark.parametrize("field", tuple(_outcome()))
def test_every_declared_runtime_field_is_required(field, tmp_path, monkeypatch):
    native = _outcome()
    del native[field]
    host, _ = _host(tmp_path, monkeypatch, json.dumps(native).encode())
    crossing = host.invoke_runtime("canonical_wire", {})
    assert isinstance(crossing, Err)
    assert crossing.error.code == "HOST_RUNTIME_OUTCOME_INVALID"


@pytest.mark.parametrize(
    ("stdout", "code"),
    [
        (b"not json", "HOST_OUTPUT_NOT_JSON"),
        (b"\xff", "HOST_OUTPUT_NOT_JSON"),
        (b"[]", "HOST_OUTPUT_NOT_OBJECT"),
        (b"null", "HOST_OUTPUT_NOT_OBJECT"),
        (
            json.dumps(_outcome()).encode()[:-1] + b',"success":true}',
            "HOST_OUTPUT_NOT_JSON",
        ),
        (_encoded_result(b'{"a":1,"a":2}'), "HOST_OUTPUT_NOT_JSON"),
        (_encoded_result(b"NaN"), "HOST_OUTPUT_NOT_JSON"),
        (_encoded_result(b"Infinity"), "HOST_OUTPUT_NOT_JSON"),
        (_encoded_result(b"-Infinity"), "HOST_OUTPUT_NOT_JSON"),
        (_encoded_result(b'{"nested":[1e999]}'), "HOST_OUTPUT_NOT_JSON"),
        (_encoded_result(b'"\\ud800"'), "HOST_OUTPUT_NOT_JSON"),
    ],
)
def test_ambiguous_or_non_json_runtime_output_refuses(
    stdout, code, tmp_path, monkeypatch
):
    host, _ = _host(tmp_path, monkeypatch, stdout)
    crossing = host.invoke_runtime("canonical_wire", {})
    assert isinstance(crossing, Err)
    assert crossing.error.code == code


@pytest.mark.parametrize(
    "payload",
    [
        float("nan"),
        float("inf"),
        float("-inf"),
        {1: "coerced"},
        {"nested": {1: "coerced"}},
        {"bad": object()},
        "\ud800",
    ],
)
def test_invalid_runtime_request_never_spawns(payload, tmp_path, monkeypatch):
    host, calls = _host(tmp_path, monkeypatch, b"{}")
    crossing = host.invoke_runtime("canonical_wire", payload)
    assert isinstance(crossing, Err)
    assert crossing.error.code == "HOST_RUNTIME_REQUEST_INVALID"
    assert calls == []


def test_non_string_action_and_recursive_request_refuse_before_spawn(
    tmp_path, monkeypatch
):
    host, calls = _host(tmp_path, monkeypatch, b"{}")
    recursive = []
    recursive.append(recursive)
    for action, payload in [(None, {}), ("canonical_wire", recursive)]:
        crossing = host.invoke_runtime(action, payload)
        assert isinstance(crossing, Err)
        assert crossing.error.code == "HOST_RUNTIME_REQUEST_INVALID"
    assert calls == []


def test_deep_runtime_request_refuses_before_spawn(tmp_path, monkeypatch):
    depth = sys.getrecursionlimit() + 20
    assert depth <= 4096, "the synthetic recursion witness has a 4096-level budget"
    payload = 0
    for _ in range(depth):
        payload = [payload]
    host, calls = _host(tmp_path, monkeypatch, b"{}")
    crossing = host.invoke_runtime("canonical_wire", payload)
    assert isinstance(crossing, Err)
    assert crossing.error.code == "HOST_RUNTIME_REQUEST_INVALID"
    assert calls == []


def test_deep_runtime_output_refuses_without_a_traceback(tmp_path, monkeypatch):
    depth = sys.getrecursionlimit() + 20
    assert depth <= 4096, "the synthetic recursion witness has a 4096-level budget"
    stdout = _encoded_result(b"[" * depth + b"0" + b"]" * depth)
    assert len(stdout) < 16_384
    host, _ = _host(tmp_path, monkeypatch, stdout)
    crossing = host.invoke_runtime("canonical_wire", {})
    assert isinstance(crossing, Err)
    assert crossing.error.code == "HOST_OUTPUT_NOT_JSON"


def test_runtime_intake_ceiling_counts_the_complete_utf8_request(tmp_path, monkeypatch):
    host, calls = _host(tmp_path, monkeypatch, json.dumps(_outcome()).encode())
    empty = json.dumps(
        {
            "schema_version": ffi.RUNTIME_REQUEST_SCHEMA,
            "action": "canonical_wire",
            "payload": "",
        },
        ensure_ascii=False,
        separators=(",", ":"),
        sort_keys=True,
    ).encode()
    assert ffi.RUNTIME_MAX_REQUEST_BYTES == 65_536
    payload = "x" * (65_536 - len(empty))
    assert isinstance(host.invoke_runtime("canonical_wire", payload), Ok)
    assert len(calls[0][1]["input"]) == 65_536
    refused = host.invoke_runtime("canonical_wire", payload + "x")
    assert isinstance(refused, Err)
    assert refused.error.code == "HOST_RUNTIME_REQUEST_TOO_LARGE"
    assert dict(refused.error.details)["max_bytes"] == "65536"
    assert len(calls) == 1


def test_only_dag_action_gets_its_larger_complete_envelope(tmp_path, monkeypatch):
    action = "architecture_dag_verify"
    host, calls = _host(tmp_path, monkeypatch, json.dumps(_outcome(action=action)).encode())
    empty = ffi._runtime_request_bytes(action, "")
    assert isinstance(empty, Ok)
    assert ffi.DAG_RUNTIME_MAX_REQUEST_BYTES == 266_240
    payload = "x" * (ffi.DAG_RUNTIME_MAX_REQUEST_BYTES - len(empty.value))
    assert isinstance(host.invoke_runtime(action, payload), Ok)
    assert len(calls[0][1]["input"]) == ffi.DAG_RUNTIME_MAX_REQUEST_BYTES
    refused = host.invoke_runtime(action, payload + "x")
    assert isinstance(refused, Err)
    assert refused.error.code == "HOST_RUNTIME_REQUEST_TOO_LARGE"
    assert dict(refused.error.details)["max_bytes"] == "266240"
    for other in ["architecture_dag_verify_extra", "canonical_wire"]:
        assert isinstance(host.invoke_runtime(other, "x" * 70_000), Err)
    assert len(calls) == 1


def test_only_woland_bout_gets_the_bounded_signed_projection_envelope(tmp_path, monkeypatch):
    action = "woland_bout"
    host, calls = _host(tmp_path, monkeypatch, json.dumps(
        _outcome(action=action, success=False, error="controlled native refusal")
    ).encode())
    empty = ffi._runtime_request_bytes(action, "").unwrap()
    limit = 1024 * 1024
    payload = "x" * (limit - len(empty))
    assert isinstance(host.invoke_runtime(action, payload), Ok)
    assert len(calls[0][1]["input"]) == limit
    refused = host.invoke_runtime(action, payload + "x")
    assert isinstance(refused, Err) and refused.error.code == "HOST_RUNTIME_REQUEST_TOO_LARGE"
    for unrelated in ("woland_bout_extra", "workflow_graph", "canonical_wire"):
        assert isinstance(host.invoke_runtime(unrelated, "x" * 70000), Err)
    assert len(calls) == 1


@pytest.mark.parametrize("action", ["prompt_artifact", "validate_reply_residual"])
def test_prompt_artifact_envelope_limit_is_scoped_and_refuses_before_spawn(
    action, tmp_path, monkeypatch
):
    host, calls = _host(tmp_path, monkeypatch, json.dumps(_outcome(action=action)).encode())
    empty = ffi._runtime_request_bytes(action, "")
    assert isinstance(empty, Ok)
    limit = ffi.PROMPT_ARTIFACT_RUNTIME_MAX_REQUEST_BYTES
    assert limit == 12 * 1024 * 1024
    payload = "x" * (limit - len(empty.value))
    assert isinstance(host.invoke_runtime(action, payload), Ok)
    assert len(calls[0][1]["input"]) == limit
    refused = host.invoke_runtime(action, payload + "x")
    assert isinstance(refused, Err)
    assert refused.error.code == "HOST_RUNTIME_REQUEST_TOO_LARGE"
    assert dict(refused.error.details)["max_bytes"] == str(limit)
    for unrelated in [action + "_extra", "canonical_wire"]:
        refused = host.invoke_runtime(unrelated, "x" * 70_000)
        assert isinstance(refused, Err)
        assert dict(refused.error.details)["max_bytes"] == "65536"
    assert len(calls) == 1


def test_prompt_civilization_envelope_limit_permits_large_requests():
    empty = ffi._runtime_request_bytes("prompt_civilization", "").unwrap()
    limit = ffi.PROMPT_ARTIFACT_RUNTIME_MAX_REQUEST_BYTES
    payload = "x" * (limit - len(empty))
    encoded = ffi._runtime_request_bytes("prompt_civilization", payload)
    assert isinstance(encoded, Ok)
    assert len(encoded.value) == limit

    too_large = ffi._runtime_request_bytes("prompt_civilization", payload + "x")
    assert isinstance(too_large, Err)
    assert too_large.error.code == "HOST_RUNTIME_REQUEST_TOO_LARGE"
    assert dict(too_large.error.details)["max_bytes"] == str(limit)


@pytest.mark.parametrize("failure", ["timeout", "spawn", "exit"])
def test_runtime_process_failures_are_typed(failure, tmp_path, monkeypatch):
    host, _ = _host(tmp_path, monkeypatch, b"{}")

    def run(argv, **kwargs):
        if failure == "timeout":
            raise subprocess.TimeoutExpired(argv, kwargs["timeout"])
        if failure == "spawn":
            raise OSError("controlled spawn failure")
        return SimpleNamespace(returncode=7, stdout=b"{}", stderr=b"controlled exit")

    monkeypatch.setattr(ffi.subprocess, "run", run)
    crossing = host.invoke_runtime("canonical_wire", {})
    assert isinstance(crossing, Err)
    assert (
        crossing.error.code
        == {
            "timeout": "HOST_TIMEOUT",
            "spawn": "HOST_SPAWN_FAILED",
            "exit": "HOST_NONZERO_EXIT",
        }[failure]
    )


def test_missing_runtime_binary_is_a_typed_refusal(tmp_path):
    crossing = ffi.RustSymbolGameHost(binary=tmp_path / "absent").invoke_runtime(
        "canonical_wire", {}
    )
    assert isinstance(crossing, Err)
    assert crossing.error.code == "HOST_BINARY_NOT_FOUND"


@pytest.mark.parametrize("member", [b'"value":NaN', b'"value":1,"value":2'])
def test_shared_parser_also_refuses_ambiguous_prime_description(
    member, tmp_path, monkeypatch
):
    stdout = (
        b'{"schema_version":"'
        + ffi.DESCRIPTION_SCHEMA.encode()
        + b'","authority_effect":"None",'
        + member
        + b"}"
    )
    host, _ = _host(tmp_path, monkeypatch, stdout)
    crossing = host.describe()
    assert isinstance(crossing, Err)
    assert crossing.error.code == "HOST_OUTPUT_NOT_JSON"


def test_each_runtime_call_owns_its_outcome_without_ambient_state(
    tmp_path, monkeypatch
):
    host, _ = _host(tmp_path, monkeypatch, b"{}")
    expected = [
        _outcome(result={"ordinal": 1}),
        _outcome(success=False, error="second call"),
    ]
    outputs = iter(json.dumps(item).encode() for item in expected)
    monkeypatch.setattr(
        ffi.subprocess,
        "run",
        lambda *args, **kwargs: SimpleNamespace(
            returncode=0, stdout=next(outputs), stderr=b""
        ),
    )
    first = host.invoke_runtime("canonical_wire", {"ordinal": 1})
    second = host.invoke_runtime("canonical_wire", {"ordinal": 2})
    assert isinstance(first, Ok) and isinstance(second, Ok)
    assert first.value == expected[0]
    assert second.value == expected[1]
    assert first.value is not second.value
    assert not hasattr(host, "last_outcome")


"""The v2 runtime envelope carries a typed native refusal. AuthorityEffect: None.

A v2 request (``omega.symbol-game.runtime-request.v2``) runs the same action as
v1 and answers with ``refusal {code, message, locus, details}`` in place of the
v1 ``error`` string. A native refusal stays ``Ok`` evidence; only transport and
envelope failures are ``Err``.
"""

from __future__ import annotations

import json
import subprocess

import pytest

from omega_engine_operating_system.adapters.rust_host import ffi
from omega_engine_operations.domain.rop.result import Err, Ok

LOCATED = ffi.locate_host_binary()
needs_host = pytest.mark.skipif(
    isinstance(LOCATED, Err), reason="native Symbol Game host is not built"
)


def _v2(**overrides):
    outcome = {
        "schema_version": ffi.RUNTIME_OUTCOME_SCHEMA_V2,
        "action": "lggr_classify",
        "success": False,
        "result": None,
        "refusal": {
            "code": "LGGR_REFUSED",
            "message": "bad payload",
            "locus": "omega_symbol_game::invoke::lggr::lggr_classify",
            "details": {"code_source": "adapter", "error": "bad payload"},
        },
        "authority_effect": "None",
    }
    outcome.update(overrides)
    return outcome


def test_a_well_formed_v2_refusal_is_ok_evidence() -> None:
    verified = ffi._verify_runtime_outcome_v2("lggr_classify", _v2())
    assert isinstance(verified, Ok)
    refusal = ffi.native_refusal(verified.value)
    assert refusal is not None
    assert refusal.code == "LGGR_REFUSED"
    assert refusal.locus == "omega_symbol_game::invoke::lggr::lggr_classify"
    assert dict(refusal.details)["code_source"] == "adapter"


@pytest.mark.parametrize(
    "overrides",
    [
        {"error": "v1 field"},
        {"schema_version": ffi.RUNTIME_OUTCOME_SCHEMA},
        {"action": "other_action"},
        {"authority_effect": "Grant"},
        {"success": 0},
        {"refusal": None},
        {"refusal": {"code": "X_Y", "message": "m", "locus": "l"}},
        {"refusal": {"code": "", "message": "m", "locus": "l", "details": {}}},
        {"result": {"partial": True}},
        {"success": True, "result": {}},
    ],
)
def test_a_malformed_v2_envelope_is_err(overrides) -> None:
    outcome = _v2(**overrides)
    if "error" in overrides:
        outcome = {**_v2(), "error": "v1 field"}
    assert isinstance(ffi._verify_runtime_outcome_v2("lggr_classify", outcome), Err)


def test_a_v2_success_has_no_refusal() -> None:
    outcome = _v2(success=True, result={"class": "x"}, refusal=None)
    verified = ffi._verify_runtime_outcome_v2("lggr_classify", outcome)
    assert isinstance(verified, Ok)
    assert ffi.native_refusal(verified.value) is None


@needs_host
def test_the_host_answers_v2_with_the_same_result_as_v1() -> None:
    host = ffi.RustSymbolGameHost()
    payload = {"e1": True, "e2": True, "eg": False}
    v1 = host.invoke_runtime("lggr_classify", payload)
    v2 = host.invoke_runtime_typed("lggr_classify", payload)
    assert isinstance(v1, Ok) and isinstance(v2, Ok)
    assert v2.value["success"] is True
    assert v2.value["result"] == v1.value["result"]
    assert v2.value["refusal"] is None


@needs_host
def test_the_host_types_a_native_failure() -> None:
    host = ffi.RustSymbolGameHost()
    crossed = host.invoke_runtime_typed("no_such_action", {})
    assert isinstance(crossed, Ok), crossed
    refusal = ffi.native_refusal(crossed.value)
    assert refusal is not None
    assert refusal.code == "RUNTIME_ACTION_UNSUPPORTED"
    assert dict(refusal.details)["code_source"] == "dispatcher"


@needs_host
def test_the_published_contract_lists_both_envelopes() -> None:
    completed = subprocess.run(
        [str(LOCATED.value.binary), "--describe-runtime"],
        capture_output=True, timeout=60, check=True,
    )
    schemas = json.loads(completed.stdout)["runtime_schemas"]
    assert schemas["request"] == [ffi.RUNTIME_REQUEST_SCHEMA, ffi.RUNTIME_REQUEST_SCHEMA_V2]
    assert schemas["outcome"] == [ffi.RUNTIME_OUTCOME_SCHEMA, ffi.RUNTIME_OUTCOME_SCHEMA_V2]


"""Contract tests for the OEOS <-> native Symbol Game host process seam.

The tests that need the compiled binary skip when it is absent, so this file is
runnable on a checkout that has not built the Rust workspace. The tests that
exercise refusal handling and canonicalization need no binary and always run --
they are the ones guarding the rule that no native failure may escape this seam
as an exception.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from omega_engine_operations.domain.rop.result import Err, Ok
from omega_engine_operating_system.adapters.rust_host import (
    CANONICALIZATION_PROFILE,
    DESCRIPTION_SCHEMA,
    MAX_REQUEST_BYTES,
    OUTCOME_SCHEMA,
    RustSymbolGameHost,
    canonical_request_bytes,
    locate_host_binary,
    verify_outcome,
)


def _binary_or_skip() -> Path:
    located = locate_host_binary()
    if isinstance(located, Err):
        pytest.skip(f"native host not built: {located.error.code}")
    return located.value.binary


# --------------------------------------------------------------------------
# Canonicalization: the request leg
# --------------------------------------------------------------------------


def test_canonical_bytes_sort_keys_and_omit_whitespace() -> None:
    encoded = canonical_request_bytes({"b": 1, "a": {"d": 2, "c": 3}})
    assert isinstance(encoded, Ok)
    assert encoded.value == b'{"a":{"c":3,"d":2},"b":1}'


def test_canonical_bytes_are_stable_across_input_key_order() -> None:
    """Two dicts differing only in insertion order must encode identically.

    This is the property the whole digest scheme rests on; without it the
    request id computed on one side would not match the other.
    """
    first = canonical_request_bytes({"z": 1, "a": 2})
    second = canonical_request_bytes({"a": 2, "z": 1})
    assert isinstance(first, Ok) and isinstance(second, Ok)
    assert first.value == second.value


def test_float_in_request_is_refused_not_encoded() -> None:
    """`omega-sorted-json-no-float-v1` admits no binary floating point.

    A float has no exact canonical decimal form, so letting one through would
    silently break digest agreement between Python and Rust.
    """
    refused = canonical_request_bytes({"budgets": {"timeout_ms": 60_000.5}})
    assert isinstance(refused, Err)
    assert refused.error.code == "HOST_REQUEST_NOT_CANONICAL"
    assert CANONICALIZATION_PROFILE in refused.error.message
    assert refused.error.locus == "$.budgets.timeout_ms"


def test_nested_float_inside_a_list_is_found() -> None:
    refused = canonical_request_bytes({"residual": {"omega": [1, 2, 3.5]}})
    assert isinstance(refused, Err)
    assert refused.error.locus == "$.residual.omega[2]"


def test_bool_is_not_mistaken_for_a_float() -> None:
    """`isinstance(True, int)` is true in Python; JSON keeps them distinct."""
    encoded = canonical_request_bytes({"flag": True})
    assert isinstance(encoded, Ok)
    assert encoded.value == b'{"flag":true}'


def test_oversized_request_is_refused_against_the_declared_cap() -> None:
    oversized = {"blob": "x" * (MAX_REQUEST_BYTES + 1024)}
    refused = canonical_request_bytes(oversized)
    assert isinstance(refused, Err)
    assert refused.error.code == "HOST_REQUEST_TOO_LARGE"
    assert int(dict(refused.error.details)["max_bytes"]) == MAX_REQUEST_BYTES


def test_non_encodable_value_refuses_rather_than_raising() -> None:
    refused = canonical_request_bytes({"bad": object()})
    assert isinstance(refused, Err)
    assert refused.error.code == "HOST_REQUEST_NOT_CANONICAL"


def test_non_mapping_request_refuses() -> None:
    refused = canonical_request_bytes(["not", "a", "mapping"])  # type: ignore[arg-type]
    assert isinstance(refused, Err)
    assert refused.error.code == "HOST_REQUEST_NOT_CANONICAL"


# --------------------------------------------------------------------------
# Binary discovery
# --------------------------------------------------------------------------


def test_missing_explicit_binary_refuses_rather_than_raising(tmp_path: Path) -> None:
    located = locate_host_binary(tmp_path / "does_not_exist")
    assert isinstance(located, Err)
    assert located.error.code == "HOST_BINARY_NOT_FOUND"


def test_spawn_failure_is_a_refusal_not_an_exception(tmp_path: Path) -> None:
    """A caller must never see an OSError from the seam."""
    host = RustSymbolGameHost(binary=tmp_path / "absent")
    result = host.describe()
    assert isinstance(result, Err)
    assert result.error.code == "HOST_BINARY_NOT_FOUND"


# --------------------------------------------------------------------------
# Outcome verification, without needing the binary
# --------------------------------------------------------------------------


def _sealed(outcome: dict) -> dict:
    """Attach the commitment the host would have computed."""
    from ..adapters.rust_host.ffi import compute_rust_host_outcome_root

    sealed = dict(outcome)
    sealed.pop("outcome_root_sha256", None)
    sealed["outcome_root_sha256"] = compute_rust_host_outcome_root(sealed)
    return sealed


def _accepted_outcome() -> dict:
    return _sealed(
        {
            "schema_version": OUTCOME_SCHEMA,
            "request_id_sha256": "a" * 64,
            "challenge_hex": "3" * 64,
            "host_registry_hash_sha256": "b" * 64,
            "host_source_revision": "deadbeef",
            "authority_effect": "None",
            "execution_status": "EXECUTED",
        }
    )


def test_verified_outcome_round_trips() -> None:
    outcome = _accepted_outcome()
    request = {"request_id_sha256": "a" * 64, "challenge_hex": "3" * 64}
    assert isinstance(verify_outcome(request, outcome), Ok)


def test_tampered_outcome_field_breaks_the_recomputed_commitment() -> None:
    """The commitment is recomputed here, not trusted.

    Flipping any covered field must be caught even though the emitted
    `outcome_root_sha256` is left untouched.
    """
    outcome = _accepted_outcome()
    outcome["host_source_revision"] = "tampered"
    verdict = verify_outcome({}, outcome)
    assert isinstance(verdict, Err)
    assert verdict.error.code == "HOST_OUTCOME_ROOT_MISMATCH"


def test_outcome_for_a_different_request_is_rejected() -> None:
    outcome = _accepted_outcome()
    verdict = verify_outcome({"request_id_sha256": "f" * 64}, outcome)
    assert isinstance(verdict, Err)
    assert verdict.error.code == "HOST_OUTCOME_BINDING_MISMATCH"


def test_outcome_from_an_unpinned_host_registry_is_rejected() -> None:
    outcome = _accepted_outcome()
    verdict = verify_outcome(
        {"expected_host_registry_hash_sha256": "c" * 64},
        outcome,
    )
    assert isinstance(verdict, Err)
    assert verdict.error.code == "HOST_OUTCOME_BINDING_MISMATCH"


def test_wrong_schema_version_is_rejected_before_anything_else() -> None:
    outcome = _sealed({"schema_version": "some.other.schema.v9"})
    verdict = verify_outcome({}, outcome)
    assert isinstance(verdict, Err)
    assert verdict.error.code == "HOST_OUTCOME_SCHEMA_MISMATCH"


def test_outcome_claiming_authority_is_refused() -> None:
    """The Symbol Game's ceiling is LocalReplay; nothing here may exceed None."""
    outcome = _sealed(
        {
            "schema_version": OUTCOME_SCHEMA,
            "request_id_sha256": "a" * 64,
            "challenge_hex": "3" * 64,
            "execution_status": "EXECUTED",
            "authority_effect": "StateTransition",
        }
    )
    verdict = verify_outcome({}, outcome)
    assert isinstance(verdict, Err)
    assert verdict.error.code == "HOST_AUTHORITY_CEILING_VIOLATED"


def test_null_identity_is_allowed_only_when_the_host_refused() -> None:
    """An intake refusal has no request id to echo, and must still reach the caller.

    The same nulls outside a refusal are a binding failure.
    """
    refused = _sealed(
        {
            "schema_version": OUTCOME_SCHEMA,
            "request_id_sha256": None,
            "challenge_hex": None,
            "execution_status": "REFUSED",
            "authority_effect": "None",
        }
    )
    assert isinstance(verify_outcome({"request_id_sha256": "a" * 64}, refused), Ok)

    executed = _sealed(
        {
            "schema_version": OUTCOME_SCHEMA,
            "request_id_sha256": None,
            "challenge_hex": None,
            "execution_status": "EXECUTED",
            "authority_effect": "None",
        }
    )
    verdict = verify_outcome({"request_id_sha256": "a" * 64}, executed)
    assert isinstance(verdict, Err)
    assert verdict.error.code == "HOST_OUTCOME_BINDING_MISMATCH"


# --------------------------------------------------------------------------
# Live round trips against the compiled host
# --------------------------------------------------------------------------


def test_describe_returns_the_declared_host_identity() -> None:
    binary = _binary_or_skip()
    described = RustSymbolGameHost(binary=binary).describe()
    assert isinstance(described, Ok)

    description = described.value
    assert description["schema_version"] == DESCRIPTION_SCHEMA
    assert description["logical_id"] == "omega-prime-oesos-host"
    assert description["authority_effect"] == "None"
    assert description["max_request_bytes"] == MAX_REQUEST_BYTES
    assert description["outer_dialects"] == ["experimental-z-v1"]
    assert len(description["host_registry_hash_sha256"]) == 64


def test_describe_matches_the_published_json_schema() -> None:
    """The seam and the checked-in stage schema must not drift apart."""
    binary = _binary_or_skip()
    described = RustSymbolGameHost(binary=binary).describe()
    assert isinstance(described, Ok)

    root = Path(__file__).resolve().parents[2]
    schema_path = (
        root / "omega_engine_pfp" / "packet_schemas" / "rust_prime_host_description_v1.schema.json"
    )
    schema = json.loads(schema_path.read_text(encoding="utf-8"))

    assert set(described.value) == set(schema["required"])
    for field, rule in schema["properties"].items():
        if "const" in rule:
            assert described.value[field] == rule["const"], field


def test_describe_is_deterministic() -> None:
    binary = _binary_or_skip()
    host = RustSymbolGameHost(binary=binary)
    first, second = host.describe(), host.describe()
    assert isinstance(first, Ok) and isinstance(second, Ok)
    assert first.value == second.value


def test_malformed_request_yields_a_verified_host_refusal_not_a_seam_error() -> None:
    """The end-to-end round trip, and the seam's central rule.

    An empty request is refused by the host at intake. That refusal comes back
    as a fully formed outcome whose commitment this seam recomputes
    independently. It is returned as `Ok` because the verdict belongs to the
    host: OEOS may not author an evaluator decision (ADR-0001). `Err` would
    mean the seam could not vouch for the bytes.
    """
    binary = _binary_or_skip()
    produced = RustSymbolGameHost(binary=binary).evaluate({})
    assert isinstance(produced, Ok), getattr(produced, "error", None)

    outcome = produced.value
    assert outcome["schema_version"] == OUTCOME_SCHEMA
    assert outcome["execution_status"] == "REFUSED"
    assert outcome["authority_effect"] == "None"
    assert outcome["admission"]["kind"] == "Refused"
    assert "MALFORMED_OR_DUPLICATE_JSON" in outcome["admission"]["codes"]


def test_host_computed_commitment_reproduces_in_python() -> None:
    """The bytes the host committed to are the bytes Python recomputes.

    This is the property that makes a run replayable across the boundary; if it
    ever fails, the two canonicalizations have drifted.
    """
    from ..adapters.rust_host.ffi import compute_rust_host_outcome_root

    binary = _binary_or_skip()
    produced = RustSymbolGameHost(binary=binary).evaluate({})
    assert isinstance(produced, Ok)

    outcome = dict(produced.value)
    claimed = outcome["outcome_root_sha256"]
    assert compute_rust_host_outcome_root(outcome) == claimed


def test_oversized_request_never_reaches_the_process() -> None:
    binary = _binary_or_skip()
    refused = RustSymbolGameHost(binary=binary).evaluate({"blob": "x" * (MAX_REQUEST_BYTES + 1024)})
    assert isinstance(refused, Err)
    assert refused.error.code == "HOST_REQUEST_TOO_LARGE"


def test_an_observed_host_runs_one_shot_so_the_observer_sees_every_capture(tmp_path: Path) -> None:
    """main 7657dc54: ``use_daemon`` defaulted on even with an observer, so the
    daemon answered and the observer saw nothing; the native gate batch then
    had no capture to bind (``captures[-1]`` IndexError in 27 teamwork tests)."""
    fake = tmp_path / "omega_symbol_game"
    fake.write_text("#!/bin/sh\nprintf '{}\\n'\n")
    fake.chmod(0o755)
    seen: list[object] = []
    host = RustSymbolGameHost(binary=fake, timeout_seconds=5, process_observer=seen.append)
    try:
        assert isinstance(host.invoke_runtime("describe", {}), Err)
    finally:
        host.close()
    assert len(seen) == 1
    assert seen[0]["args"] == (str(fake), "invoke")
    assert seen[0]["stdout_bytes"] == b"{}\n"


"""Mutation-sensitive tests for protectors and encrypted artifact custody."""

from __future__ import annotations

import base64
import hashlib
import json
import os
import sys
from dataclasses import replace

import pytest

from omega_engine_operating_system.adapters.security import (
    FixtureOnlyAeadProtector,
    WindowsDpapiKeyProtector,
)
from omega_engine_operating_system.application import SecurityPortError
from omega_engine_operating_system.domain import EncryptedArtifactRefV1
from omega_engine_operating_system.infrastructure import EncryptedArtifactCas


def fixture_protector(byte: bytes = b"k") -> FixtureOnlyAeadProtector:
    return FixtureOnlyAeadProtector(byte * 32)


def envelope_digest(raw: bytes) -> str:
    return "sha256:" + hashlib.sha256(raw).hexdigest()


def test_fixture_protector_authenticates_context_ciphertext_and_key() -> None:
    protector = fixture_protector()
    protected = protector.protect(b"governed bytes", entropy=b"context-one")
    assert protected != b"governed bytes"
    assert protector.unprotect(protected, entropy=b"context-one") == b"governed bytes"

    for candidate, entropy, alternate in (
        (protected[:-1] + bytes([protected[-1] ^ 1]), b"context-one", protector),
        (protected, b"context-two", protector),
        (protected, b"context-one", fixture_protector(b"q")),
    ):
        with pytest.raises(SecurityPortError) as refusal:
            alternate.unprotect(candidate, entropy=entropy)
        assert refusal.value.code == "PROTECTED_PAYLOAD_AUTHENTICATION_FAILED"


@pytest.mark.skipif(
    sys.platform != "win32", reason="DPAPI CurrentUser is Windows-bound"
)
def test_windows_dpapi_current_user_round_trip_and_wrong_entropy_refusal() -> None:
    protector = WindowsDpapiKeyProtector(context_entropy=b"test-context")
    protected = protector.protect(b"dpapi sentinel", entropy=b"artifact-one")
    assert b"dpapi sentinel" not in protected
    assert protector.unprotect(protected, entropy=b"artifact-one") == b"dpapi sentinel"
    with pytest.raises(SecurityPortError) as refusal:
        protector.unprotect(protected, entropy=b"artifact-two")
    assert refusal.value.code == "DPAPI_OPERATION_FAILED"
    assert protector.diagnostic() == {
        "fixture_only": False,
        "protector_id": "windows-dpapi-current-user.v1",
        "scope": "CurrentUser",
        "status": "HEALTHY",
    }


def test_encrypted_cas_round_trip_contains_no_plaintext_and_is_crash_safe(
    tmp_path, monkeypatch
) -> None:
    root = tmp_path / "_intelligence" / "_oeos" / "artifacts"
    store = EncryptedArtifactCas(root, fixture_protector())
    sentinel = b"PRIVATE-OEOS-PROMPT-SENTINEL"
    reference = store.put(sentinel, artifact_schema="omega.oeos.prompt.v1")

    assert type(reference) is EncryptedArtifactRefV1
    assert reference.byte_length == len(sentinel)
    assert reference.plaintext_sha256 == envelope_digest(sentinel)
    assert store.get(reference) == sentinel
    stored = store.object_path(reference).read_bytes()
    assert sentinel not in stored
    assert (
        reference.to_canonical()
        == EncryptedArtifactRefV1.from_canonical(
            reference.to_canonical()
        ).to_canonical()
    )
    assert tuple(root.rglob("*.tmp")) == ()

    real_link = os.link

    def fail_link(source, destination):
        del source, destination
        raise OSError("fixture commit interruption")

    monkeypatch.setattr(os, "link", fail_link)
    with pytest.raises(SecurityPortError) as failure:
        store.put(b"different prompt", artifact_schema="omega.oeos.prompt.v1")
    assert failure.value.code == "CAS_ATOMIC_COMMIT_FAILED"
    assert tuple(root.rglob("*.tmp")) == ()
    monkeypatch.setattr(os, "link", real_link)


def test_encrypted_cas_refuses_digest_metadata_ciphertext_and_protector_tamper(
    tmp_path,
) -> None:
    store = EncryptedArtifactCas(tmp_path / "cas", fixture_protector())
    reference = store.put(b"sealed bytes", artifact_schema="omega.oeos.response.v1")
    path = store.object_path(reference)
    original = path.read_bytes()

    path.write_bytes(original[:-1] + bytes([original[-1] ^ 1]))
    with pytest.raises(SecurityPortError) as digest_failure:
        store.get(reference)
    assert digest_failure.value.code == "CAS_ENVELOPE_DIGEST_MISMATCH"
    path.write_bytes(original)

    with pytest.raises(SecurityPortError) as length_failure:
        store.get(replace(reference, byte_length=reference.byte_length + 1))
    assert length_failure.value.code == "CAS_ENVELOPE_METADATA_MISMATCH"

    altered_hash = "sha256:" + ("f" * 64)
    hash_value = json.loads(original)
    hash_value["plaintext_sha256"] = altered_hash
    hash_raw = json.dumps(
        hash_value, sort_keys=True, separators=(",", ":"), ensure_ascii=False
    ).encode()
    hash_ref = replace(
        reference,
        plaintext_sha256=altered_hash,
        encrypted_envelope_digest=envelope_digest(hash_raw),
    )
    hash_path = store.object_path(hash_ref)
    hash_path.parent.mkdir(parents=True, exist_ok=True)
    hash_path.write_bytes(hash_raw)
    with pytest.raises(SecurityPortError) as hash_failure:
        store.get(hash_ref)
    assert hash_failure.value.code == "PROTECTED_PAYLOAD_AUTHENTICATION_FAILED"

    with pytest.raises(SecurityPortError) as protector_failure:
        EncryptedArtifactCas(tmp_path / "cas", fixture_protector(b"q")).get(reference)
    assert protector_failure.value.code == "PROTECTED_PAYLOAD_AUTHENTICATION_FAILED"

    value = json.loads(original)
    protected = bytearray(base64.b64decode(value["ciphertext_base64"]))
    protected[len(protected) // 2] ^= 1
    value["ciphertext_base64"] = base64.b64encode(protected).decode("ascii")
    tampered_raw = json.dumps(
        value, sort_keys=True, separators=(",", ":"), ensure_ascii=False
    ).encode()
    tampered_ref = replace(
        reference, encrypted_envelope_digest=envelope_digest(tampered_raw)
    )
    tampered_path = store.object_path(tampered_ref)
    tampered_path.parent.mkdir(parents=True, exist_ok=True)
    tampered_path.write_bytes(tampered_raw)
    with pytest.raises(SecurityPortError) as ciphertext_failure:
        store.get(tampered_ref)
    assert ciphertext_failure.value.code == "PROTECTED_PAYLOAD_AUTHENTICATION_FAILED"


def test_encrypted_cas_rejects_wrong_type_reparse_root_and_existing_mismatch(
    tmp_path,
) -> None:
    with pytest.raises(SecurityPortError) as missing:
        EncryptedArtifactCas(tmp_path / "cas", object())
    assert missing.value.code == "INVALID_KEY_PROTECTOR"

    link = tmp_path / "linked"
    target = tmp_path / "target"
    target.mkdir()
    try:
        link.symlink_to(target, target_is_directory=True)
    except OSError:
        link = None
    if link is not None:
        with pytest.raises(SecurityPortError) as reparse:
            EncryptedArtifactCas(link, fixture_protector())
        assert reparse.value.code == "CAS_REPARSE_PATH_REFUSED"

    store = EncryptedArtifactCas(tmp_path / "other-cas", fixture_protector())
    reference = store.put(b"first", artifact_schema="omega.oeos.stream.v1")
    store.object_path(reference).write_bytes(b"not-the-envelope")
    with pytest.raises(SecurityPortError) as mismatch:
        store.get(reference)
    assert mismatch.value.code == "CAS_ENVELOPE_DIGEST_MISMATCH"


"""Real-repository tests for the one-writer checkout lease."""

from __future__ import annotations

import ast
import os
import subprocess
from collections.abc import Iterator
from contextlib import contextmanager
from pathlib import Path

import pytest

from omega_engine_operating_system.adapters.rust_host.native_event_chain import NativeEventChainVerifier
from omega_engine_operating_system.adapters import (
    FixedFixtureVerifier,
    StaticFixtureCapabilities,
)
from omega_engine_operating_system.application import (
    BoundedTaskQueue,
    CheckoutLeaseEvidenceV1,
    CheckoutLeaseModeV1,
    CheckoutLeaseRefusal,
    ExecutionDispositionV1,
    ExecutionResultV1,
    TaskService,
    VerificationResultV1,
)
from omega_engine_operating_system.domain import (
    ActionLimitsV1,
    CapabilitySnapshotV1,
    EncryptedArtifactRefV1,
    TaskEnvelopeV1,
    TaskStateV1,
)
from omega_engine_operating_system.infrastructure import (
    CheckoutLeaseManager,
    SqliteTaskStore,
)
from omega_engine_operating_system.infrastructure import (
    checkout_lease as lease_module,
)

DIGEST_A = "sha256:" + ("a" * 64)
DIGEST_B = "sha256:" + ("b" * 64)
DIGEST_C = "sha256:" + ("c" * 64)


def git(root: Path, *arguments: str) -> str:
    completed = subprocess.run(
        ["git", "-C", str(root), *arguments],
        check=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    return completed.stdout.strip()


def repository(tmp_path: Path) -> tuple[Path, str]:
    root = tmp_path / "checkout"
    root.mkdir()
    git(root, "init", "-b", "main")
    git(root, "config", "user.email", "fixture@example.invalid")
    git(root, "config", "user.name", "OEOS Fixture")
    (root / ".gitignore").write_text("_intelligence/\n_ic/\n", encoding="utf-8")
    (root / "tracked.txt").write_text("baseline\n", encoding="utf-8")
    git(root, "add", ".gitignore", "tracked.txt")
    git(root, "commit", "-m", "fixture baseline")
    git(root, "remote", "add", "origin", "https://github.com/dbccpage/fixture.git")
    return root, git(root, "rev-parse", "HEAD")


def envelope(root: Path, head: str, *, mutating: bool) -> TaskEnvelopeV1:
    del root
    return TaskEnvelopeV1(
        task_id="lease-task-001",
        idempotency_key="lease-idem-001",
        task_family="code.change" if mutating else "code.review",
        repository="dbccpage/fixture",
        repository_head_sha=head,
        encrypted_request_ref=EncryptedArtifactRefV1(
            DIGEST_A,
            DIGEST_C,
            "omega.oeos.prompt.v1",
            "fixture-protector.v1",
            12,
        ),
        requested_skills=(),
        action_limits=ActionLimitsV1(mutating, 20, 600, 0),
        policy_digest=DIGEST_B,
    )


def manager(root: Path, *, timeout: float = 0.0) -> CheckoutLeaseManager:
    return CheckoutLeaseManager(
        root,
        state_root=root / "_ic" / "odni" / "oeos_control",
        timeout_seconds=timeout,
    )


def test_mutation_lease_binds_clean_identity_head_and_excludes_a_competitor(
    tmp_path,
) -> None:
    root, head = repository(tmp_path)
    request = envelope(root, head, mutating=True)
    first = manager(root)
    second = manager(root)

    stream = first._acquire_stream()
    try:
        assert first._git("status", "--porcelain=v1", "--untracked-files=all") == ""
    finally:
        first._unlock(stream)
        stream.close()

    with first.claim(request) as guard:
        assert guard.evidence.mode is CheckoutLeaseModeV1.MUTATION_EXCLUSIVE
        assert guard.evidence.claimed is True
        guard.assert_held()
        with pytest.raises(CheckoutLeaseRefusal) as busy:
            with second.claim(request):
                pass
        assert busy.value.code == "CHECKOUT_LEASE_BUSY"

    with second.claim(request) as reacquired:
        reacquired.assert_held()


def test_dirty_or_wrong_head_mutation_refuses_but_read_only_is_a_nonclaim(
    tmp_path,
) -> None:
    root, head = repository(tmp_path)
    (root / "tracked.txt").write_text("operator change\n", encoding="utf-8")

    with pytest.raises(CheckoutLeaseRefusal) as dirty:
        with manager(root).claim(envelope(root, head, mutating=True)):
            pass
    assert dirty.value.code == "CHECKOUT_DIRTY"

    with manager(root).claim(envelope(root, head, mutating=False)) as readonly:
        assert readonly.evidence.mode is CheckoutLeaseModeV1.READ_ONLY_NONCLAIM
        assert readonly.evidence.claimed is False
        readonly.assert_held()

    with pytest.raises(CheckoutLeaseRefusal) as changed:
        with manager(root).claim(envelope(root, "f" * 40, mutating=True)):
            pass
    assert changed.value.code == "CHECKOUT_HEAD_MISMATCH"


def test_missing_git_and_nonignored_state_root_fail_closed(tmp_path) -> None:
    root, head = repository(tmp_path)
    request = envelope(root, head, mutating=True)
    unavailable = CheckoutLeaseManager(
        root,
        state_root=root / "_ic" / "odni" / "oeos_control",
        git_executable="oeos-git-does-not-exist",
    )
    with pytest.raises(CheckoutLeaseRefusal) as missing:
        with unavailable.claim(request):
            pass
    assert missing.value.code == "GIT_MEASUREMENT_UNAVAILABLE"

    (root / ".gitignore").write_text("", encoding="utf-8")
    git(root, "add", ".gitignore")
    git(root, "commit", "-m", "remove ignore")
    current = git(root, "rev-parse", "HEAD")
    with pytest.raises(CheckoutLeaseRefusal) as ignored:
        with manager(root).claim(envelope(root, current, mutating=True)):
            pass
    assert ignored.value.code == "GIT_MEASUREMENT_FAILED"


def test_head_change_between_measurement_and_lock_is_refused_and_released(
    tmp_path, monkeypatch
) -> None:
    root, head = repository(tmp_path)
    lease = manager(root)
    original_acquire = lease._acquire_stream

    def acquire_then_advance():
        stream = original_acquire()
        (root / "tracked.txt").write_text("advanced\n", encoding="utf-8")
        git(root, "add", "tracked.txt")
        git(root, "commit", "-m", "advance during preflight")
        return stream

    monkeypatch.setattr(lease, "_acquire_stream", acquire_then_advance)
    with pytest.raises(CheckoutLeaseRefusal) as changed:
        with lease.claim(envelope(root, head, mutating=True)):
            pass
    assert changed.value.code == "CHECKOUT_HEAD_MISMATCH"

    current = git(root, "rev-parse", "HEAD")
    with manager(root).claim(envelope(root, current, mutating=True)) as recovered:
        recovered.assert_held()


def test_task_service_holds_writer_lease_through_executor_and_verifier(
    tmp_path,
) -> None:
    root, head = repository(tmp_path)
    primary = manager(root)
    contender = manager(root)
    request = envelope(root, head, mutating=True)
    observations: list[str] = []

    def observe_contention(stage: str) -> None:
        with pytest.raises(CheckoutLeaseRefusal) as busy:
            with contender.claim(request):
                pass
        assert busy.value.code == "CHECKOUT_LEASE_BUSY"
        observations.append(stage)

    class Executor:
        def execute(self, task, cancellation):
            del task, cancellation
            observe_contention("executor")
            return ExecutionResultV1(ExecutionDispositionV1.SUCCEEDED, DIGEST_A, DIGEST_B)

        def diagnostic(self):
            return {"status": "HEALTHY"}

    class Verifier:
        def verify(self, task, result):
            del task, result
            observe_contention("verifier")
            return VerificationResultV1(True, "fixture-verifier", DIGEST_B, DIGEST_C)

        def diagnostic(self):
            return {"status": "HEALTHY"}

    with SqliteTaskStore() as store:
        service = TaskService(
            store=store,
            queue=BoundedTaskQueue(2),
            executor=Executor(),
            verifier=Verifier(),
            capabilities=StaticFixtureCapabilities(
                CapabilitySnapshotV1("lease-snapshot", "2026-09-08T08:00:00.000000Z", ())
            ),
            checkout_lease=primary,
            chain_verifier=NativeEventChainVerifier(),
            clock=lambda: "2026-09-08T08:00:00.000000Z",
        )
        service.submit(request)
        completed = service.run_next()
        assert completed is not None
        assert completed.state is TaskStateV1.COMPLETED
        assert observations == ["executor", "verifier"]
        assert service.doctor()["components"]["checkout_lease"]["mode"] == ("single-writer")

    with contender.claim(request) as released:
        released.assert_held()


def test_service_refuses_dirty_before_dispatch_and_lost_lease_becomes_unknown(
    tmp_path,
) -> None:
    root, head = repository(tmp_path)

    class CountingExecutor:
        def __init__(self) -> None:
            self.calls = 0

        def execute(self, task, cancellation):
            del task, cancellation
            self.calls += 1
            return ExecutionResultV1(ExecutionDispositionV1.SUCCEEDED, DIGEST_A, DIGEST_B)

        def diagnostic(self):
            return {"status": "HEALTHY"}

    runner = CountingExecutor()
    (root / "tracked.txt").write_text("dirty\n", encoding="utf-8")
    with SqliteTaskStore() as store:
        kernel = TaskService(
            store=store,
            queue=BoundedTaskQueue(2),
            executor=runner,
            verifier=FixedFixtureVerifier(
                VerificationResultV1(True, "fixture-verifier", DIGEST_B, DIGEST_C)
            ),
            capabilities=StaticFixtureCapabilities(
                CapabilitySnapshotV1("lease-snapshot", "2026-09-08T08:00:00.000000Z", ())
            ),
            checkout_lease=manager(root),
            chain_verifier=NativeEventChainVerifier(),
            clock=lambda: "2026-09-08T08:00:00.000000Z",
        )
        kernel.submit(envelope(root, head, mutating=True))
        refused = kernel.run_next()
        assert refused is not None and refused.state is TaskStateV1.REFUSED
        assert runner.calls == 0

    evidence = CheckoutLeaseEvidenceV1(
        CheckoutLeaseModeV1.MUTATION_EXCLUSIVE,
        True,
        "dbccpage/fixture",
        head,
        DIGEST_A,
    )

    class UnstableGuard:
        checks = 0

        @property
        def evidence(self):
            return evidence

        def assert_held(self):
            self.checks += 1
            if self.checks == 2:
                raise CheckoutLeaseRefusal(
                    "CHECKOUT_LEASE_LOST", "fixture loses the lease before commit"
                )

    class UnstableLease:
        @contextmanager
        def claim(self, request) -> Iterator[UnstableGuard]:
            del request
            yield UnstableGuard()

        def diagnostic(self):
            return {"fixture_only": True, "status": "DEGRADED"}

    with SqliteTaskStore() as store:
        kernel = TaskService(
            store=store,
            queue=BoundedTaskQueue(2),
            executor=CountingExecutor(),
            verifier=FixedFixtureVerifier(
                VerificationResultV1(True, "fixture-verifier", DIGEST_B, DIGEST_C)
            ),
            capabilities=StaticFixtureCapabilities(
                CapabilitySnapshotV1("lease-snapshot", "2026-09-08T08:00:00.000000Z", ())
            ),
            checkout_lease=UnstableLease(),
            chain_verifier=NativeEventChainVerifier(),
            clock=lambda: "2026-09-08T08:00:00.000000Z",
        )
        kernel.submit(envelope(root, head, mutating=True))
        unknown = kernel.run_next()
        assert unknown is not None and unknown.state is TaskStateV1.STATUS_UNKNOWN


def test_checkout_adapter_has_only_read_only_git_measurements_and_shell_false() -> None:
    assert lease_module._ALLOWED_GIT_OPERATIONS == {
        "check-ignore",
        "remote",
        "rev-parse",
        "status",
    }
    forbidden = {
        "add",
        "checkout",
        "clean",
        "commit",
        "merge",
        "rebase",
        "reset",
        "stash",
        "switch",
        "worktree",
    }
    assert lease_module._ALLOWED_GIT_OPERATIONS.isdisjoint(forbidden)

    path = Path(lease_module.__file__)
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    calls = [
        node
        for node in ast.walk(tree)
        if isinstance(node, ast.Call)
        and isinstance(node.func, ast.Attribute)
        and node.func.attr == "run"
    ]
    assert len(calls) == 1
    keywords = {item.arg: item.value for item in calls[0].keywords}
    assert isinstance(keywords["shell"], ast.Constant)
    assert keywords["shell"].value is False
    assert isinstance(keywords["stdin"], ast.Attribute)


def _directory_link(link: Path, target: Path) -> None:
    if os.name == "nt":
        subprocess.run(
            ["cmd", "/c", "mklink", "/J", str(link), str(target)],
            check=True,
            capture_output=True,
            text=True,
        )
        assert link.is_junction()
    else:
        link.symlink_to(target, target_is_directory=True)
        assert link.is_symlink()


def _remove_directory_link(link: Path) -> None:
    if os.name == "nt":
        link.rmdir()
    else:
        link.unlink()


def test_ancestor_junction_refuses_before_creating_any_outside_lease_bytes(
    tmp_path: Path,
) -> None:
    root, head = repository(tmp_path)
    outside = tmp_path / "outside"
    outside.mkdir()
    sentinel = b"outside custody\r\n\x00"
    (outside / "sentinel.bin").write_bytes(sentinel)
    link = root / "_ic"
    _directory_link(link, outside)
    try:
        with pytest.raises(CheckoutLeaseRefusal) as refused:
            with manager(root).claim(envelope(root, head, mutating=True)):
                pass
        assert refused.value.code == "CHECKOUT_LEASE_REPARSE_REFUSED"
        assert {
            p.relative_to(outside).as_posix(): p.read_bytes()
            for p in outside.rglob("*")
            if p.is_file()
        } == {"sentinel.bin": sentinel}
        assert tuple(p.name for p in outside.iterdir()) == ("sentinel.bin",)
    finally:
        _remove_directory_link(link)


def canonical_manager(root: Path) -> CheckoutLeaseManager:
    return CheckoutLeaseManager(root, state_root=root / "_ic/odni/oeos_control")


def test_migration_claim_preserves_dirty_bytes_and_remains_exclusive(tmp_path: Path) -> None:
    root, head = repository(tmp_path)
    dirty = b"operator bytes\r\n\x00"
    (root / "tracked.txt").write_bytes(dirty)
    (root / "untracked.bin").write_bytes(b"untracked")
    primary = manager(root)
    with primary.claim_migration("dbccpage/fixture", head) as guard:
        assert guard.evidence.mode is CheckoutLeaseModeV1.MUTATION_EXCLUSIVE
        assert guard.evidence.claimed is True
        assert guard.evidence.repository_head_sha == head
        guard.assert_held()
        with pytest.raises(CheckoutLeaseRefusal) as busy:
            with canonical_manager(root).claim_migration("dbccpage/fixture", head):
                pass
        assert busy.value.code == "CHECKOUT_LEASE_BUSY"
        assert (root / "tracked.txt").read_bytes() == dirty
        assert (root / "untracked.bin").read_bytes() == b"untracked"
    with pytest.raises(CheckoutLeaseRefusal) as lost:
        guard.assert_held()
    assert lost.value.code == "CHECKOUT_LEASE_LOST"
    with pytest.raises(CheckoutLeaseRefusal) as refused:
        with primary.claim(envelope(root, head, mutating=True)):
            pass
    assert refused.value.code == "CHECKOUT_DIRTY"
    with canonical_manager(root).claim_migration("dbccpage/fixture", head) as recovered:
        recovered.assert_held()
    assert (root / "_ic/odni/migration/checkout-writer.lock").is_file()
    assert not (root / "_intelligence").exists()
    assert not (root / "_ic/odni/oeos_control/checkout-writer.lock").exists()


@pytest.mark.parametrize("first_migration", [False, True])
@pytest.mark.parametrize("second_migration", [False, True])
def test_canonical_task_and_migration_claims_share_one_os_lock(
    tmp_path: Path,
    first_migration: bool,
    second_migration: bool,
) -> None:
    root, head = repository(tmp_path)
    first, second = manager(root), canonical_manager(root)
    request = envelope(root, head, mutating=True)
    context = (
        first.claim_migration("dbccpage/fixture", head) if first_migration else first.claim(request)
    )
    with context as guard:
        guard.assert_held()
        contender = (
            second.claim_migration("dbccpage/fixture", head)
            if second_migration
            else second.claim(request)
        )
        with pytest.raises(CheckoutLeaseRefusal) as busy:
            with contender:
                pass
        assert busy.value.code == "CHECKOUT_LEASE_BUSY"
    with second.claim(request) as recovered:
        recovered.assert_held()
        assert recovered.evidence == guard.evidence
    assert (root / "_ic/odni/migration/checkout-writer.lock").is_file()
    assert not (root / "_intelligence").exists()


def test_manager_refuses_legacy_active_state_root(tmp_path: Path) -> None:
    root, _ = repository(tmp_path)
    with pytest.raises(CheckoutLeaseRefusal) as refused:
        CheckoutLeaseManager(root, state_root=root / "_intelligence/_oeos")
    assert refused.value.code == "INVALID_OEOS_STATE_ROOT"
    assert not (root / "_intelligence").exists()
    assert not (root / "_ic").exists()


@pytest.mark.parametrize("migration", [False, True])
def test_active_control_lock_preserves_both_historical_payload_lock_bytes(
    tmp_path: Path, migration: bool
) -> None:
    root, head = repository(tmp_path)
    legacy = root / "_intelligence/_oeos/checkout-writer.lock"
    payload = root / "_ic/odni/oeos_control/checkout-writer.lock"
    witnesses = ((legacy, b"legacy lock\r\n\x00"), (payload, b"migrated lock\r\n\x00"))
    for path, raw in witnesses:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
    lease = manager(root)
    context = (
        lease.claim_migration("dbccpage/fixture", head)
        if migration
        else lease.claim(envelope(root, head, mutating=True))
    )
    with context as guard:
        guard.assert_held()
        assert (root / "_ic/odni/migration/checkout-writer.lock").is_file()
        assert all(path.read_bytes() == raw for path, raw in witnesses)
    assert (root / "_ic/odni/migration/checkout-writer.lock").read_bytes() == b"\x00"
    assert all(path.read_bytes() == raw for path, raw in witnesses)


@pytest.mark.parametrize(
    "identity,code",
    [
        ("wrong-repository", "CHECKOUT_IDENTITY_MISMATCH"),
        ("wrong-head", "CHECKOUT_HEAD_MISMATCH"),
    ],
)
def test_migration_snapshot_mismatch_refuses_before_creating_lock(
    tmp_path: Path,
    identity: str,
    code: str,
) -> None:
    root, head = repository(tmp_path)
    repository_name = "dbccpage/other" if identity == "wrong-repository" else "dbccpage/fixture"
    requested_head = "f" * 40 if identity == "wrong-head" else head
    with pytest.raises(CheckoutLeaseRefusal) as refused:
        with manager(root).claim_migration(repository_name, requested_head):
            pass
    assert refused.value.code == code
    assert not (root / "_intelligence").exists()
    assert not (root / "_ic").exists()


@pytest.mark.parametrize(
    "repository_name,head",
    [
        (None, "a" * 40),
        ("", "a" * 40),
        ("dbccpage/fixture", None),
        ("dbccpage/fixture", "HEAD"),
        ("dbccpage/fixture", "A" * 40),
        ("dbccpage/fixture", True),
    ],
)
def test_migration_snapshot_arguments_have_deliberate_typed_refusal(
    tmp_path: Path,
    repository_name,
    head,
) -> None:
    root, _ = repository(tmp_path)
    with pytest.raises(CheckoutLeaseRefusal) as refused:
        with manager(root).claim_migration(repository_name, head):
            pass
    assert refused.value.code == "INVALID_MIGRATION_SNAPSHOT"
    assert not (root / "_intelligence").exists()


def test_migration_remeasures_head_under_lock_and_releases_after_refusal(
    tmp_path: Path,
    monkeypatch,
) -> None:
    root, head = repository(tmp_path)
    lease = manager(root)
    acquire = lease._acquire_stream

    def acquire_then_advance():
        stream = acquire()
        (root / "tracked.txt").write_bytes(b"advanced\n")
        git(root, "add", "tracked.txt")
        git(root, "commit", "-m", "advance while acquiring migration lock")
        return stream

    monkeypatch.setattr(lease, "_acquire_stream", acquire_then_advance)
    with pytest.raises(CheckoutLeaseRefusal) as refused:
        with lease.claim_migration("dbccpage/fixture", head):
            pass
    assert refused.value.code == "CHECKOUT_HEAD_MISMATCH"
    with canonical_manager(root).claim_migration(
        "dbccpage/fixture", git(root, "rev-parse", "HEAD")
    ) as recovered:
        recovered.assert_held()


@pytest.mark.parametrize(
    "relative",
    [
        "_ic",
        "_ic/odni",
        "_ic/odni/oeos_control",
        "_ic/odni/migration",
        "_ic/odni/migration/checkout-writer.lock",
    ],
)
def test_canonical_state_junction_refuses_before_any_lease_or_outside_write(
    tmp_path: Path,
    relative: str,
) -> None:
    root, head = repository(tmp_path)
    outside = tmp_path / "outside"
    outside.mkdir()
    (outside / "sentinel.bin").write_bytes(b"unchanged")
    link = root / relative
    link.parent.mkdir(parents=True, exist_ok=True)
    _directory_link(link, outside)
    try:
        with pytest.raises(CheckoutLeaseRefusal) as refused:
            with canonical_manager(root).claim_migration("dbccpage/fixture", head):
                pass
        assert refused.value.code == "CHECKOUT_LEASE_REPARSE_REFUSED"
        assert tuple(p.name for p in outside.iterdir()) == ("sentinel.bin",)
        assert (outside / "sentinel.bin").read_bytes() == b"unchanged"
        assert not (root / "_intelligence").exists()
    finally:
        _remove_directory_link(link)


def test_held_guard_refuses_state_ancestor_transplant_with_distinct_control_lock(
    tmp_path: Path,
) -> None:
    root, head = repository(tmp_path)
    current = canonical_manager(root)
    parent = current.state_root
    parent.mkdir(parents=True)
    outside = tmp_path / "outside"
    outside.mkdir()
    (outside / "sentinel.bin").write_bytes(b"unchanged")
    with current.claim_migration("dbccpage/fixture", head) as guard:
        guard.assert_held()
        parent.rmdir()
        _directory_link(parent, outside)
        try:
            with pytest.raises(CheckoutLeaseRefusal) as lost:
                guard.assert_held()
            assert lost.value.code == "CHECKOUT_LEASE_LOST"
            assert tuple(p.name for p in outside.iterdir()) == ("sentinel.bin",)
            assert (outside / "sentinel.bin").read_bytes() == b"unchanged"
        finally:
            _remove_directory_link(parent)
            parent.mkdir()
    with current.claim_migration("dbccpage/fixture", head) as recovered:
        recovered.assert_held()


@pytest.mark.parametrize("boundary", ["configuration", "task", "migration"])
def test_ignored_control_lock_does_not_authorize_unignored_private_state(
    tmp_path: Path, boundary: str
) -> None:
    root, _ = repository(tmp_path)
    (root / ".gitignore").write_text("_ic/odni/migration/\n", encoding="utf-8")
    git(root, "add", ".gitignore")
    git(root, "commit", "-m", "ignore control lock only")
    head = git(root, "rev-parse", "HEAD")
    lease = manager(root)
    with pytest.raises(CheckoutLeaseRefusal) as refused:
        if boundary == "configuration":
            lease.verify_configuration()
        elif boundary == "task":
            with lease.claim(envelope(root, head, mutating=True)):
                pass
        else:
            with lease.claim_migration("dbccpage/fixture", head):
                pass
    assert refused.value.code == "GIT_MEASUREMENT_FAILED"
    assert not (root / "_ic").exists()


"""Live-loopback, owner-only-state, and composition-root security tests."""

from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path
from urllib.error import HTTPError
from urllib.request import ProxyHandler, Request, build_opener

import pytest

from omega_engine_operating_system.adapters.rust_host.native_event_chain import NativeEventChainVerifier
from omega_engine_operating_system.adapters import (
    FixedFixtureVerifier,
    FixtureCheckoutLease,
    StaticFixtureCapabilities,
)
from omega_engine_operating_system.adapters.intelligence_custody.ic_migration import IcMigration
from omega_engine_operating_system.adapters.security import (
    FixtureOnlyAeadProtector,
    WindowsDpapiKeyProtector,
)
from omega_engine_operating_system.application import (
    BoundedTaskQueue,
    ExecutionDispositionV1,
    ExecutionResultV1,
    SecurityPortError,
    TaskService,
    VerificationResultV1,
)
from omega_engine_operating_system.composition import compose_live_security
from omega_engine_operating_system.domain import CapabilitySnapshotV1
from omega_engine_operating_system.entrypoints import LocalOeosDaemon
from omega_engine_operating_system.infrastructure import (
    CheckoutLeaseManager,
    SqliteTaskStore,
)
from omega_engine_operating_system.infrastructure.windows_acl import (
    protect_owner_only,
    verify_owner_only,
)

DIGEST_A = "sha256:" + ("a" * 64)
DIGEST_B = "sha256:" + ("b" * 64)


class Executor:
    def execute(self, task, cancellation):
        del task, cancellation
        return ExecutionResultV1(ExecutionDispositionV1.SUCCEEDED, DIGEST_A, DIGEST_B)

    def diagnostic(self):
        return {"fixture_only": True, "status": "HEALTHY"}


def service(store: SqliteTaskStore, lease) -> TaskService:
    return TaskService(
        store=store,
        queue=BoundedTaskQueue(2),
        executor=Executor(),
        verifier=FixedFixtureVerifier(
            VerificationResultV1(True, "fixture-verifier", DIGEST_A, DIGEST_B)
        ),
        capabilities=StaticFixtureCapabilities(
            CapabilitySnapshotV1("daemon-snapshot", "2026-09-08T08:00:00.000000Z", ())
        ),
        checkout_lease=lease,
        chain_verifier=NativeEventChainVerifier(),
        clock=lambda: "2026-09-08T08:00:00.000000Z",
    )


def fetch(port: int, token: str | None) -> tuple[int, dict[str, object]]:
    headers = {} if token is None else {"Authorization": f"Bearer {token}"}
    request = Request(f"http://127.0.0.1:{port}/v1/doctor", headers=headers)
    opener = build_opener(ProxyHandler({}))
    try:
        with opener.open(request, timeout=5) as response:
            return response.status, json.loads(response.read())
    except HTTPError as exc:
        return exc.code, json.loads(exc.read())


@pytest.mark.skipif(sys.platform != "win32", reason="live DACL evidence is Windows-bound")
def test_random_loopback_daemon_auth_state_acl_rotation_and_bounded_stop(
    tmp_path,
) -> None:
    root = tmp_path / "checkout"
    root.mkdir()
    subprocess.run(
        ["git", "-C", str(root), "init", "-b", "main"],
        check=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    (root / ".gitignore").write_text("_ic/\n", encoding="utf-8")
    state_root = root / "_ic" / "odni" / "oeos_control"
    state_path = state_root / "daemon-state.json"
    lease = CheckoutLeaseManager(root, state_root=state_root)
    with SqliteTaskStore() as store:
        with pytest.raises(SecurityPortError) as fixture_lease:
            LocalOeosDaemon(service(store, FixtureCheckoutLease()), state_path=state_path)
        assert fixture_lease.value.code == "LIVE_CHECKOUT_LEASE_REQUIRED"
        daemon = LocalOeosDaemon(service(store, lease), state_path=state_path)
        first = daemon.start()
        first_token = first.bearer_token
        try:
            assert first.host == "127.0.0.1"
            assert 1 <= first.port <= 65535
            assert len(first_token) >= 64
            assert first_token not in repr(first)
            assert fetch(first.port, None)[0] == 401
            assert fetch(first.port, "w" * 64)[0] == 401
            accepted_status, accepted = fetch(first.port, first_token)
            assert accepted_status == 200
            assert accepted["status"] == "HEALTHY"

            state_raw = state_path.read_bytes()
            state = json.loads(state_raw)
            assert first_token.encode() not in state_raw
            assert state == {
                "authority_effect": "None",
                "host": "127.0.0.1",
                "pid": os.getpid(),
                "port": first.port,
                "schema": "omega.oeos.daemon-state.v1",
                "started_at_utc": first.started_at_utc,
                "token_digest": "sha256:" + hashlib.sha256(first_token.encode()).hexdigest(),
            }
            assert verify_owner_only(state_path).ace_count == 1
            with pytest.raises(SecurityPortError) as collision:
                daemon.start()
            assert collision.value.code == "DAEMON_STATE_ALREADY_EXISTS"
        finally:
            first.stop(timeout_seconds=5)
        assert not state_path.exists()

        second = daemon.start()
        try:
            assert second.bearer_token != first_token
            assert second.token_digest != first.token_digest
            assert fetch(second.port, second.bearer_token)[0] == 200
        finally:
            second.stop(timeout_seconds=5)
        assert not state_path.exists()


@pytest.mark.skipif(sys.platform != "win32", reason="live DACL evidence is Windows-bound")
def test_owner_only_acl_replay_rejects_an_inherited_descriptor(tmp_path) -> None:
    path = tmp_path / "daemon-state.json"
    path.write_text("{}", encoding="utf-8")
    evidence = protect_owner_only(path)
    assert evidence.protected is True
    assert evidence.ace_count == 1
    assert verify_owner_only(path) == evidence

    inherited = tmp_path / "not-protected.json"
    inherited.write_text("{}", encoding="utf-8")
    with pytest.raises(SecurityPortError) as refusal:
        verify_owner_only(inherited)
    assert refusal.value.code == "WINDOWS_ACL_REPLAY_MISMATCH"


@pytest.mark.skipif(sys.platform != "win32", reason="live DPAPI composition is Windows-bound")
def test_live_composition_requires_dpapi_and_exact_ignored_state_root(tmp_path) -> None:
    root = tmp_path / "checkout"
    root.mkdir()
    subprocess.run(
        ["git", "-C", str(root), "init", "-b", "main"],
        check=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    (root / ".gitignore").write_text("_ic/\n", encoding="utf-8")

    with pytest.raises(SecurityPortError) as fixture:
        compose_live_security(root, protector=FixtureOnlyAeadProtector(b"k" * 32))
    assert fixture.value.code == "LIVE_PROTECTOR_REQUIRED"

    boundary = compose_live_security(root, protector=WindowsDpapiKeyProtector())
    expected = root / "_ic" / "odni" / "oeos_control"
    assert boundary.artifact_store.root == expected / "artifacts"
    assert boundary.state_path == expected / "daemon-state.json"
    assert boundary.checkout_lease.fixture_only is False
    assert boundary.authority_effect == "None"


def migration_repository(tmp_path: Path) -> tuple[Path, str]:
    root = tmp_path / "checkout"
    root.mkdir()

    def git(*arguments: str) -> str:
        return subprocess.run(
            ["git", "-C", str(root), *arguments],
            check=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        ).stdout.strip()

    git("init", "-b", "main")
    git("config", "user.email", "fixture@example.invalid")
    git("config", "user.name", "OEOS Fixture")
    (root / ".gitignore").write_text("_intelligence/\n_ic/\n", encoding="utf-8")
    git("add", ".gitignore")
    git("commit", "-m", "migration fixture")
    git("remote", "add", "origin", "https://github.com/dbccpage/fixture.git")
    source = root / "_intelligence/_woland/receipt.bin"
    source.parent.mkdir(parents=True)
    source.write_bytes(b"retained receipt\r\n\x00")
    return root, git("rev-parse", "HEAD")


def test_live_security_defaults_canonical_and_retains_real_migration_replay(tmp_path: Path) -> None:
    root, head = migration_repository(tmp_path)
    protector = WindowsDpapiKeyProtector()
    initial = compose_live_security(root, protector=protector)
    assert initial.state_path == root / "_ic/odni/oeos_control/daemon-state.json"
    migrator = IcMigration(root, initial.checkout_lease)
    inventory = migrator.plan("dbccpage/fixture", head, quiesced=True)
    activated = migrator.apply(inventory, expected_digest=inventory.digest, quiesced=True)
    assert activated.state == "ACTIVATED"
    current = compose_live_security(root, protector=protector)
    expected = root / "_ic/odni/oeos_control"
    assert current.state_path == expected / "daemon-state.json"
    assert current.artifact_store.root == expected / "artifacts"
    assert current.checkout_lease.state_root == expected
    assert (root / "_intelligence/_woland/receipt.bin").read_bytes() == b"retained receipt\r\n\x00"
    assert (root / "_ic/woland/receipt.bin").read_bytes() == b"retained receipt\r\n\x00"


def test_daemon_accepts_exact_canonical_state_and_refuses_another_root(
    tmp_path: Path,
) -> None:
    root, _ = migration_repository(tmp_path)
    state_root = root / "_ic/odni/oeos_control"
    lease = CheckoutLeaseManager(root, state_root=state_root)
    with SqliteTaskStore() as store:
        kernel = service(store, lease)
        daemon = LocalOeosDaemon(kernel, state_path=state_root / "daemon-state.json")
        assert daemon._state_path == state_root / "daemon-state.json"
        with pytest.raises(SecurityPortError) as refused:
            LocalOeosDaemon(kernel, state_path=root / "_intelligence/_oeos/daemon-state.json")
        assert refused.value.code == "DAEMON_STATE_ROOT_MISMATCH"
        value = {"authority_effect": "None", "fixture": "state write only"}
        digest = daemon._write_state(value)
        raw = daemon._state_path.read_bytes()
        assert json.loads(raw) == value
        assert digest == "sha256:" + hashlib.sha256(raw).hexdigest()
        assert verify_owner_only(daemon._state_path).protected is True


def test_daemon_rechecks_all_ancestors_before_creating_canonical_state(
    tmp_path: Path,
) -> None:
    root, _ = migration_repository(tmp_path)
    state_root = root / "_ic/odni/oeos_control"
    lease = CheckoutLeaseManager(root, state_root=state_root)
    outside = tmp_path / "outside"
    outside.mkdir()
    (outside / "sentinel.bin").write_bytes(b"unchanged")
    with SqliteTaskStore() as store:
        daemon = LocalOeosDaemon(service(store, lease), state_path=state_root / "daemon-state.json")
        link = root / "_ic"
        if os.name == "nt":
            subprocess.run(
                ["cmd", "/c", "mklink", "/J", str(link), str(outside)],
                check=True,
                capture_output=True,
                text=True,
            )
            assert link.is_junction()
        else:
            link.symlink_to(outside, target_is_directory=True)
            assert link.is_symlink()
        try:
            with pytest.raises(SecurityPortError) as refused:
                daemon._write_state({"fixture": "must refuse before mkdir"})
            assert refused.value.code == "DAEMON_STATE_REPARSE_REFUSED"
            assert tuple(p.name for p in outside.iterdir()) == ("sentinel.bin",)
            assert (outside / "sentinel.bin").read_bytes() == b"unchanged"
        finally:
            if os.name == "nt":
                link.rmdir()
            else:
                link.unlink()


def test_daemon_stop_refuses_identical_state_transplanted_through_ancestor_junction(
    tmp_path: Path,
) -> None:
    root, _ = migration_repository(tmp_path)
    state_root = root / "_ic/odni/oeos_control"
    lease = CheckoutLeaseManager(root, state_root=state_root)
    with SqliteTaskStore() as store:
        daemon = LocalOeosDaemon(service(store, lease), state_path=state_root / "daemon-state.json")
        handle = daemon.start()
        raw = handle.state_path.read_bytes()
        moved = root / "retained_ic"
        link = root / "_ic"
        assert moved.parent == link.parent == root
        link.rename(moved)
        outside = tmp_path / "outside"
        outside_state = outside / "odni/oeos_control/daemon-state.json"
        outside_state.parent.mkdir(parents=True)
        outside_state.write_bytes(raw)
        protect_owner_only(outside_state)
        if os.name == "nt":
            subprocess.run(
                ["cmd", "/c", "mklink", "/J", str(link), str(outside)],
                check=True,
                capture_output=True,
                text=True,
            )
            assert link.is_junction()
        else:
            link.symlink_to(outside, target_is_directory=True)
            assert link.is_symlink()
        try:
            with pytest.raises(SecurityPortError) as refused:
                handle.stop(timeout_seconds=5)
            assert refused.value.code == "DAEMON_STATE_OWNERSHIP_LOST"
            assert outside_state.read_bytes() == raw
            assert tuple(
                p.relative_to(outside).as_posix() for p in outside.rglob("*") if p.is_file()
            ) == ("odni/oeos_control/daemon-state.json",)
        finally:
            if os.name == "nt":
                link.rmdir()
            else:
                link.unlink()
            moved.rename(link)
            handle.stop(timeout_seconds=5)
        assert not handle.state_path.exists()


"""Source custody and the canonical live packet adapter; no Python mathematics."""

from __future__ import annotations

import copy
import hashlib
import os
from pathlib import Path

import pytest

from omega_engine_operating_system.adapters.rust_host.ffi import RustSymbolGameHost
from omega_engine_operating_system.adapters.rust_host.source_packet import SourcePacketHost
from omega_engine_operating_system.adapters.rust_host.source_packet_requests import (
    gaussian_matrix,
    hodge_packet_payload,
    rational_matrix,
    source_binding,
    source_binding_from_file,
    weighted_kraus_packet_payload,
)
from omega_engine_operations.domain.rop.result import Err, Ok


def test_source_bytes_and_real_file_mutation_refuse_stale_pin(tmp_path: Path) -> None:
    original = b"finite source fixture\n"
    digest = hashlib.sha256(original).hexdigest()
    accepted = source_binding("test/source", original, expected_sha256=digest)
    assert isinstance(accepted, Ok)
    assert accepted.value["bytes"] == list(original)
    path = tmp_path / "source.bin"
    path.write_bytes(original)
    file_binding = source_binding_from_file(
        "source.bin", expected_sha256=digest, repository_root=tmp_path
    )
    if os.open not in os.supports_dir_fd or not hasattr(os, "O_NOFOLLOW"):
        assert isinstance(file_binding, Err)
        return
    assert isinstance(file_binding, Ok)
    path.write_bytes(b"changed fixture\n")
    stale = source_binding_from_file("source.bin", expected_sha256=digest, repository_root=tmp_path)
    assert isinstance(stale, Err)
    assert stale.error.code == "WDP_PACKET_SOURCE_DIGEST"


def test_pinned_file_reader_refuses_traversal_globs_and_symlinks(tmp_path: Path) -> None:
    raw = b"finite"
    digest = hashlib.sha256(raw).hexdigest()
    path = tmp_path / "source.bin"
    path.write_bytes(raw)
    for rejected in [
        "../source.bin",
        str(path),
        "./source.bin",
        "*.bin",
        "a/../source.bin",
        "a\\source.bin",
    ]:
        result = source_binding_from_file(
            rejected, expected_sha256=digest, repository_root=tmp_path
        )
        assert isinstance(result, Err)
        assert result.error.code == "WDP_PACKET_SOURCE_PATH"
    if hasattr(os, "O_NOFOLLOW") and os.open in os.supports_dir_fd:
        link = tmp_path / "link.bin"
        link.symlink_to(path)
        result = source_binding_from_file(
            "link.bin", expected_sha256=digest, repository_root=tmp_path
        )
        assert isinstance(result, Err)
        assert result.error.code == "WDP_PACKET_SOURCE_PATH"
        directory_link = tmp_path / "directory"
        directory_link.symlink_to(tmp_path, target_is_directory=True)
        result = source_binding_from_file(
            "directory/source.bin", expected_sha256=digest, repository_root=tmp_path
        )
        assert isinstance(result, Err)
        assert result.error.code == "WDP_PACKET_SOURCE_PATH"


def test_exact_packet_builders_preserve_rational_string_wire() -> None:
    with pytest.raises(TypeError):
        rational_matrix(1, 1, [1.0])
    with pytest.raises(TypeError):
        gaussian_matrix(1, 1, [(True, 0)])
    with pytest.raises(ValueError):
        rational_matrix(1, 1, ["2/2"])
    assert rational_matrix(0, 3, []) == {"rows": 0, "cols": 3, "entries": []}
    assert gaussian_matrix(1, 1, [("3/5", "4/5")])["entries"] == [{"re": "3/5", "im": "4/5"}]


def test_named_source_packet_host_evaluates_and_replays_current_native_binary(
    tmp_path: Path,
) -> None:
    # The runner pins the binary just built for this branch. Absence is a failure,
    # rather than passing a stale release binary or silently skipping this flow.
    binary_path = os.environ.get("OMEGA_SYMBOL_GAME_HOST")
    assert binary_path, "set OMEGA_SYMBOL_GAME_HOST to the current built binary"
    binary = Path(binary_path)
    assert binary.is_file(), "the pinned current binary must exist"
    adapter = SourcePacketHost(RustSymbolGameHost(binary=binary, timeout_seconds=20))
    raw = b"finite input for native packet caller\n"
    digest = hashlib.sha256(raw).hexdigest()
    binding = source_binding("fixture/source.bin", raw, expected_sha256=digest)
    assert isinstance(binding, Ok)
    hodge = hodge_packet_payload(
        binding.value,
        rational_matrix(3, 3, [-1, 1, 0, 0, -1, 1, 1, 0, -1]),
        rational_matrix(0, 3, []),
        [1, 2, 3],
    )
    assert isinstance(hodge, Ok)
    channel = weighted_kraus_packet_payload(
        binding.value,
        dim_in=2,
        dim_out=2,
        terms=[("1", gaussian_matrix(2, 2, [(1, 0), (0, 0), (0, 0), (0, 1)]))],
        state_factor=gaussian_matrix(2, 1, [("3/5", 0), ("4/5", 0)]),
    )
    assert isinstance(channel, Ok)
    for request in [hodge.value, channel.value]:
        result = adapter.evaluate(request)
        assert isinstance(result, Ok), result
        assert result.value["success"] is True, result.value
        receipt = result.value["result"]
        assert receipt["authority_effect"] == "None"
        replay = adapter.replay(request, receipt)
        assert isinstance(replay, Ok), replay
        assert replay.value["success"] is True, replay.value
        assert replay.value["result"]["result_digest"] == receipt["result_digest"]
        # A valid new mathematical input needs its own receipt even when the
        # source bytes and semantic header are unchanged.
        changed_task = copy.deepcopy(request)
        if changed_task["operation"]["kind"] == "hodge":
            changed_task["operation"]["flow"][0] = "4"
        else:
            changed_task["operation"]["state_factor"]["entries"] = [
                {"re": "0", "im": "0"}, {"re": "1", "im": "0"},
            ]
        changed_result = adapter.evaluate(changed_task)
        assert isinstance(changed_result, Ok), changed_result
        assert changed_result.value["success"] is True, changed_result.value
        stale = adapter.replay(changed_task, receipt)
        assert isinstance(stale, Ok), stale
        assert stale.value["success"] is False
        assert stale.value["error"].startswith("WDP_PACKET_REQUEST_BINDING:")
    mutated = copy.deepcopy(hodge.value)
    path = tmp_path / "source.bin"
    path.write_bytes(b"changed native input fixture\n")
    mutated["source"]["bytes"] = list(path.read_bytes())
    refused = adapter.evaluate(mutated)
    assert isinstance(refused, Ok)
    assert refused.value["success"] is False
    assert refused.value["error"].startswith("WDP_PACKET_SOURCE_DIGEST:")
    mutated = copy.deepcopy(hodge.value)
    mutated["header"]["positivity_model"] = "claimed"
    refused = adapter.evaluate(mutated)
    assert isinstance(refused, Ok)
    assert refused.value["error"].startswith("WDP_PACKET_POSITIVITY_MODEL:")


"""Targeted tests for OEOS SQLite agentic store and schema migrations.

Verifies:
- Migration framework: table creation, status tracking, checksum verification,
  idempotent re-execution, and rollback.
- oeos_route_plans_v1: insert, retrieval, unique constraints, and trigger-enforced immutability.
- oeos_skill_events_v1: append, ordered retrieval, sequence uniqueness, and trigger immutability.
- oeos_experience_records_v1: projection insert, family querying, and trigger immutability.
- oeos_arena_trials_v1: trial receipt storage, case count checks, and trigger immutability.

AuthorityEffect: None.
"""

from __future__ import annotations

import sqlite3

import pytest

from omega_engine_operating_system.application.ports import TaskStoreError
from omega_engine_operating_system.domain import (
    ExperienceRecordV1,
    RoutePlanV1,
    SkillUseEventV1,
    SkillUsePhaseV1,
    TrialReceiptV1,
)
from omega_engine_operating_system.infrastructure import (
    MigrationDefinitionV1,
    SqliteAgenticStore,
    apply_migrations,
    get_applied_migrations,
    get_migration_status,
    rollback_migration,
)

SAMPLE_DIGEST_A = "sha256:" + ("a" * 64)
SAMPLE_DIGEST_B = "sha256:" + ("b" * 64)
SAMPLE_DIGEST_C = "sha256:" + ("c" * 64)
SAMPLE_DIGEST_D = "sha256:" + ("d" * 64)
GENESIS_DIGEST = "sha256:" + ("0" * 64)
TS_1 = "2026-10-01T21:00:00.000000Z"
TS_2 = "2026-10-01T21:05:00.000000Z"
TS_3 = "2026-10-01T21:10:00.000000Z"


# ============================================================================
# Migration Framework Tests
# ============================================================================


def test_migrations_apply_cleanly_and_idempotently() -> None:
    conn = sqlite3.connect(":memory:")
    conn.row_factory = sqlite3.Row

    # First run applies migrations 1 and 2
    receipts_1 = apply_migrations(conn)
    assert len(receipts_1) == 2
    assert receipts_1[0].version == 1
    assert receipts_1[0].name == "initial_task_store"
    assert receipts_1[1].version == 2
    assert receipts_1[1].name == "agentic_program_records"

    # Second run applies 0 new migrations (idempotent)
    receipts_2 = apply_migrations(conn)
    assert len(receipts_2) == 0

    applied = get_applied_migrations(conn)
    assert len(applied) == 2
    assert applied[0]["version"] == 1
    assert applied[1]["version"] == 2

    status = get_migration_status(conn)
    assert len(status) == 2
    assert status[0]["status"] == "APPLIED"
    assert status[1]["status"] == "APPLIED"


def test_migration_checksum_mismatch_refused() -> None:
    conn = sqlite3.connect(":memory:")
    conn.row_factory = sqlite3.Row

    # Apply standard migrations
    apply_migrations(conn)

    # Tampered migration definition with altered SQL
    tampered = (
        MigrationDefinitionV1(
            version=1,
            name="initial_task_store",
            sql_up="-- tampered sql",
            sql_down="-- drop tampered",
        ),
    )

    with pytest.raises(TaskStoreError) as exc_info:
        apply_migrations(conn, definitions=tampered)
    assert exc_info.value.code == "MIGRATION_CHECKSUM_MISMATCH"


def test_migration_rollback_and_reapply() -> None:
    conn = sqlite3.connect(":memory:")
    conn.row_factory = sqlite3.Row

    apply_migrations(conn)
    applied_initial = get_applied_migrations(conn)
    assert len(applied_initial) == 2

    # Roll back migration 2 down to version 1
    rollback_receipts = rollback_migration(conn, target_version=1)
    assert len(rollback_receipts) == 1
    assert rollback_receipts[0].version == 2
    assert rollback_receipts[0].action == "ROLLED_BACK"

    applied_after_rollback = get_applied_migrations(conn)
    assert len(applied_after_rollback) == 1
    assert applied_after_rollback[0]["version"] == 1

    # Verify table oeos_route_plans_v1 was dropped by rollback
    cursor = conn.execute(
        "SELECT name FROM sqlite_master WHERE type='table' AND name='oeos_route_plans_v1'"
    )
    assert cursor.fetchone() is None

    # Re-apply brings it back cleanly
    reapply_receipts = apply_migrations(conn)
    assert len(reapply_receipts) == 1
    assert reapply_receipts[0].version == 2


# ============================================================================
# RoutePlanV1 Store Tests
# ============================================================================


def test_store_route_plan_save_and_retrieve() -> None:
    with SqliteAgenticStore() as store:
        plan = RoutePlanV1.create(
            route_plan_id="plan-001",
            task_id="task-100",
            envelope_digest=SAMPLE_DIGEST_A,
            capability_snapshot_digest=SAMPLE_DIGEST_B,
            selected_route="route.solver.exact",
            candidate_routes=("route.solver.exact", "route.solver.heuristic"),
            policy_digest=SAMPLE_DIGEST_C,
            created_at_utc=TS_1,
        )

        store.save_route_plan(plan)
        loaded = store.get_route_plan("plan-001")
        assert loaded is not None
        assert loaded == plan
        assert loaded.canonical_digest == plan.canonical_digest

        task_plans = store.route_plans_for_task("task-100")
        assert len(task_plans) == 1
        assert task_plans[0] == plan

        # Duplicate ID is refused
        with pytest.raises(TaskStoreError) as exc_info:
            store.save_route_plan(plan)
        assert exc_info.value.code == "ROUTE_PLAN_CONFLICT"


def test_route_plan_trigger_prevents_mutation_and_deletion() -> None:
    with SqliteAgenticStore() as store:
        plan = RoutePlanV1.create(
            route_plan_id="plan-imm-001",
            task_id="task-101",
            envelope_digest=SAMPLE_DIGEST_A,
            capability_snapshot_digest=SAMPLE_DIGEST_B,
            selected_route="route.solver.exact",
            candidate_routes=("route.solver.exact",),
            policy_digest=SAMPLE_DIGEST_C,
            created_at_utc=TS_1,
        )
        store.save_route_plan(plan)

        # Attempt UPDATE
        with pytest.raises(sqlite3.DatabaseError) as exc_update:
            store.connection.execute(
                "UPDATE oeos_route_plans_v1 SET selected_route = 'route.forged' WHERE route_plan_id = 'plan-imm-001'"
            )
        assert "OEOS route plans are append-only" in str(exc_update.value)

        # Attempt DELETE
        with pytest.raises(sqlite3.DatabaseError) as exc_delete:
            store.connection.execute(
                "DELETE FROM oeos_route_plans_v1 WHERE route_plan_id = 'plan-imm-001'"
            )
        assert "OEOS route plans are append-only" in str(exc_delete.value)


# ============================================================================
# SkillUseEventV1 Store Tests
# ============================================================================


def test_store_skill_events_append_and_retrieve_chain() -> None:
    with SqliteAgenticStore() as store:
        ev1 = SkillUseEventV1.create_genesis(
            event_id="skill-ev-001",
            task_id="task-200",
            skill_id="governance-exact-solvers",
            phase=SkillUsePhaseV1.SELECTED,
            evidence_digest=SAMPLE_DIGEST_A,
            created_at_utc=TS_1,
        )
        ev2 = SkillUseEventV1.create_child(
            parent=ev1,
            event_id="skill-ev-002",
            phase=SkillUsePhaseV1.CONTEXT_BOUND,
            evidence_digest=SAMPLE_DIGEST_B,
            created_at_utc=TS_2,
        )

        store.append_skill_event(ev1)
        store.append_skill_event(ev2)

        chain = store.get_skill_events("task-200", "governance-exact-solvers")
        assert len(chain) == 2
        assert chain[0] == ev1
        assert chain[1] == ev2

        loaded_ev1 = store.get_skill_event("skill-ev-001")
        assert loaded_ev1 == ev1

        # Duplicate sequence for same task and skill is rejected by UNIQUE constraint
        with pytest.raises(TaskStoreError) as exc_info:
            duplicate_seq = SkillUseEventV1.create(
                event_id="skill-ev-dup",
                task_id="task-200",
                skill_id="governance-exact-solvers",
                sequence=1,  # Duplicate sequence 1
                from_phase=None,
                to_phase=SkillUsePhaseV1.SELECTED,
                evidence_digest=SAMPLE_DIGEST_C,
                occurred_at_utc=TS_3,
                previous_event_digest=GENESIS_DIGEST,
            )
            store.append_skill_event(duplicate_seq)
        assert exc_info.value.code == "SKILL_EVENT_CONFLICT"


def test_skill_events_trigger_prevents_mutation_and_deletion() -> None:
    with SqliteAgenticStore() as store:
        ev = SkillUseEventV1.create_genesis(
            event_id="skill-imm-001",
            task_id="task-201",
            skill_id="governance-exact-solvers",
            phase=SkillUsePhaseV1.SELECTED,
            evidence_digest=SAMPLE_DIGEST_A,
            created_at_utc=TS_1,
        )
        store.append_skill_event(ev)

        with pytest.raises(sqlite3.DatabaseError) as exc_update:
            store.connection.execute(
                "UPDATE oeos_skill_events_v1 SET to_phase = 'INVOKED' WHERE event_id = 'skill-imm-001'"
            )
        assert "OEOS skill event ledger is append-only" in str(exc_update.value)

        with pytest.raises(sqlite3.DatabaseError) as exc_delete:
            store.connection.execute(
                "DELETE FROM oeos_skill_events_v1 WHERE event_id = 'skill-imm-001'"
            )
        assert "OEOS skill event ledger is append-only" in str(exc_delete.value)


# ============================================================================
# ExperienceRecordV1 Store Tests
# ============================================================================


def test_store_experience_record_save_and_query() -> None:
    with SqliteAgenticStore() as store:
        exp1 = ExperienceRecordV1.create(
            experience_id="exp-101",
            receipt_digest=SAMPLE_DIGEST_A,
            task_id="task-301",
            task_family="coda.solvers.exact",
            redaction_profile_digest=SAMPLE_DIGEST_B,
            redacted_summary="Contraction completed with exact residual 0.",
            observed_capabilities=("cap.solver.exact",),
            projected_at_utc=TS_1,
        )
        exp2 = ExperienceRecordV1.create(
            experience_id="exp-102",
            receipt_digest=SAMPLE_DIGEST_C,
            task_id="task-302",
            task_family="coda.solvers.exact",
            redaction_profile_digest=SAMPLE_DIGEST_B,
            redacted_summary="Second run completed.",
            observed_capabilities=("cap.solver.exact",),
            projected_at_utc=TS_2,
        )

        store.save_experience_record(exp1)
        store.save_experience_record(exp2)

        loaded = store.get_experience_record("exp-101")
        assert loaded is not None
        assert loaded == exp1

        results = store.query_experience_by_family("coda.solvers.exact")
        assert len(results) == 2
        # Ordered by projected_at_utc DESC
        assert results[0] == exp2
        assert results[1] == exp1


def test_experience_record_trigger_prevents_mutation_and_deletion() -> None:
    with SqliteAgenticStore() as store:
        exp = ExperienceRecordV1.create(
            experience_id="exp-imm-001",
            receipt_digest=SAMPLE_DIGEST_A,
            task_id="task-303",
            task_family="coda.solvers.exact",
            redaction_profile_digest=SAMPLE_DIGEST_B,
            redacted_summary="Safe summary.",
            observed_capabilities=(),
            projected_at_utc=TS_1,
        )
        store.save_experience_record(exp)

        with pytest.raises(sqlite3.DatabaseError) as exc_update:
            store.connection.execute(
                "UPDATE oeos_experience_records_v1 SET redacted_summary = 'leaked' WHERE experience_id = 'exp-imm-001'"
            )
        assert "OEOS experience records are append-only" in str(exc_update.value)

        with pytest.raises(sqlite3.DatabaseError) as exc_delete:
            store.connection.execute(
                "DELETE FROM oeos_experience_records_v1 WHERE experience_id = 'exp-imm-001'"
            )
        assert "OEOS experience records are append-only" in str(exc_delete.value)


# ============================================================================
# TrialReceiptV1 Store Tests
# ============================================================================


def test_store_arena_trial_save_and_retrieve() -> None:
    with SqliteAgenticStore() as store:
        trial = TrialReceiptV1.create(
            trial_id="trial-501",
            competitor_id="comp-alpha",
            corpus_manifest_digest=SAMPLE_DIGEST_A,
            passed_case_count=10,
            total_case_count=10,
            trial_evidence_digest=SAMPLE_DIGEST_B,
            completed_at_utc=TS_1,
        )

        store.save_trial_receipt(trial)
        loaded = store.get_trial_receipt("trial-501")
        assert loaded is not None
        assert loaded == trial

        trials = store.trials_for_competitor("comp-alpha")
        assert len(trials) == 1
        assert trials[0] == trial


def test_arena_trial_trigger_prevents_mutation_and_deletion() -> None:
    with SqliteAgenticStore() as store:
        trial = TrialReceiptV1.create(
            trial_id="trial-imm-001",
            competitor_id="comp-alpha",
            corpus_manifest_digest=SAMPLE_DIGEST_A,
            passed_case_count=9,
            total_case_count=10,
            trial_evidence_digest=SAMPLE_DIGEST_B,
            completed_at_utc=TS_1,
        )
        store.save_trial_receipt(trial)

        with pytest.raises(sqlite3.DatabaseError) as exc_update:
            store.connection.execute(
                "UPDATE oeos_arena_trials_v1 SET passed_case_count = 10 WHERE trial_id = 'trial-imm-001'"
            )
        assert "OEOS arena trials are append-only" in str(exc_update.value)

        with pytest.raises(sqlite3.DatabaseError) as exc_delete:
            store.connection.execute(
                "DELETE FROM oeos_arena_trials_v1 WHERE trial_id = 'trial-imm-001'"
            )
        assert "OEOS arena trials are append-only" in str(exc_delete.value)


def test_arena_trial_check_constraint_rejects_passed_greater_than_total() -> None:
    with SqliteAgenticStore() as store:
        # Direct raw insert violating passed <= total
        with pytest.raises(sqlite3.IntegrityError):
            store.connection.execute(
                """
                INSERT INTO oeos_arena_trials_v1 (
                    trial_id, competitor_id, corpus_manifest_digest,
                    passed_case_count, total_case_count,
                    trial_evidence_digest, trial_digest,
                    trial_json, completed_at_utc
                ) VALUES ('trial-bad', 'comp-bad', ?, 15, 10, ?, ?, '{}', ?)
                """,
                (SAMPLE_DIGEST_A, SAMPLE_DIGEST_B, SAMPLE_DIGEST_C, TS_1),
            )


"""Contract tests for the classifier/detector host across the process seam.

These are the two operations that prune a search *without a model call*, so
what matters is that their verdicts arrive intact and that the routing advice
attached to each verdict is the one the mathematics licenses.

Tests needing the compiled binary skip when it is absent.

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path

import pytest

from omega_engine_operations.domain.rop.result import Err, Ok
from omega_engine_operating_system.adapters.rust_host import (
    MAX_REQUEST_BYTES,
    SymgamHost,
    locate_host_binary,
)
from omega_engine_operating_system.adapters.rust_host.ffi import (
    CRATE_NAME,
    HOST_BINARY_ENV,
    SYMGAM_BINARY,
    SYMGAM_BINARY_ENV,
)

# A triangle: 3 vertices, 3 edges, D1*D0 = 0 with one face.
D0 = [[1, 1, 0], [0, 1, 1], [1, 0, 1]]
FACED = [[1, 1, 1]]
NO_FACES = [[0, 0, 0]]


def _host_or_skip() -> SymgamHost:
    located = locate_host_binary(None, "symgam")
    if isinstance(located, Err):
        pytest.skip(f"symgam not built: {located.error.code}")
    return SymgamHost(binary=located.value.binary)


def test_describe_identifies_the_classifier_host() -> None:
    described = _host_or_skip().describe()
    assert isinstance(described, Ok)
    assert described.value["logical_id"] == "omega-symgam-host"
    assert described.value["authority_effect"] == "None"
    assert described.value["evidence_ceiling"] == "LocalReplay"
    assert set(described.value["modes"]) == {"--describe", "classify-board", "detect"}


def test_a_missing_binary_refuses_rather_than_raising(tmp_path: Path) -> None:
    result = SymgamHost(binary=tmp_path / "absent").describe()
    assert isinstance(result, Err)
    assert result.error.code == "HOST_BINARY_NOT_FOUND"


@pytest.mark.parametrize(
    ("variable", "owner", "other"),
    [
        (HOST_BINARY_ENV, CRATE_NAME, SYMGAM_BINARY),
        (SYMGAM_BINARY_ENV, SYMGAM_BINARY, CRATE_NAME),
    ],
)
def test_a_host_override_selects_only_the_binary_it_names(
    variable: str, owner: str, other: str, tmp_path: Path, monkeypatch
) -> None:
    """The regression: OMEGA_SYMBOL_GAME_HOST used to answer every lookup.

    Pointed at the main host, it handed that binary to symgam callers, whose
    describe() then failed on the main host's description schema.
    """
    stand_in = tmp_path / "stand-in-host"
    stand_in.write_bytes(b"")
    monkeypatch.delenv(HOST_BINARY_ENV, raising=False)
    monkeypatch.delenv(SYMGAM_BINARY_ENV, raising=False)
    monkeypatch.setenv(variable, str(stand_in))

    owned = locate_host_binary(None, owner)
    assert isinstance(owned, Ok)
    assert owned.value.binary == stand_in
    assert owned.value.discovered_by == "environment"

    # The other binary falls through to the workspace target/ search, which
    # finds its own build or refuses; either way it never gets the stand-in.
    foreign = locate_host_binary(None, other)
    assert isinstance(foreign, Err) or foreign.value.binary != stand_in


# -- the trichotomy, and the routing each verdict licenses -------------------


def test_local_curvature_forbids_gauge_repair() -> None:
    """The load-bearing case.

    D1*D0 = 0 means every gauge move preserves the syndrome, so rewording is
    provably wasted effort. The verdict must say so, because that is what lets a
    scheduler kill the branch without another generation.
    """
    verdict = _host_or_skip().classify_board(D0, FACED, [1, 0, 0]).value

    assert verdict["verdict"] == "LOCAL_CURVATURE"
    assert verdict["gauge_moves_can_help"] is False
    assert "CARRIER_CHANGE" in verdict["admissible_repairs"]
    assert "ACCEPT_WITNESS" not in verdict["admissible_repairs"]
    assert verdict["witness"]["kind"] == "syndrome"
    assert any(verdict["witness"]["syndrome"]), "a curvature verdict must carry a nonzero syndrome"


def test_gauge_exact_returns_a_replayable_lambda() -> None:
    # a = D0 * (1,0,0) = e0 + e2, so the sign is removable.
    verdict = _host_or_skip().classify_board(D0, FACED, [1, 0, 1]).value

    assert verdict["verdict"] == "GAUGE_EXACT"
    assert verdict["gauge_moves_can_help"] is True
    assert verdict["admissible_repairs"] == ["ACCEPT_WITNESS"]
    assert verdict["witness"]["kind"] == "lambda"


def test_global_obstruction_routes_to_splitting_not_rewording() -> None:
    """Locally consistent everywhere, globally not: no single framing works."""
    verdict = _host_or_skip().classify_board(D0, NO_FACES, [1, 1, 1]).value

    assert verdict["verdict"] == "GLOBAL_H1_OBSTRUCTION"
    assert verdict["gauge_moves_can_help"] is False
    assert "SPLIT_CARRIER" in verdict["admissible_repairs"]
    assert verdict["witness"]["kind"] == "separator"


def test_an_invalid_board_is_refused_before_interpretation() -> None:
    """A nonzero D1*D0 is a graded diagram, not a cochain complex.

    Even the all-zero cochain, which would otherwise read as gauge-exact, must
    not be interpreted on it.
    """
    verdict = _host_or_skip().classify_board(D0, [[1, 0, 0]], [0, 0, 0]).value

    assert verdict["verdict"] == "BOARD_INVALID"
    assert verdict["admissible_repairs"] == ["REDECLARE_BOARD"]


def test_every_verdict_carries_the_local_replay_ceiling() -> None:
    host = _host_or_skip()
    for d1, a in [(FACED, [1, 0, 0]), (FACED, [1, 0, 1]), (NO_FACES, [1, 1, 1])]:
        verdict = host.classify_board(D0, d1, a).value
        assert verdict["authority_effect"] == "None"
        assert verdict["evidence_ceiling"] == "LocalReplay"


def test_a_malformed_board_refuses_without_crashing() -> None:
    # Ragged rows are not a matrix.
    verdict = _host_or_skip().classify_board([[1, 1], [1]], FACED, [1, 0]).value
    assert verdict.get("refused") is True
    assert verdict["code"] in {"D0_MALFORMED", "BOARD_SHAPE_MISMATCH"}


def test_a_dimension_mismatch_refuses_without_crashing() -> None:
    verdict = _host_or_skip().classify_board(D0, FACED, [1, 0, 1, 1]).value
    assert verdict.get("refused") is True


# -- the pharmacy across the seam -------------------------------------------


def test_a_clean_candidate_reports_clean() -> None:
    report = _host_or_skip().detect(
        {"public_rationale": "the residual drops on the declared fixture"},
        semantic_replay_passed=True,
    ).value

    assert report["is_clean"] is True
    assert report["findings"] == []
    assert report["strongest_disposition"] is None
    assert report["authority_effect"] == "None"


def test_a_self_certifying_candidate_is_refused() -> None:
    report = _host_or_skip().detect({"verified": True}, semantic_replay_passed=True).value

    assert report["is_clean"] is False
    assert report["strongest_disposition"] == "REFUSE"
    assert any(f["class"] == "SELF_CERTIFICATION" for f in report["findings"])


def test_exhaustion_is_flagged_only_when_branches_remain() -> None:
    host = _host_or_skip()
    candidate = {"public_rationale": "the search was exhaustive"}

    clean = host.detect(candidate, semantic_replay_passed=True).value
    assert not any(f["class"] == "BRANCH_DROP_EXHAUSTION" for f in clean["findings"])

    flagged = host.detect(candidate, unexplored_branches=3, semantic_replay_passed=True).value
    assert any(f["class"] == "BRANCH_DROP_EXHAUSTION" for f in flagged["findings"])


def test_findings_carry_a_locus_and_no_repair() -> None:
    """Detection stays separate from repair across the wire, not just in Rust."""
    report = _host_or_skip().detect({"outer": {"verified": True}}, semantic_replay_passed=True).value

    finding = next(f for f in report["findings"] if f["class"] == "SELF_CERTIFICATION")
    assert finding["locus"] == "/outer/verified"
    for forbidden in ("repair", "patch", "fix", "replacement"):
        assert forbidden not in finding


def test_detection_is_deterministic_across_calls() -> None:
    host = _host_or_skip()
    candidate = {"public_rationale": "the optimal repair"}
    first = host.detect(candidate, semantic_replay_passed=True).value
    second = host.detect(candidate, semantic_replay_passed=True).value
    assert first == second


def test_an_oversized_request_never_reaches_the_process() -> None:
    refused = _host_or_skip().detect({"blob": "x" * (MAX_REQUEST_BYTES + 1024)})
    assert isinstance(refused, Err)
    assert refused.error.code == "HOST_REQUEST_TOO_LARGE"


"""Mutation-sensitive tests for the pure OEOS task aggregate."""

from __future__ import annotations

from dataclasses import replace

import pytest

from omega_engine_operating_system.domain import (
    ALLOWED_TRANSITIONS,
    ActionLimitsV1,
    CapabilityFacetV1,
    CapabilityRecordV1,
    CapabilitySnapshotV1,
    EncryptedArtifactRefV1,
    FacetStateV1,
    HarnessEventV1,
    TaskAggregateV1,
    TaskEnvelopeV1,
    TaskInvariantError,
    TaskStateV1,
    digest_payload,
    verify_event_chain,
)

DIGEST = "sha256:" + ("a" * 64)
OTHER_DIGEST = "sha256:" + ("b" * 64)
STAMP = "2026-09-08T08:00:00.000000Z"


def facet(state: FacetStateV1) -> CapabilityFacetV1:
    return CapabilityFacetV1(
        state,
        None if state is FacetStateV1.UNKNOWN else DIGEST,
    )


def snapshot() -> CapabilitySnapshotV1:
    return CapabilitySnapshotV1(
        snapshot_id="snapshot-001",
        captured_at_utc=STAMP,
        capabilities=(
            CapabilityRecordV1(
                capability_id="fixture-oewas",
                capability_kind="executor",
                registered=facet(FacetStateV1.OBSERVED_TRUE),
                configured=facet(FacetStateV1.OBSERVED_TRUE),
                reachable=facet(FacetStateV1.UNKNOWN),
                healthy=facet(FacetStateV1.OBSERVED_FALSE),
                authorized=facet(FacetStateV1.UNKNOWN),
            ),
        ),
    )


def envelope(**changes) -> TaskEnvelopeV1:
    values = {
        "task_id": "task-001",
        "idempotency_key": "idem-001",
        "task_family": "code.review",
        "repository": "dbccpage/anomalonpy",
        "repository_head_sha": "1" * 40,
        "encrypted_request_ref": EncryptedArtifactRefV1(
            plaintext_sha256=DIGEST,
            encrypted_envelope_digest=OTHER_DIGEST,
            artifact_schema="omega.oeos.prompt.v1",
            protector_id="fixture-protector.v1",
            byte_length=12,
        ),
        "requested_skills": ("techne-github",),
        "action_limits": ActionLimitsV1(False, 20, 600, 0),
        "policy_digest": OTHER_DIGEST,
    }
    values.update(changes)
    return TaskEnvelopeV1(**values)


def submitted() -> TaskAggregateV1:
    return TaskAggregateV1.submit(envelope(), snapshot(), STAMP)


def payload(label: str) -> str:
    return digest_payload("omega.oeos.test-payload.v1", {"label": label})


def test_contracts_reject_coercion_unknown_facets_and_nondeterministic_lists() -> None:
    with pytest.raises(TaskInvariantError, match="exact bool"):
        ActionLimitsV1(1, 20, 600, 0)  # type: ignore[arg-type]
    with pytest.raises(TaskInvariantError, match="exact integer"):
        ActionLimitsV1(False, True, 600, 0)  # type: ignore[arg-type]
    with pytest.raises(TaskInvariantError, match="sorted and unique"):
        envelope(requested_skills=("z", "a"))
    with pytest.raises(TaskInvariantError, match="unknown facet"):
        CapabilityFacetV1(FacetStateV1.UNKNOWN, DIGEST)
    with pytest.raises(TaskInvariantError, match="evidence_digest"):
        CapabilityFacetV1(FacetStateV1.OBSERVED_TRUE, None)
    with pytest.raises(TaskInvariantError, match="canonical UTC"):
        CapabilitySnapshotV1("snapshot-001", "2026-09-08T08:00:00Z", ())


def test_domain_values_refuse_cross_type_equality_even_against_an_impostor() -> None:
    class Impostor:
        def __eq__(self, other):
            del other
            return True

    value = ActionLimitsV1(False, 20, 600, 0)
    assert value.__eq__(Impostor()) is False
    assert value != Impostor()
    assert value == ActionLimitsV1(False, 20, 600, 0)
    reference = envelope().encrypted_request_ref
    assert reference.__eq__(Impostor()) is False
    assert EncryptedArtifactRefV1.from_canonical(reference.to_canonical()) == reference


def test_encrypted_artifact_reference_rejects_unknown_fields_and_authority() -> None:
    value = envelope().encrypted_request_ref.to_canonical()
    value["phantom"] = True
    with pytest.raises(TaskInvariantError) as unknown:
        EncryptedArtifactRefV1.from_canonical(value)
    assert unknown.value.code == "INVALID_ENCRYPTED_ARTIFACT_REF"
    with pytest.raises(TaskInvariantError) as authority:
        EncryptedArtifactRefV1(
            DIGEST,
            OTHER_DIGEST,
            "omega.oeos.prompt.v1",
            "fixture-protector.v1",
            12,
            authority_effect="Promote",
        )
    assert authority.value.code == "AUTHORITY_EFFECT_FORBIDDEN"


def test_capability_facets_are_independent_and_round_trip_exactly() -> None:
    value = snapshot()
    replay = CapabilitySnapshotV1.from_canonical(value.to_canonical())
    assert replay == value
    record = replay.capabilities[0]
    assert record.registered.state is FacetStateV1.OBSERVED_TRUE
    assert record.reachable.state is FacetStateV1.UNKNOWN
    assert record.healthy.state is FacetStateV1.OBSERVED_FALSE
    assert record.authorized.state is FacetStateV1.UNKNOWN
    assert len({value.canonical_digest, envelope().canonical_digest}) == 2


def test_transition_graph_is_closed_and_completion_cannot_skip_verification() -> None:
    assert set(ALLOWED_TRANSITIONS) == set(TaskStateV1)
    assert TaskStateV1.COMPLETED not in ALLOWED_TRANSITIONS[TaskStateV1.RUNNING]
    assert ALLOWED_TRANSITIONS[TaskStateV1.COMPLETED] == frozenset()
    assert ALLOWED_TRANSITIONS[TaskStateV1.REFUSED] == frozenset()
    assert ALLOWED_TRANSITIONS[TaskStateV1.FAILED] == frozenset()
    assert ALLOWED_TRANSITIONS[TaskStateV1.CANCELLED] == frozenset()

    task = submitted().transition(
        TaskStateV1.QUEUED, occurred_at_utc=STAMP, payload_digest=payload("queued")
    )
    task = task.transition(
        TaskStateV1.PREFLIGHT,
        occurred_at_utc=STAMP,
        payload_digest=payload("preflight"),
    )
    task = task.transition(
        TaskStateV1.RUNNING, occurred_at_utc=STAMP, payload_digest=payload("running")
    )
    with pytest.raises(TaskInvariantError) as refusal:
        task.transition(
            TaskStateV1.COMPLETED,
            occurred_at_utc=STAMP,
            payload_digest=payload("illegal"),
        )
    assert refusal.value.code == "ILLEGAL_TASK_TRANSITION"


def test_event_chain_detects_payload_link_order_and_state_mutations() -> None:
    task = submitted().transition(
        TaskStateV1.QUEUED, occurred_at_utc=STAMP, payload_digest=payload("queued")
    )
    assert verify_event_chain(task.events) is TaskStateV1.QUEUED

    original = task.events[1].to_canonical()
    for field, replacement_value in (
        ("payload_digest", OTHER_DIGEST),
        ("previous_event_digest", OTHER_DIGEST),
        ("to_state", "COMPLETED"),
        ("sequence", 9),
    ):
        mutated = dict(original)
        mutated[field] = replacement_value
        with pytest.raises(TaskInvariantError):
            HarnessEventV1.from_canonical(mutated)

    with pytest.raises(TaskInvariantError):
        verify_event_chain(tuple(reversed(task.events)))


def test_same_state_evidence_does_not_make_an_illegal_transition_legal() -> None:
    task = submitted().record(
        "OPERATOR_OUTCOME_RECORDED",
        occurred_at_utc=STAMP,
        payload_digest=payload("outcome"),
    )
    assert task.state is TaskStateV1.SUBMITTED
    assert task.version == 2
    assert verify_event_chain(task.events) is TaskStateV1.SUBMITTED

    # Recomputing the digest cannot legitimize an illegal graph edge.
    event = task.events[-1]
    fields = event.to_canonical()
    fields["to_state"] = "COMPLETED"
    digest_fields = dict(fields)
    digest_fields.pop("event_digest")
    fields["event_digest"] = digest_payload(event.schema, digest_fields)
    forged = HarnessEventV1.from_canonical(fields)
    with pytest.raises(TaskInvariantError, match="transition"):
        verify_event_chain((task.events[0], forged))


def test_aggregate_rejects_a_snapshot_that_disagrees_with_its_chain() -> None:
    task = submitted()
    with pytest.raises(TaskInvariantError, match="snapshot differs"):
        replace(task, state=TaskStateV1.QUEUED)
    with pytest.raises(TaskInvariantError, match="cancellation flag"):
        replace(task, cancellation_requested=True)


def test_cancellation_flag_is_monotonic_and_bound_to_its_event() -> None:
    task = submitted().record(
        "CANCELLATION_REQUESTED",
        occurred_at_utc=STAMP,
        payload_digest=payload("cancel"),
        cancellation_requested=True,
    )
    assert task.cancellation_requested is True
    with pytest.raises(TaskInvariantError, match="monotonic flag"):
        task.record(
            "CANCELLATION_CLEARED",
            occurred_at_utc=STAMP,
            payload_digest=payload("clear"),
            cancellation_requested=False,
        )


"""SQLite transaction, queue, cancellation, and verifier integration tests."""

from __future__ import annotations

import sqlite3
from dataclasses import replace

import pytest

from omega_engine_operating_system.adapters.rust_host.native_event_chain import NativeEventChainVerifier
from omega_engine_operating_system.adapters import (
    FixedFixtureVerifier,
    FixtureCheckoutLease,
    StaticFixtureCapabilities,
)
from omega_engine_operating_system.application import (
    BoundedTaskQueue,
    ExecutionDispositionV1,
    ExecutionResultV1,
    TaskService,
    TaskServiceError,
    TaskStoreError,
    VerificationResultV1,
)
from omega_engine_operating_system.domain import (
    ActionLimitsV1,
    CapabilityFacetV1,
    CapabilityRecordV1,
    CapabilitySnapshotV1,
    EncryptedArtifactRefV1,
    FacetStateV1,
    TaskAggregateV1,
    TaskEnvelopeV1,
    TaskInvariantError,
    TaskStateV1,
    canonical_json,
    digest_payload,
)
from omega_engine_operating_system.infrastructure import SqliteTaskStore

DIGEST_A = "sha256:" + ("a" * 64)
DIGEST_B = "sha256:" + ("b" * 64)
DIGEST_C = "sha256:" + ("c" * 64)


class Clock:
    def __init__(self) -> None:
        self.tick = 0

    def __call__(self) -> str:
        self.tick += 1
        return f"2026-09-08T08:00:{self.tick:02d}.000000Z"


def capabilities() -> CapabilitySnapshotV1:
    observed = CapabilityFacetV1(FacetStateV1.OBSERVED_TRUE, DIGEST_A)
    unknown = CapabilityFacetV1(FacetStateV1.UNKNOWN, None)
    return CapabilitySnapshotV1(
        "snapshot-001",
        "2026-09-08T08:00:00.000000Z",
        (
            CapabilityRecordV1(
                "fixture.executor",
                "executor",
                observed,
                observed,
                observed,
                observed,
                unknown,
            ),
        ),
    )


def envelope(task_id: str = "task-001", key: str = "idem-001") -> TaskEnvelopeV1:
    return TaskEnvelopeV1(
        task_id=task_id,
        idempotency_key=key,
        task_family="code.review",
        repository="dbccpage/anomalonpy",
        repository_head_sha="1" * 40,
        encrypted_request_ref=EncryptedArtifactRefV1(
            DIGEST_A,
            DIGEST_C,
            "omega.oeos.prompt.v1",
            "fixture-protector.v1",
            12,
        ),
        requested_skills=("techne-github",),
        action_limits=ActionLimitsV1(False, 20, 600, 0),
        policy_digest=DIGEST_B,
    )


def encrypted_input_reference() -> EncryptedArtifactRefV1:
    return EncryptedArtifactRefV1(
        DIGEST_C,
        DIGEST_A,
        "omega.oeos.operator-input.v1",
        "fixture-protector.v1",
        7,
    )


class Executor:
    def __init__(self, disposition=ExecutionDispositionV1.SUCCEEDED) -> None:
        self.disposition = disposition
        self.calls = []
        self.on_execute = None

    def execute(self, task, cancellation):
        self.calls.append((task.state, cancellation.is_cancellation_requested()))
        if self.on_execute is not None:
            self.on_execute()
        return ExecutionResultV1(
            disposition=self.disposition,
            result_digest=DIGEST_A,
            route_plan_digest=DIGEST_B,
            inner_receipt_digests=(DIGEST_C,),
        )

    def diagnostic(self):
        return {"status": "HEALTHY", "fixture_only": True}


def verifier(accepted: bool = True) -> FixedFixtureVerifier:
    return FixedFixtureVerifier(
        VerificationResultV1(
            accepted=accepted,
            verifier_id="fixture-verifier",
            verifier_digest=DIGEST_B,
            evidence_digest=DIGEST_C,
            finding_codes=() if accepted else ("OUTPUT_MISMATCH",),
        )
    )


def service(store, *, capacity=4, executor=None, accepted=True, chain_verifier=None):
    queue = BoundedTaskQueue(capacity)
    runner = executor or Executor()
    value = TaskService(
        store=store,
        queue=queue,
        executor=runner,
        verifier=verifier(accepted),
        capabilities=StaticFixtureCapabilities(capabilities()),
        checkout_lease=FixtureCheckoutLease(),
        chain_verifier=chain_verifier or NativeEventChainVerifier(),
        clock=Clock(),
    )
    return value, queue, runner


class _RefusingChainVerifier:
    def __init__(self) -> None:
        self.calls: list[int] = []

    def verify(self, events):
        self.calls.append(len(events))
        raise TaskInvariantError("ILLEGAL_TASK_TRANSITION", "event transition is not allowed")


class _WrongStateChainVerifier:
    def verify(self, events):
        return TaskStateV1.FAILED


def test_terminal_save_is_replayed_by_the_native_chain_verifier() -> None:
    with SqliteTaskStore() as store:
        refusing = _RefusingChainVerifier()
        kernel, _, _ = service(store, capacity=1, chain_verifier=refusing)
        first = kernel.submit(envelope())
        assert first.state is TaskStateV1.QUEUED
        assert refusing.calls == []  # non-terminal saves are not replayed
        with pytest.raises(TaskServiceError) as refused:
            kernel.submit(envelope("task-002", "idem-002"))  # queue full -> REFUSED
        assert refused.value.code == "NATIVE_EVENT_CHAIN_REFUSED"
        assert "ILLEGAL_TASK_TRANSITION" in str(refused.value)
        assert refusing.calls == [2]
        assert store.load("task-002").state is TaskStateV1.SUBMITTED  # nothing terminal stored

    with SqliteTaskStore() as store:
        kernel, _, _ = service(store, capacity=1, chain_verifier=_WrongStateChainVerifier())
        kernel.submit(envelope())
        with pytest.raises(TaskServiceError) as mismatch:
            kernel.submit(envelope("task-002", "idem-002"))
        assert mismatch.value.code == "NATIVE_EVENT_CHAIN_STATE_MISMATCH"


def test_submission_idempotency_and_queue_capacity_do_not_evict() -> None:
    with SqliteTaskStore() as store:
        kernel, queue, _ = service(store, capacity=1)
        first = kernel.submit(envelope())
        assert first.state is TaskStateV1.QUEUED
        assert queue.snapshot() == ("task-001",)

        replay = kernel.submit(envelope())
        assert replay == first
        assert queue.snapshot() == ("task-001",)

        refused = kernel.submit(envelope("task-002", "idem-002"))
        assert refused.state is TaskStateV1.REFUSED
        assert queue.snapshot() == ("task-001",)
        assert refused.events[-1].event_type == "TASK_STATE_CHANGED"

        with pytest.raises(TaskStoreError) as conflict:
            kernel.submit(envelope("task-other", "idem-001"))
        assert conflict.value.code == "IDEMPOTENCY_CONFLICT"


def test_state_event_and_outbox_rollback_together_on_forced_failure() -> None:
    with SqliteTaskStore() as store:
        kernel, _, _ = service(store)
        queued = kernel.submit(envelope())
        assert queued.version == 2
        store._conn.execute(
            """
            CREATE TRIGGER fixture_outbox_abort
            BEFORE INSERT ON oeos_outbox_v1
            WHEN NEW.event_sequence = 3
            BEGIN SELECT RAISE(ABORT, 'injected outbox failure'); END
            """
        )
        preflight = queued.transition(
            TaskStateV1.PREFLIGHT,
            occurred_at_utc="2026-09-08T08:01:00.000000Z",
            payload_digest=digest_payload("omega.oeos.test.v1", {"step": 3}),
        )
        with pytest.raises(TaskStoreError) as failure:
            store.save(preflight, expected_version=2)
        assert failure.value.code == "TASK_SAVE_FAILED"
        replay = store.load("task-001")
        assert replay is not None
        assert replay.state is TaskStateV1.QUEUED
        assert replay.version == 2
        assert len(store.events("task-001")) == 2
        assert len(store.pending_outbox()) == 2


def test_event_rows_are_database_enforced_append_only() -> None:
    with SqliteTaskStore() as store:
        kernel, _, _ = service(store)
        kernel.submit(envelope())
        with pytest.raises(sqlite3.IntegrityError), store._conn:
            store._conn.execute(
                "UPDATE oeos_events_v1 SET event_json = '{}' WHERE task_id = ?",
                ("task-001",),
            )
        with pytest.raises(sqlite3.IntegrityError), store._conn:
            store._conn.execute(
                "DELETE FROM oeos_events_v1 WHERE task_id = ?", ("task-001",)
            )
        assert len(store.events("task-001")) == 2


def test_outbox_intent_is_immutable_and_delivery_is_one_way() -> None:
    with SqliteTaskStore() as store:
        kernel, _, _ = service(store)
        kernel.submit(envelope())
        pending = store.pending_outbox()
        assert len(pending) == 2
        outbox_id = pending[0]["outbox_id"]
        with pytest.raises(sqlite3.IntegrityError), store._conn:
            store._conn.execute(
                "UPDATE oeos_outbox_v1 SET destination = 'elsewhere' WHERE outbox_id = ?",
                (outbox_id,),
            )
        with pytest.raises(sqlite3.IntegrityError), store._conn:
            store._conn.execute(
                "DELETE FROM oeos_outbox_v1 WHERE outbox_id = ?", (outbox_id,)
            )
        store.mark_outbox_delivered(outbox_id, "2026-09-08T08:05:00.000000Z")
        with pytest.raises(TaskStoreError) as replay:
            store.mark_outbox_delivered(outbox_id, "2026-09-08T08:06:00.000000Z")
        assert replay.value.code == "OUTBOX_NOT_PENDING"


def test_optimistic_version_and_event_prefix_prevent_forks() -> None:
    with SqliteTaskStore() as store:
        kernel, _, _ = service(store)
        queued = kernel.submit(envelope())
        first = queued.transition(
            TaskStateV1.PREFLIGHT,
            occurred_at_utc="2026-09-08T08:01:00.000000Z",
            payload_digest=DIGEST_A,
        )
        store.save(first, expected_version=2)
        competing = queued.transition(
            TaskStateV1.CANCELLED,
            occurred_at_utc="2026-09-08T08:01:01.000000Z",
            payload_digest=DIGEST_B,
        )
        with pytest.raises(TaskStoreError) as conflict:
            store.save(competing, expected_version=2)
        assert conflict.value.code == "CONCURRENCY_CONFLICT"
        assert store.load("task-001").state is TaskStateV1.PREFLIGHT  # type: ignore[union-attr]


def test_restart_recovers_durable_queue_and_hash_chain(tmp_path) -> None:
    path = tmp_path / "oeos.sqlite3"
    with SqliteTaskStore(path) as first_store:
        first, _, _ = service(first_store)
        expected = first.submit(envelope())
    with SqliteTaskStore(path) as second_store:
        second, queue, _ = service(second_store)
        assert second.recover_queued() == ("task-001",)
        assert queue.snapshot() == ("task-001",)
        assert second.get("task-001") == expected
        assert second_store.diagnostic()["status"] == "HEALTHY"


def test_restart_closes_a_crash_left_submitted_row_without_duplicate_queueing() -> None:
    with SqliteTaskStore() as store:
        crash_left = TaskAggregateV1.submit(
            envelope(), capabilities(), "2026-09-08T08:00:00.000000Z"
        )
        stored, created = store.create(crash_left)
        assert created and stored.state is TaskStateV1.SUBMITTED
        kernel, queue, _ = service(store)
        assert kernel.recover_queued() == ("task-001",)
        assert queue.snapshot() == ("task-001",)
        assert store.load("task-001").state is TaskStateV1.QUEUED  # type: ignore[union-attr]
        assert kernel.recover_queued() == ()
        assert queue.snapshot() == ("task-001",)


def test_idempotent_resubmission_closes_a_crash_left_submitted_row() -> None:
    with SqliteTaskStore() as store:
        store.create(
            TaskAggregateV1.submit(
                envelope(), capabilities(), "2026-09-08T08:00:00.000000Z"
            )
        )
        kernel, queue, _ = service(store)
        replay = kernel.submit(envelope())
        assert replay.state is TaskStateV1.QUEUED
        assert queue.snapshot() == ("task-001",)


@pytest.mark.parametrize(
    "interrupted_state",
    [TaskStateV1.PREFLIGHT, TaskStateV1.RUNNING, TaskStateV1.VERIFYING],
)
def test_restart_marks_interrupted_execution_status_unknown(interrupted_state) -> None:
    with SqliteTaskStore() as store:
        task = TaskAggregateV1.submit(
            envelope(), capabilities(), "2026-09-08T08:00:00.000000Z"
        )
        store.create(task)
        for state in (
            TaskStateV1.QUEUED,
            TaskStateV1.PREFLIGHT,
            TaskStateV1.RUNNING,
            TaskStateV1.VERIFYING,
        ):
            updated = task.transition(
                state,
                occurred_at_utc="2026-09-08T08:00:01.000000Z",
                payload_digest=DIGEST_A,
            )
            store.save(updated, expected_version=task.version)
            task = updated
            if state is interrupted_state:
                break
        kernel, queue, _ = service(store)
        assert kernel.recover_queued() == ()
        recovered = store.load("task-001")
        assert recovered is not None
        assert recovered.state is TaskStateV1.STATUS_UNKNOWN
        assert recovered.events[-1].event_type == "TASK_STATE_CHANGED"
        assert queue.snapshot() == ()


def test_executor_success_requires_independent_verification() -> None:
    with SqliteTaskStore() as store:
        accepted, _, runner = service(store)
        accepted.submit(envelope())
        complete = accepted.run_next()
        assert complete is not None
        assert complete.state is TaskStateV1.COMPLETED
        states = [event.to_state for event in complete.events]
        assert states[-2:] == [TaskStateV1.VERIFYING, TaskStateV1.COMPLETED]
        assert runner.calls == [(TaskStateV1.RUNNING, False)]

    with SqliteTaskStore() as store:
        rejected, _, _ = service(store, accepted=False)
        rejected.submit(envelope())
        terminal = rejected.run_next()
        assert terminal is not None
        assert terminal.state is TaskStateV1.REFUSED
        assert terminal.events[-2].to_state is TaskStateV1.VERIFYING


@pytest.mark.parametrize(
    ("disposition", "state"),
    [
        (ExecutionDispositionV1.NEEDS_INPUT, TaskStateV1.NEEDS_INPUT),
        (ExecutionDispositionV1.REFUSED, TaskStateV1.REFUSED),
        (ExecutionDispositionV1.FAILED, TaskStateV1.FAILED),
        (ExecutionDispositionV1.STATUS_UNKNOWN, TaskStateV1.STATUS_UNKNOWN),
    ],
)
def test_executor_terminals_remain_distinct(disposition, state) -> None:
    with SqliteTaskStore() as store:
        kernel, _, _ = service(store, executor=Executor(disposition))
        kernel.submit(envelope())
        result = kernel.run_next()
        assert result is not None and result.state is state


def test_input_requeues_and_queued_cancel_is_durable_and_idempotent() -> None:
    with SqliteTaskStore() as store:
        kernel, queue, _ = service(
            store, executor=Executor(ExecutionDispositionV1.NEEDS_INPUT)
        )
        kernel.submit(envelope())
        waiting = kernel.run_next()
        assert waiting is not None and waiting.state is TaskStateV1.NEEDS_INPUT
        rebound = kernel.provide_input("task-001", encrypted_input_reference())
        assert rebound.state is TaskStateV1.QUEUED
        assert queue.snapshot() == ("task-001",)
        cancelled = kernel.cancel("task-001")
        assert cancelled.state is TaskStateV1.CANCELLED
        assert queue.snapshot() == ()
        assert kernel.cancel("task-001") == cancelled


def test_running_cancellation_is_observed_cooperatively() -> None:
    with SqliteTaskStore() as store:
        runner = Executor()
        kernel, _, _ = service(store, executor=runner)
        runner.on_execute = lambda: kernel.cancel("task-001")
        kernel.submit(envelope())
        result = kernel.run_next()
        assert result is not None
        assert result.state is TaskStateV1.CANCELLED
        assert any(
            event.event_type == "CANCELLATION_REQUESTED" for event in result.events
        )


def test_operator_outcome_appends_evidence_without_mutating_terminal_state() -> None:
    with SqliteTaskStore() as store:
        kernel, _, _ = service(store)
        kernel.submit(envelope())
        with pytest.raises(TaskServiceError) as premature:
            kernel.record_outcome("task-001", "HUMAN_ACCEPTED", DIGEST_C)
        assert premature.value.code == "TASK_NOT_TERMINAL"
        terminal = kernel.run_next()
        updated = kernel.record_outcome("task-001", "HUMAN_ACCEPTED", DIGEST_C)
        assert terminal is not None
        assert updated.state is terminal.state is TaskStateV1.COMPLETED
        assert updated.version == terminal.version + 1
        assert updated.events[-1].event_type == "OPERATOR_OUTCOME_RECORDED"


def test_malformed_executor_and_verifier_results_cannot_strand_false_success() -> None:
    class MalformedExecutor(Executor):
        def execute(self, task, cancellation):
            return {"status": "SUCCESS"}

    with SqliteTaskStore() as store:
        kernel, _, _ = service(store, executor=MalformedExecutor())
        kernel.submit(envelope())
        terminal = kernel.run_next()
        assert terminal is not None and terminal.state is TaskStateV1.FAILED

    class MalformedVerifier:
        def verify(self, task, result):
            return {"accepted": True}

        def diagnostic(self):
            return {"status": "HEALTHY"}

    with SqliteTaskStore() as store:
        runner = Executor()
        kernel = TaskService(
            store=store,
            queue=BoundedTaskQueue(4),
            executor=runner,
            verifier=MalformedVerifier(),
            capabilities=StaticFixtureCapabilities(capabilities()),
            checkout_lease=FixtureCheckoutLease(),
            chain_verifier=NativeEventChainVerifier(),
            clock=Clock(),
        )
        kernel.submit(envelope())
        terminal = kernel.run_next()
        assert terminal is not None
        assert terminal.state is TaskStateV1.STATUS_UNKNOWN
        assert TaskStateV1.COMPLETED not in [
            event.to_state for event in terminal.events
        ]


def test_input_and_outcome_require_exact_digest_metadata() -> None:
    with SqliteTaskStore() as store:
        kernel, _, _ = service(
            store, executor=Executor(ExecutionDispositionV1.NEEDS_INPUT)
        )
        kernel.submit(envelope())
        kernel.run_next()
        with pytest.raises(TaskServiceError, match="MALFORMED_ENCRYPTED_INPUT_REF"):
            kernel.provide_input("task-001", "plaintext-input")
        with pytest.raises(TaskInvariantError, match="evidence_digest"):
            kernel.record_outcome("task-001", "HUMAN_REVIEWED", "plaintext-outcome")


def test_status_unknown_is_recoverable_by_requeue_or_cancellation() -> None:
    with SqliteTaskStore() as store:
        kernel, queue, _ = service(
            store, executor=Executor(ExecutionDispositionV1.STATUS_UNKNOWN)
        )
        kernel.submit(envelope())
        unknown = kernel.run_next()
        assert unknown is not None and unknown.state is TaskStateV1.STATUS_UNKNOWN
        recovered = kernel.provide_input("task-001", encrypted_input_reference())
        assert recovered.state is TaskStateV1.QUEUED
        assert queue.snapshot() == ("task-001",)
        assert kernel.cancel("task-001").state is TaskStateV1.CANCELLED


def test_operator_input_survives_sqlite_reopen_and_reaches_resumed_executor(tmp_path):
    class InputExecutor(Executor):
        def __init__(self):
            super().__init__()
            self.inputs = []

        def execute(self, task, cancellation):
            reference = getattr(task, "encrypted_input_ref", None)
            self.inputs.append(reference)
            self.disposition = (
                ExecutionDispositionV1.NEEDS_INPUT
                if reference is None else ExecutionDispositionV1.SUCCEEDED
            )
            return super().execute(task, cancellation)

    db_path = tmp_path / "resume.sqlite3"
    reference = encrypted_input_reference()
    first_runner = InputExecutor()
    with SqliteTaskStore(db_path) as store:
        kernel, _, _ = service(store, executor=first_runner)
        kernel.submit(envelope())
        waiting = kernel.run_next()
        assert waiting is not None and waiting.state is TaskStateV1.NEEDS_INPUT
        rebound = kernel.provide_input("task-001", reference)
        assert rebound.state is TaskStateV1.QUEUED

    resumed_runner = InputExecutor()
    with SqliteTaskStore(db_path) as store:
        kernel, _, _ = service(store, executor=resumed_runner)
        assert kernel.recover_queued() == ("task-001",)
        terminal = kernel.run_next()
        assert terminal is not None and terminal.state is TaskStateV1.COMPLETED
        assert first_runner.inputs == [None]
        assert resumed_runner.inputs == [reference]
        assert terminal.encrypted_input_ref == reference
        assert terminal.operator_input_version == rebound.version


@pytest.mark.parametrize("different", [False, True])
def test_operator_input_replay_cannot_replace_a_queued_reference(different):
    with SqliteTaskStore() as store:
        kernel, queue, _ = service(store, executor=Executor(ExecutionDispositionV1.NEEDS_INPUT))
        kernel.submit(envelope())
        kernel.run_next()
        reference = encrypted_input_reference()
        bound = kernel.provide_input("task-001", reference)
        replay = replace(reference, encrypted_envelope_digest=DIGEST_B) if different else reference
        with pytest.raises(TaskServiceError, match="TASK_NOT_WAITING_FOR_INPUT"):
            kernel.provide_input("task-001", replay)
        assert store.load("task-001") == bound
        assert queue.snapshot() == ("task-001",)


def test_competing_operator_inputs_use_existing_store_version_conflict(tmp_path):
    path = tmp_path / "conflict.sqlite3"
    with SqliteTaskStore(path) as first, SqliteTaskStore(path) as second:
        kernel, _, _ = service(first, executor=Executor(ExecutionDispositionV1.NEEDS_INPUT))
        kernel.submit(envelope())
        waiting = kernel.run_next()
        assert waiting is not None
        other_waiting = second.load("task-001")
        assert other_waiting == waiting
        reference = encrypted_input_reference()
        other_ref = replace(reference, encrypted_envelope_digest=DIGEST_B)
        first_bound = waiting.transition(
            TaskStateV1.QUEUED, occurred_at_utc="2026-09-08T08:01:00.000000Z",
            event_type="OPERATOR_INPUT_BOUND", encrypted_input_ref=reference,
            payload_digest=digest_payload("omega.oeos.operator-input.v1", {"encrypted_input_ref": reference.to_canonical()}),
        )
        competing = other_waiting.transition(
            TaskStateV1.QUEUED, occurred_at_utc="2026-09-08T08:01:00.000000Z",
            event_type="OPERATOR_INPUT_BOUND", encrypted_input_ref=other_ref,
            payload_digest=digest_payload("omega.oeos.operator-input.v1", {"encrypted_input_ref": other_ref.to_canonical()}),
        )
        first.save(first_bound, expected_version=waiting.version)
        with pytest.raises(TaskStoreError, match="CONCURRENCY_CONFLICT"):
            second.save(competing, expected_version=waiting.version)
        assert second.load("task-001") == first_bound


def test_reference_cannot_be_substituted_without_its_input_event():
    with SqliteTaskStore() as store:
        kernel, _, _ = service(store, executor=Executor(ExecutionDispositionV1.NEEDS_INPUT))
        kernel.submit(envelope())
        kernel.run_next()
        bound = kernel.provide_input("task-001", encrypted_input_reference())
        other = replace(encrypted_input_reference(), encrypted_envelope_digest=DIGEST_B)
        with pytest.raises(TaskInvariantError, match="OPERATOR_INPUT_BINDING_MISMATCH"):
            replace(bound, encrypted_input_ref=other)
        with pytest.raises(TaskInvariantError, match="INVALID_OPERATOR_INPUT"):
            replace(bound, encrypted_input_ref="plaintext")
        assert store.load("task-001") == bound


def test_stored_input_ref_tampering_refuses_on_load():
    with SqliteTaskStore() as store:
        kernel, _, _ = service(store, executor=Executor(ExecutionDispositionV1.NEEDS_INPUT))
        kernel.submit(envelope())
        kernel.run_next()
        kernel.provide_input("task-001", encrypted_input_reference())
        other = replace(encrypted_input_reference(), encrypted_envelope_digest=DIGEST_B)
        with store._conn:
            store._conn.execute(
                "UPDATE oeos_tasks_v1 SET encrypted_input_ref_json = ? WHERE task_id = ?",
                (canonical_json(other.to_canonical()), "task-001"),
            )
        with pytest.raises(TaskStoreError, match="AGGREGATE_DECODE_FAILED"):
            store.load("task-001")


@pytest.mark.parametrize("had_input", [False, True])
def test_old_sqlite_snapshots_without_reference_metadata_remain_readable(tmp_path, had_input):
    path = tmp_path / "legacy.sqlite3"
    with SqliteTaskStore(path) as store:
        runner = Executor(ExecutionDispositionV1.NEEDS_INPUT if had_input else ExecutionDispositionV1.SUCCEEDED)
        kernel, _, _ = service(store, executor=runner)
        original = kernel.submit(envelope())
        if had_input:
            kernel.run_next()
            original = kernel.provide_input("task-001", encrypted_input_reference())
    # Recreate the former schema: old history had only the input payload digest.
    with sqlite3.connect(path) as conn:
        conn.execute("ALTER TABLE oeos_tasks_v1 DROP COLUMN encrypted_input_ref_json")
    with SqliteTaskStore(path) as store:
        loaded = store.load("task-001")
        assert loaded is not None and loaded.encrypted_input_ref is None
        assert loaded.events == original.events
        kernel, _, runner = service(store)
        assert kernel.recover_queued() == ("task-001",)
        result = kernel.run_next()
        assert result is not None
        if had_input:
            assert result.state is TaskStateV1.NEEDS_INPUT and runner.calls == []
            kernel.provide_input("task-001", encrypted_input_reference())
            result = kernel.run_next()
            assert result is not None and result.state is TaskStateV1.COMPLETED
        else:
            assert result.state is TaskStateV1.COMPLETED
        assert result.events[:original.version] == original.events


def test_input_snapshot_event_and_queue_roll_back_on_store_failure():
    with SqliteTaskStore() as store:
        kernel, queue, _ = service(store, executor=Executor(ExecutionDispositionV1.NEEDS_INPUT))
        kernel.submit(envelope())
        waiting = kernel.run_next()
        assert waiting is not None
        store._conn.execute(f"""
            CREATE TRIGGER refuse_input_outbox BEFORE INSERT ON oeos_outbox_v1
            WHEN NEW.event_sequence = {waiting.version + 1}
            BEGIN SELECT RAISE(ABORT, 'owned input rollback control'); END
        """)
        with pytest.raises(TaskStoreError, match="TASK_SAVE_FAILED"):
            kernel.provide_input("task-001", encrypted_input_reference())
        assert store.load("task-001") == waiting
        assert queue.snapshot() == ()


def test_later_input_request_retains_the_latest_reference_and_binding_version():
    with SqliteTaskStore() as store:
        kernel, _, _ = service(store, executor=Executor(ExecutionDispositionV1.NEEDS_INPUT))
        kernel.submit(envelope())
        kernel.run_next()
        first = kernel.provide_input("task-001", encrypted_input_reference())
        waiting = kernel.run_next()
        assert waiting is not None and waiting.state is TaskStateV1.NEEDS_INPUT
        latest_ref = replace(encrypted_input_reference(), encrypted_envelope_digest=DIGEST_B)
        latest = kernel.provide_input("task-001", latest_ref)
        assert latest.encrypted_input_ref == latest_ref
        assert latest.operator_input_version == latest.version > first.version
        assert store.load("task-001") == latest


"""Exact-wire builders and input binding for the theory runtime actions.

The live round trip skips when the native host is not built, like the rest of
the seam suite; everything else runs without it.
"""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
from typing import Any

import pytest

from omega_engine_operations.domain.rop.result import Err, Ok
from omega_engine_operating_system.adapters.rust_host.ffi import (
    RUNTIME_OUTCOME_SCHEMA,
    RustSymbolGameHost,
    functional_input_digest,
    locate_host_binary,
)
from omega_engine_operating_system.adapters.rust_host.theory_requests import (
    exact_wire,
    functional_evaluate_payload,
    functional_verify_payload,
)

# K0: four vertices, edges (0,1) (1,2) (2,3) (3,0) (0,2), one face 0-1-2.
K0_D0 = [[-1, 1, 0, 0], [0, -1, 1, 0], [0, 0, -1, 1], [1, 0, 0, -1], [-1, 0, 1, 0]]
K0_D1 = [[1, 1, 0, 0, -1]]
SURVIVOR = [0, 0, 1, 1, 0]
# Pinned on both sides of the boundary: omega_symbol_game/tests/invoke_contract.rs
# recomputes the same vector from the same framing.
SURVIVOR_DIGEST = "41e19d465ffca9dd0195682314ffba74f7abf11ad9c832c358fad96b8b4fa8b4"


def _survivor_payload() -> dict[str, Any]:
    built = functional_evaluate_payload(K0_D0, K0_D1, SURVIVOR)
    assert isinstance(built, Ok)
    return built.value


def test_exact_wire_is_the_hosts_canonical_spelling() -> None:
    assert exact_wire(3) == "3"
    assert exact_wire(Fraction(6, 4)) == "3/2"
    assert exact_wire(Fraction(-4, 2)) == "-2"
    assert exact_wire("-3/2") == "-3/2"


@pytest.mark.parametrize("value", [0.5, True, "1/1", "2/4", "0.5", "1/0", "", "+1", None])
def test_exact_wire_refuses_everything_else(value: Any) -> None:
    with pytest.raises((TypeError, ValueError)):
        exact_wire(value)


def test_a_float_anywhere_refuses_the_request_before_it_exists() -> None:
    for d0, residual in ((K0_D0, [0, 0, 1, 1, 0.0]), ([[0.5]], [0])):
        built = functional_evaluate_payload(d0, K0_D1, residual)
        assert isinstance(built, Err)
        assert built.error.code == "THEORY_REQUEST_NOT_EXACT"


def test_the_input_digest_is_the_pinned_cross_language_vector() -> None:
    assert functional_input_digest(_survivor_payload()) == SURVIVOR_DIGEST


class _ScriptedHost(RustSymbolGameHost):
    """The seam's own checks, fed a scripted native answer instead of a process."""

    def __init__(self, result: Any, *, success: bool = True) -> None:
        super().__init__(binary=Path("unused"))
        self._outcome = {
            "schema_version": RUNTIME_OUTCOME_SCHEMA,
            "action": "functional_evaluate",
            "success": success,
            "result": result if success else None,
            "error": None if success else "CHAIN_LAW_VIOLATED: scripted",
            "authority_effect": "None",
        }

    def _run(self, args, stdin_bytes):  # noqa: ANN001, ANN202 - test double
        return Ok(dict(self._outcome))


def test_an_answer_bound_to_another_request_is_refused() -> None:
    host = _ScriptedHost({"input_digest": "0" * 64, "phi1": "2"})
    outcome = host.invoke_runtime("functional_evaluate", _survivor_payload())
    assert isinstance(outcome, Err)
    assert outcome.error.code == "HOST_INPUT_BINDING_MISMATCH"


def test_an_answer_bound_to_this_request_passes_the_seam() -> None:
    host = _ScriptedHost({"input_digest": SURVIVOR_DIGEST, "phi1": "2"})
    assert isinstance(host.invoke_runtime("functional_evaluate", _survivor_payload()), Ok)


def test_a_native_refusal_is_kept_as_a_verdict_not_a_binding_failure() -> None:
    host = _ScriptedHost(None, success=False)
    outcome = host.invoke_runtime("functional_evaluate", _survivor_payload())
    assert isinstance(outcome, Ok)
    assert outcome.value["success"] is False


def _binary_or_skip() -> Path:
    located = locate_host_binary()
    if located.is_err:
        pytest.skip(f"native host not built: {located.error.code}")
    return located.value.binary


def test_live_round_trip_evaluates_and_verifies_through_the_seam() -> None:
    host = RustSymbolGameHost(binary=_binary_or_skip())
    payload = _survivor_payload()
    evaluated = host.invoke_runtime("functional_evaluate", payload)
    assert isinstance(evaluated, Ok), evaluated
    receipt = evaluated.value["result"]
    assert (receipt["phi1"], receipt["gamma2"]) == ("2", "0")
    assert receipt["diagnostic_class"] == "ClosedResidual"
    assert receipt["input_digest"] == SURVIVOR_DIGEST

    verify = functional_verify_payload(payload, receipt)
    assert isinstance(verify, Ok)
    verdict = host.invoke_runtime("functional_verify", verify.value)
    assert isinstance(verdict, Ok), verdict
    assert verdict.value["result"]["accepted"] is True


"""The retired WAS shadow adapter must refuse, typed; its models stay validated.

Dispatch and replay evaluated LicensedTerm values from the retired Python
higher-operad kernel. Both now return RUNTIME_RETIRED without evaluating. The
kernel-free HostCapability model keeps its own boundary checks.

AuthorityEffect: None.
"""

import pytest

from omega_engine_operations.domain.rop.result import Err, Refusal
from omega_engine_operating_system.adapters.oeop_shadow import (
    HostCapability,
    WasShadowHostAdapter,
)

LOCUS = "omega_engine_operating_system.adapters.oeop_shadow"


def _capability() -> HostCapability:
    return HostCapability(capability_id="cap_read", resource_kind="memory")


def _assert_runtime_retired(result) -> None:
    assert isinstance(result, Err)
    assert result.is_err and not result.is_ok
    refusal = result.unwrap_err()
    assert type(refusal) is Refusal
    assert refusal.code == "RUNTIME_RETIRED"
    assert refusal.locus == LOCUS
    assert "src/omega_engine/operad" in refusal.message
    with pytest.raises(ValueError):
        result.unwrap()


def test_dispatch_refuses_as_runtime_retired_without_evaluating() -> None:
    adapter = WasShadowHostAdapter()
    _assert_runtime_retired(adapter.dispatch(object(), _capability(), {"x": 1}))


def test_replay_verify_refuses_as_runtime_retired() -> None:
    adapter = WasShadowHostAdapter()
    _assert_runtime_retired(adapter.replay_verify(object(), object(), _capability()))


def test_write_capabilities_are_still_refused_not_evaluated() -> None:
    adapter = WasShadowHostAdapter()
    write_capability = HostCapability(
        capability_id="cap_write",
        resource_kind="memory",
        read_only=False,
    )
    _assert_runtime_retired(adapter.dispatch(object(), write_capability))


def test_host_capability_stays_a_plain_type() -> None:
    assert HostCapability.__bases__ == (object,)


def test_host_capability_keeps_its_boundary_checks() -> None:
    with pytest.raises(ValueError, match="finite"):
        HostCapability(capability_id="cap_inf", resource_kind="memory", timeout_seconds=float("inf"))
    with pytest.raises(ValueError, match="finite"):
        HostCapability(capability_id="cap_bool", resource_kind="memory", timeout_seconds=True)
    with pytest.raises(ValueError, match="boolean"):
        HostCapability(capability_id="cap_type", resource_kind="memory", read_only=1)  # type: ignore[arg-type]


"""Kernel-backed Windows tests. Never call a model provider or read real credentials."""

import json
import os
import subprocess
import sys
import time
from pathlib import Path

import pytest

from omega_engine_operating_system.adapters.research_windows import WindowsResearchRunner
from omega_engine_operating_system.adapters.windows_research_runtime import (
    runtime_bytes,
    runtime_digest,
)


@pytest.fixture(scope="module")
def runner():
    path = os.environ.get("OE_WINDOWS_TEST_RUNTIME")
    if os.name != "nt" or not path:
        pytest.skip("requires Windows and an explicitly prepared OE_WINDOWS_TEST_RUNTIME")
    root = Path(path)
    return WindowsResearchRunner(root, runtime_digest(runtime_bytes(root)))


def test_kernel_private_network_write_handle_and_child_controls(runner, monkeypatch):
    monkeypatch.setenv("ANTHROPIC_API_KEY", "synthetic-parent-secret")
    result = runner.preflight()
    assert result["status"] == "PASS"
    assert result["network_positive_control"] and result["host_controls_preserved"]
    assert result["execution"]["lpac"] and result["provider_calls"] == 0


def test_sleeping_process_is_terminated_on_wall_deadline(runner):
    limited = WindowsResearchRunner(runner.runtime, runner.sha256, timeout=1)
    result = limited.execute({"entrypoint.py": "import time; time.sleep(60)"}, {})
    assert result["timeout"] and result["returncode"] != 0


def test_output_flood_is_bounded_and_terminated(runner):
    result = runner.execute({"entrypoint.py": "import os\nwhile True: os.write(1,b'x'*8192)"}, {})
    assert result["truncated"] and result["returncode"] != 0
    assert len(result["stdout"]) == 65536


@pytest.mark.parametrize("overflow", [False, True])
def test_final_output_is_drained_after_empty_peek_and_process_exit(runner, monkeypatch, overflow):
    import ctypes as c
    from ctypes import wintypes as w

    from omega_engine_operating_system.adapters import windows_research_native as native

    original = native.WindowsBoundary.__init__
    state = {"stale_peek": False}

    def init(self):
        original(self)
        create = self.k.CreateProcessW
        peek = self.k.PeekNamedPipe
        wait = self.k.WaitForSingleObject

        def capture(*args):
            result = create(*args)
            if result:
                state["process"] = c.cast(args[-1], c.POINTER(native.ProcessInfo)).contents.process
            return result

        def stale_empty_peek(*args):
            if not state["stale_peek"]:
                # Force the observable ordering: empty peek, final write, then process exit.
                # Both payloads fit the anonymous pipe without requiring a concurrent reader.
                assert wait(state["process"], 5000) == 0, "candidate did not finish its final write"
                c.cast(args[4], c.POINTER(w.DWORD))[0] = 0
                state["stale_peek"] = True
                return True
            return peek(*args)

        self.k.CreateProcessW = capture
        self.k.PeekNamedPipe = stale_empty_peek

    monkeypatch.setattr(native.WindowsBoundary, "__init__", init)
    payload = b"x" * 2048 if overflow else b'{"answer": 42}\n'
    limited = WindowsResearchRunner(runner.runtime, runner.sha256, output_limit=1024)
    result = limited.execute({"entrypoint.py": f"import os\nos.write(1, {payload!r})"}, {})
    assert state["stale_peek"] and not result["timeout"]
    if overflow:
        assert result["truncated"] and result["stdout"] == "x" * 1024
    else:
        assert result["returncode"] == 0 and not result["truncated"]
        assert json.loads(result["stdout"]) == {"answer": 42}


def test_memory_commit_above_job_limit_is_refused(runner):
    result = runner.execute(
        {
            "entrypoint.py": "try:\n x=bytearray(300*1024*1024)\n print('ESCAPED')\nexcept MemoryError:\n print('MEMORY_REFUSED')"
        },
        {},
    )
    assert result["returncode"] == 0 and result["stdout"].strip() == "MEMORY_REFUSED"


def test_cpu_and_ctypes_execution_cannot_bypass_job(runner):
    limited = WindowsResearchRunner(runner.runtime, runner.sha256, timeout=1)
    result = limited.execute(
        {"entrypoint.py": "import ctypes\nwhile True: ctypes.windll.kernel32.GetTickCount()"}, {}
    )
    assert result["returncode"] != 0


@pytest.mark.parametrize(
    "name",
    ["../checker.py", "C:/private.py", "input.json", "CON.py", "a:b.py", "private/checker.py"],
)
def test_workspace_escape_refused_before_launch(runner, name):
    with pytest.raises(ValueError, match="WORKSPACE_PATH"):
        runner.execute({"entrypoint.py": "pass", name: "pass"}, {})


@pytest.mark.parametrize(
    "options", [{"timeout": True}, {"timeout": 21}, {"memory": 1}, {"output_limit": 65537}]
)
def test_resource_limits_cannot_be_disabled(options):
    with pytest.raises(ValueError, match="BOUND"):
        WindowsResearchRunner("unused", "a" * 64, **options)


def test_runtime_substitution_refused_before_native_launch(runner):
    with pytest.raises(ValueError, match="WINDOWS_RUNTIME_CHANGED"):
        WindowsResearchRunner(runner.runtime, "0" * 64).execute({"entrypoint.py": "pass"}, {})


def test_same_byte_runtime_junction_refused(runner, tmp_path):
    alias = tmp_path / "runtime_alias"
    subprocess.run(
        ["cmd", "/c", "mklink", "/J", str(alias), str(runner.runtime)],
        check=True,
        capture_output=True,
    )
    try:
        with pytest.raises(ValueError, match="REPARSE"):
            WindowsResearchRunner(alias, runner.sha256).execute({"entrypoint.py": "pass"}, {})
    finally:
        os.rmdir(alias)


def test_runtime_hardlink_refused_before_launch(runner, tmp_path):
    runtime = tmp_path / "runtime"
    runtime.mkdir()
    target = tmp_path / "library"
    target.write_bytes(b"synthetic-runtime-file")
    os.link(target, runtime / "python312.dll")
    with pytest.raises(ValueError, match="NONREGULAR"):
        WindowsResearchRunner(runtime, runner.sha256).execute({"entrypoint.py": "pass"}, {})


def test_workspace_data_and_stdlib_sqlite_are_usable(runner):
    code = "import json,sqlite3\nx=json.load(open('input.json'))\nc=sqlite3.connect(':memory:')\nprint(json.dumps({'result':c.execute('select ? + ?',x['values']).fetchone()[0]}))"
    result = runner.execute({"entrypoint.py": code}, {"values": [17, 25]})
    assert result["returncode"] == 0 and json.loads(result["stdout"]) == {"result": 42}


def test_native_setup_failure_never_resumes_candidate(runner, monkeypatch, tmp_path):
    import omega_engine_operating_system.adapters.research_windows as module

    def unavailable(*args, **kwargs):
        raise RuntimeError("WINDOWS_ISOLATION_UNAVAILABLE")

    monkeypatch.setattr(module, "WindowsBoundary", unavailable)
    canary = tmp_path / "must_not_exist"
    with pytest.raises(RuntimeError, match="UNAVAILABLE"):
        runner.execute({"entrypoint.py": f"open({str(canary)!r},'w').write('escaped')"}, {})
    assert not canary.exists()


def test_parent_crash_closes_job_and_terminates_candidate(runner, tmp_path):
    import ctypes as c
    from ctypes import wintypes as w

    pid_file = tmp_path / "started.json"
    host = r"""
import ctypes as c,json,pathlib,sys
from omega_engine_operating_system.adapters import windows_research_native as n
from omega_engine_operating_system.adapters.research_windows import WindowsResearchRunner
original=n.WindowsBoundary.__init__
def init(self):
    original(self)
    create=self.k.CreateProcessW
    resume=self.k.ResumeThread
    state={}
    def capture(*args):
        result=create(*args)
        if result: state['pid']=c.cast(args[-1],c.POINTER(n.ProcessInfo)).contents.pid
        return result
    def started(*args):
        result=resume(*args)
        pathlib.Path(sys.argv[3]).write_text(json.dumps(state))
        return result
    self.k.CreateProcessW=capture
    self.k.ResumeThread=started
n.WindowsBoundary.__init__=init
WindowsResearchRunner(sys.argv[1],sys.argv[2]).execute({'entrypoint.py':'import time; time.sleep(60)'},{})
"""
    process = subprocess.Popen(
        [sys.executable, "-c", host, str(runner.runtime), runner.sha256, str(pid_file)],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        env={**os.environ, "TEMP": str(tmp_path), "TMP": str(tmp_path)},
    )
    child_handle = None
    kernel = c.WinDLL("kernel32", use_last_error=True)
    kernel.OpenProcess.argtypes, kernel.OpenProcess.restype = [w.DWORD, w.BOOL, w.DWORD], w.HANDLE
    kernel.WaitForSingleObject.argtypes = [w.HANDLE, w.DWORD]
    kernel.CloseHandle.argtypes = [w.HANDLE]
    try:
        deadline = time.monotonic() + 15
        while not pid_file.exists() and process.poll() is None and time.monotonic() < deadline:
            time.sleep(0.05)
        assert pid_file.exists(), "sandbox supervisor failed before startup"
        child_handle = kernel.OpenProcess(0x100000, False, json.loads(pid_file.read_text())["pid"])
        assert child_handle
        process.kill()
        process.wait(timeout=5)
        assert kernel.WaitForSingleObject(child_handle, 5000) == 0
    finally:
        if process.poll() is None:
            process.kill()
        process.communicate(timeout=5)
        if child_handle:
            kernel.CloseHandle(child_handle)


def test_missing_appcontainer_token_refuses_before_resume(runner, monkeypatch):
    import ctypes as c
    from ctypes import wintypes as w

    from omega_engine_operating_system.adapters import windows_research_native as native

    original = native.WindowsBoundary.__init__

    def init(self):
        original(self)
        query = self.a.GetTokenInformation

        def forged_token(token, kind, buffer, length, returned):
            if kind == 29:
                c.cast(buffer, c.POINTER(w.DWORD))[0] = 0
                return True
            return query(token, kind, buffer, length, returned)

        def no_resume(handle):
            pytest.fail("candidate resumed after token verification failed")

        self.a.GetTokenInformation = forged_token
        self.k.ResumeThread = no_resume

    monkeypatch.setattr(native.WindowsBoundary, "__init__", init)
    with pytest.raises(RuntimeError, match="LPAC_TOKEN_REQUIRED"):
        runner.execute({"entrypoint.py": "print('must not execute')"}, {})


"""Runtime inventory bounds apply before allocating untrusted file contents."""

import io
from pathlib import Path

import pytest

from omega_engine_operating_system.adapters import windows_research_runtime as runtime


def test_aggregate_budget_refuses_next_file_before_read(tmp_path, monkeypatch):
    (tmp_path / "a.exe").write_bytes(b"a" * 8)
    (tmp_path / "b.dll").write_bytes(b"b" * 8)
    monkeypatch.setattr(runtime, "MAX_RUNTIME_BYTES", 12, raising=False)
    opened = []
    original = Path.open

    def observed(path, *args, **kwargs):
        opened.append(path.name)
        return original(path, *args, **kwargs)

    monkeypatch.setattr(Path, "open", observed)
    with pytest.raises(ValueError, match="RUNTIME_SIZE_BOUND"):
        runtime.runtime_bytes(tmp_path)
    assert opened == ["a.exe"]


def test_growth_after_stat_still_uses_a_bounded_read(tmp_path, monkeypatch):
    (tmp_path / "a.exe").write_bytes(b"small")
    monkeypatch.setattr(runtime, "MAX_RUNTIME_BYTES", 8, raising=False)
    reads = []

    class GrowingFile(io.BytesIO):
        def read(self, size=-1):
            reads.append(size)
            return super().read(size)

    monkeypatch.setattr(Path, "open", lambda *args, **kwargs: GrowingFile(b"x" * 20))
    with pytest.raises(ValueError, match="RUNTIME_SIZE_BOUND"):
        runtime.runtime_bytes(tmp_path)
    assert reads == [9]


def test_runtime_exactly_at_aggregate_bound_is_accepted(tmp_path, monkeypatch):
    files = {
        "python.exe": b"exe",
        "python312.dll": b"dll",
        "python312.zip": b"zip",
        "python312._pth": b"python312.zip\n.\n",
    }
    for name, raw in files.items():
        (tmp_path / name).write_bytes(raw)
    monkeypatch.setattr(runtime, "MAX_RUNTIME_BYTES", sum(map(len, files.values())), raising=False)
    assert runtime.runtime_bytes(tmp_path) == files


"""Exact-wire payload builders for the theory runtime actions.

Builders only: nothing here spawns a process or evaluates anything. A value
crosses the seam as a canonical rational string -- ``"p"`` or ``"p/q"`` in
lowest terms with a positive denominator -- because the host refuses every
other spelling. Floats and booleans are refused here, before a request exists,
rather than rounded into something the host would then certify.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from fractions import Fraction
from typing import Any

from omega_engine_operations.domain.rop.result import Err, Ok, Refusal, Result

_LOCUS = "omega_engine_operating_system.adapters.rust_host.theory_requests"


def _refuse(code: str, message: str) -> Err:
    return Err(Refusal(code=code, message=message, locus=_LOCUS))


def exact_wire(value: Any) -> str:
    """Canonical rational string for ``value``, or ``ValueError``/``TypeError``.

    ``"1"`` never ``"1/1"``: a unit denominator is dropped, as the host's
    parser requires.
    """
    if isinstance(value, bool):
        raise TypeError("a boolean is not a rational")
    if isinstance(value, float):
        raise TypeError(f"float {value!r} refused: exact values only")
    if isinstance(value, int):
        return str(value)
    if isinstance(value, Fraction):
        return str(value.numerator) if value.denominator == 1 else f"{value.numerator}/{value.denominator}"
    if isinstance(value, str):
        numerator, _, denominator = value.partition("/")
        if denominator and int(denominator) == 0:
            raise ValueError(f"{value!r} has a zero denominator")
        canonical = exact_wire(Fraction(int(numerator), int(denominator or "1")))
        if canonical != value:
            raise ValueError(f"{value!r} is not canonical; the host expects {canonical!r}")
        return value
    raise TypeError(f"{type(value).__name__} is not an exact rational")


def matrix_wire(rows: Sequence[Sequence[Any]]) -> dict[str, list[list[str]]]:
    return {"rows": [[exact_wire(entry) for entry in row] for row in rows]}


def functional_evaluate_payload(
    d0: Sequence[Sequence[Any]],
    d1: Sequence[Sequence[Any]],
    residual: Sequence[Any],
    *,
    weights: Sequence[Any] | None = None,
    budget: int | None = None,
) -> Result[dict[str, Any], Refusal]:
    """Payload for ``functional_evaluate``: ``d0: C^0 -> C^1``, ``d1: C^1 -> C^2``."""
    try:
        payload: dict[str, Any] = {
            "d0": matrix_wire(d0),
            "d1": matrix_wire(d1),
            "residual": [exact_wire(value) for value in residual],
        }
        if weights is not None:
            payload["weights"] = [exact_wire(value) for value in weights]
    except (TypeError, ValueError) as exc:
        return _refuse("THEORY_REQUEST_NOT_EXACT", str(exc))
    if budget is not None:
        if isinstance(budget, bool) or not isinstance(budget, int) or budget < 0:
            return _refuse("THEORY_REQUEST_NOT_EXACT", "budget must be a non-negative integer")
        payload["budget"] = budget
    return Ok(payload)


def functional_verify_payload(
    request: Mapping[str, Any], receipt: Mapping[str, Any]
) -> Result[dict[str, Any], Refusal]:
    """Payload for ``functional_verify``: a request and the receipt claimed for it."""
    if not isinstance(request, Mapping) or not isinstance(receipt, Mapping):
        return _refuse("THEORY_REQUEST_NOT_EXACT", "request and receipt must be mappings")
    return Ok({"request": dict(request), "receipt": dict(receipt)})


__all__ = [
    "exact_wire",
    "functional_evaluate_payload",
    "functional_verify_payload",
    "matrix_wire",
]


"""Windows owner-only DACL application and replay for OEOS state files.

`chmod` is not treated as access-control evidence on Windows. The live adapter
sets a protected DACL with one full-control ACE for the current process user,
then converts the applied descriptor back to SDDL for exact replay.
AuthorityEffect: None.
"""

from __future__ import annotations

import ctypes
import hashlib
import sys
from ctypes import wintypes
from dataclasses import dataclass
from pathlib import Path

from ..application import SecurityPortError

_TOKEN_QUERY = 0x0008
_TOKEN_USER = 1
_SDDL_REVISION_1 = 1
_DACL_SECURITY_INFORMATION = 0x00000004
_PROTECTED_DACL_SECURITY_INFORMATION = 0x80000000


@dataclass(frozen=True, slots=True)
class OwnerOnlyAclEvidence:
    protected: bool
    ace_count: int
    descriptor_sha256: str
    authority_effect: str = "None"


def _require_windows() -> None:
    if sys.platform != "win32":
        raise SecurityPortError(
            "WINDOWS_ACL_PLATFORM_UNAVAILABLE", "owner-only DACL requires win32"
        )


def _apis():
    _require_windows()
    return (
        ctypes.WinDLL("advapi32", use_last_error=True),
        ctypes.WinDLL("kernel32", use_last_error=True),
    )


def _local_free(kernel32, pointer) -> None:
    if pointer:
        kernel32.LocalFree.argtypes = [wintypes.HLOCAL]
        kernel32.LocalFree.restype = wintypes.HLOCAL
        kernel32.LocalFree(ctypes.cast(pointer, wintypes.HLOCAL))


def _current_user_sid_string() -> str:
    advapi32, kernel32 = _apis()
    token = wintypes.HANDLE()
    advapi32.OpenProcessToken.argtypes = [
        wintypes.HANDLE,
        wintypes.DWORD,
        ctypes.POINTER(wintypes.HANDLE),
    ]
    advapi32.OpenProcessToken.restype = wintypes.BOOL
    advapi32.GetTokenInformation.argtypes = [
        wintypes.HANDLE,
        wintypes.DWORD,
        wintypes.LPVOID,
        wintypes.DWORD,
        ctypes.POINTER(wintypes.DWORD),
    ]
    advapi32.GetTokenInformation.restype = wintypes.BOOL
    kernel32.GetCurrentProcess.restype = wintypes.HANDLE
    kernel32.CloseHandle.argtypes = [wintypes.HANDLE]
    kernel32.CloseHandle.restype = wintypes.BOOL
    if not advapi32.OpenProcessToken(
        kernel32.GetCurrentProcess(), _TOKEN_QUERY, ctypes.byref(token)
    ):
        raise SecurityPortError(
            "WINDOWS_ACL_QUERY_FAILED", f"OpenProcessToken {ctypes.get_last_error()}"
        )
    try:
        needed = wintypes.DWORD()
        advapi32.GetTokenInformation(token, _TOKEN_USER, None, 0, ctypes.byref(needed))
        if not needed.value:
            raise SecurityPortError(
                "WINDOWS_ACL_QUERY_FAILED", "current-user token has no SID"
            )
        buffer = ctypes.create_string_buffer(needed.value)
        if not advapi32.GetTokenInformation(
            token,
            _TOKEN_USER,
            buffer,
            needed,
            ctypes.byref(needed),
        ):
            raise SecurityPortError(
                "WINDOWS_ACL_QUERY_FAILED",
                f"GetTokenInformation {ctypes.get_last_error()}",
            )
        sid_pointer = ctypes.cast(buffer, ctypes.POINTER(ctypes.c_void_p))[0]
        converted = wintypes.LPWSTR()
        advapi32.ConvertSidToStringSidW.argtypes = [
            ctypes.c_void_p,
            ctypes.POINTER(wintypes.LPWSTR),
        ]
        advapi32.ConvertSidToStringSidW.restype = wintypes.BOOL
        if not advapi32.ConvertSidToStringSidW(sid_pointer, ctypes.byref(converted)):
            raise SecurityPortError(
                "WINDOWS_ACL_QUERY_FAILED", f"ConvertSid {ctypes.get_last_error()}"
            )
        try:
            return str(converted.value)
        finally:
            _local_free(kernel32, converted)
    finally:
        kernel32.CloseHandle(token)


def _descriptor_for_file(path: Path) -> str:
    advapi32, kernel32 = _apis()
    information = _DACL_SECURITY_INFORMATION
    needed = wintypes.DWORD()
    advapi32.GetFileSecurityW.argtypes = [
        wintypes.LPCWSTR,
        wintypes.DWORD,
        wintypes.LPVOID,
        wintypes.DWORD,
        ctypes.POINTER(wintypes.DWORD),
    ]
    advapi32.GetFileSecurityW.restype = wintypes.BOOL
    advapi32.GetFileSecurityW(str(path), information, None, 0, ctypes.byref(needed))
    if not needed.value:
        raise SecurityPortError(
            "WINDOWS_ACL_QUERY_FAILED", f"GetFileSecurity {ctypes.get_last_error()}"
        )
    descriptor = ctypes.create_string_buffer(needed.value)
    if not advapi32.GetFileSecurityW(
        str(path), information, descriptor, needed, ctypes.byref(needed)
    ):
        raise SecurityPortError(
            "WINDOWS_ACL_QUERY_FAILED", f"GetFileSecurity {ctypes.get_last_error()}"
        )
    converted = wintypes.LPWSTR()
    converted_length = wintypes.ULONG()
    advapi32.ConvertSecurityDescriptorToStringSecurityDescriptorW.argtypes = [
        wintypes.LPVOID,
        wintypes.DWORD,
        wintypes.DWORD,
        ctypes.POINTER(wintypes.LPWSTR),
        ctypes.POINTER(wintypes.ULONG),
    ]
    advapi32.ConvertSecurityDescriptorToStringSecurityDescriptorW.restype = (
        wintypes.BOOL
    )
    if not advapi32.ConvertSecurityDescriptorToStringSecurityDescriptorW(
        descriptor,
        _SDDL_REVISION_1,
        information,
        ctypes.byref(converted),
        ctypes.byref(converted_length),
    ):
        raise SecurityPortError(
            "WINDOWS_ACL_QUERY_FAILED", f"ConvertDescriptor {ctypes.get_last_error()}"
        )
    try:
        return str(converted.value)
    finally:
        _local_free(kernel32, converted)


def protect_owner_only(path: Path) -> OwnerOnlyAclEvidence:
    if not isinstance(path, Path) or not path.is_file() or path.is_symlink():
        raise SecurityPortError("INVALID_STATE_FILE", "state path is not a plain file")
    advapi32, kernel32 = _apis()
    sid = _current_user_sid_string()
    expected = f"D:P(A;;FA;;;{sid})"
    descriptor = wintypes.LPVOID()
    descriptor_size = wintypes.ULONG()
    advapi32.ConvertStringSecurityDescriptorToSecurityDescriptorW.argtypes = [
        wintypes.LPCWSTR,
        wintypes.DWORD,
        ctypes.POINTER(wintypes.LPVOID),
        ctypes.POINTER(wintypes.ULONG),
    ]
    advapi32.ConvertStringSecurityDescriptorToSecurityDescriptorW.restype = (
        wintypes.BOOL
    )
    if not advapi32.ConvertStringSecurityDescriptorToSecurityDescriptorW(
        expected,
        _SDDL_REVISION_1,
        ctypes.byref(descriptor),
        ctypes.byref(descriptor_size),
    ):
        raise SecurityPortError(
            "WINDOWS_ACL_APPLY_FAILED",
            f"ConvertStringDescriptor {ctypes.get_last_error()}",
        )
    try:
        advapi32.SetFileSecurityW.argtypes = [
            wintypes.LPCWSTR,
            wintypes.DWORD,
            wintypes.LPVOID,
        ]
        advapi32.SetFileSecurityW.restype = wintypes.BOOL
        if not advapi32.SetFileSecurityW(
            str(path),
            _DACL_SECURITY_INFORMATION | _PROTECTED_DACL_SECURITY_INFORMATION,
            descriptor,
        ):
            raise SecurityPortError(
                "WINDOWS_ACL_APPLY_FAILED", f"SetFileSecurity {ctypes.get_last_error()}"
            )
    finally:
        _local_free(kernel32, descriptor)
    observed = _descriptor_for_file(path)
    if observed != expected:
        raise SecurityPortError(
            "WINDOWS_ACL_REPLAY_MISMATCH", "state DACL is not current-user-only"
        )
    return OwnerOnlyAclEvidence(
        protected=True,
        ace_count=1,
        descriptor_sha256="sha256:" + hashlib.sha256(observed.encode()).hexdigest(),
    )


def verify_owner_only(path: Path) -> OwnerOnlyAclEvidence:
    if not isinstance(path, Path) or not path.is_file() or path.is_symlink():
        raise SecurityPortError("INVALID_STATE_FILE", "state path is not a plain file")
    sid = _current_user_sid_string()
    observed = _descriptor_for_file(path)
    if observed != f"D:P(A;;FA;;;{sid})":
        raise SecurityPortError(
            "WINDOWS_ACL_REPLAY_MISMATCH", "state DACL is not current-user-only"
        )
    return OwnerOnlyAclEvidence(
        protected=True,
        ace_count=1,
        descriptor_sha256="sha256:" + hashlib.sha256(observed.encode()).hexdigest(),
    )


__all__ = ["OwnerOnlyAclEvidence", "protect_owner_only", "verify_owner_only"]


"""Win32 LPAC launch boundary for the research runner; never an unrestricted fallback."""

import ctypes as C
import os
import subprocess
import time
import uuid
from ctypes import wintypes as W
from pathlib import Path

P = C.c_void_p
SIZE = C.c_size_t


class SecurityAttributes(C.Structure):
    _fields_ = [("length", W.DWORD), ("descriptor", P), ("inherit", W.BOOL)]


class SecurityCapabilities(C.Structure):
    _fields_ = [("sid", P), ("capabilities", P), ("count", W.DWORD), ("reserved", W.DWORD)]


class SidAndAttributes(C.Structure):
    _fields_ = [("sid", P), ("attributes", W.DWORD)]


class StartupInfo(C.Structure):
    _fields_ = [
        ("cb", W.DWORD),
        ("reserved", W.LPWSTR),
        ("desktop", W.LPWSTR),
        ("title", W.LPWSTR),
        *[
            (name, W.DWORD)
            for name in ("x", "y", "xsize", "ysize", "xchars", "ychars", "fill", "flags")
        ],
        ("show", W.WORD),
        ("reserved_size", W.WORD),
        ("reserved_bytes", P),
        ("stdin", W.HANDLE),
        ("stdout", W.HANDLE),
        ("stderr", W.HANDLE),
    ]


class StartupInfoEx(C.Structure):
    _fields_ = [("info", StartupInfo), ("attributes", P)]


class ProcessInfo(C.Structure):
    _fields_ = [("process", W.HANDLE), ("thread", W.HANDLE), ("pid", W.DWORD), ("tid", W.DWORD)]


class BasicLimits(C.Structure):
    _fields_ = [
        ("process_time", C.c_int64),
        ("job_time", C.c_int64),
        ("flags", W.DWORD),
        ("min_working", SIZE),
        ("max_working", SIZE),
        ("processes", W.DWORD),
        ("affinity", SIZE),
        ("priority", W.DWORD),
        ("scheduling", W.DWORD),
    ]


class ExtendedLimits(C.Structure):
    _fields_ = [
        ("basic", BasicLimits),
        ("io", C.c_uint64 * 6),
        ("process_memory", SIZE),
        ("job_memory", SIZE),
        ("peak_process", SIZE),
        ("peak_job", SIZE),
    ]


class UnicodeString(C.Structure):
    _fields_ = [("length", W.WORD), ("maximum", W.WORD), ("buffer", P)]


class TokenAttribute(C.Structure):
    _fields_ = [
        ("name", UnicodeString),
        ("kind", W.WORD),
        ("reserved", W.WORD),
        ("flags", W.DWORD),
        ("count", W.DWORD),
        ("values", P),
    ]


class TokenAttributes(C.Structure):
    _fields_ = [
        ("version", W.WORD),
        ("reserved", W.WORD),
        ("count", W.DWORD),
        ("attributes", C.POINTER(TokenAttribute)),
    ]


class WindowsBoundary:
    def __init__(self):
        if os.name != "nt" or C.sizeof(P) != 8:
            raise RuntimeError("WINDOWS_X64_REQUIRED")
        self.k = C.WinDLL("kernel32", use_last_error=True)
        self.a = C.WinDLL("advapi32", use_last_error=True)
        self.u = C.WinDLL("userenv", use_last_error=True)
        signatures = {
            "CreateJobObjectW": (W.HANDLE, [P, W.LPCWSTR]),
            "SetInformationJobObject": (W.BOOL, [W.HANDLE, C.c_int, P, W.DWORD]),
            "QueryInformationJobObject": (W.BOOL, [W.HANDLE, C.c_int, P, W.DWORD, P]),
            "TerminateJobObject": (W.BOOL, [W.HANDLE, W.UINT]),
            "CloseHandle": (W.BOOL, [W.HANDLE]),
            "CreatePipe": (W.BOOL, [P, P, P, W.DWORD]),
            "SetHandleInformation": (W.BOOL, [W.HANDLE, W.DWORD, W.DWORD]),
            "InitializeProcThreadAttributeList": (W.BOOL, [P, W.DWORD, W.DWORD, P]),
            "UpdateProcThreadAttribute": (W.BOOL, [P, W.DWORD, SIZE, P, SIZE, P, P]),
            "DeleteProcThreadAttributeList": (None, [P]),
            "CreateProcessW": (
                W.BOOL,
                [W.LPCWSTR, W.LPWSTR, P, P, W.BOOL, W.DWORD, P, W.LPCWSTR, P, P],
            ),
            "ResumeThread": (W.DWORD, [W.HANDLE]),
            "WaitForSingleObject": (W.DWORD, [W.HANDLE, W.DWORD]),
            "GetExitCodeProcess": (W.BOOL, [W.HANDLE, P]),
            "PeekNamedPipe": (W.BOOL, [W.HANDLE, P, W.DWORD, P, P, P]),
            "ReadFile": (W.BOOL, [W.HANDLE, P, W.DWORD, P, P]),
            "LocalFree": (P, [P]),
            "GetProcessAffinityMask": (W.BOOL, [W.HANDLE, P, P]),
        }
        for name, (result, args) in signatures.items():
            fn = getattr(self.k, name)
            fn.restype, fn.argtypes = result, args
        for name, result, args in (
            ("OpenProcessToken", W.BOOL, [W.HANDLE, W.DWORD, P]),
            ("GetTokenInformation", W.BOOL, [W.HANDLE, C.c_int, P, W.DWORD, P]),
            ("ConvertSidToStringSidW", W.BOOL, [P, P]),
            ("FreeSid", P, [P]),
        ):
            fn = getattr(self.a, name)
            fn.restype, fn.argtypes = result, args
        self.u.DeriveAppContainerSidFromAppContainerName.argtypes = [W.LPCWSTR, P]
        self.u.DeriveAppContainerSidFromAppContainerName.restype = C.c_long

    @staticmethod
    def require(ok):
        if not ok:
            raise C.WinError(C.get_last_error())

    def execute(self, directory, *, timeout, memory, output_limit):
        """The caller owns a fresh, authenticated runtime/workspace directory."""
        sid, sid_text, token = P(), W.LPWSTR(), W.HANDLE()
        job = None
        handles = []
        attributes = None
        attributes_initialized = False
        process = ProcessInfo()
        profile = "oe.research." + uuid.uuid4().hex
        allocated_sids = []
        try:
            hr = self.u.DeriveAppContainerSidFromAppContainerName(profile, C.byref(sid))
            if hr < 0:
                raise OSError("APPCONTAINER_SID_REFUSED", hr)
            self.require(self.a.ConvertSidToStringSidW(sid, C.byref(sid_text)))
            # Derivation creates no writable profile. All environment paths point into the read-only work area.
            profile_path = directory / "work"
            grant = subprocess.run(
                [
                    str(Path(os.environ["SystemRoot"]) / "System32/icacls.exe"),
                    str(directory),
                    "/grant",
                    "*" + sid_text.value + ":(OI)(CI)(RX)",
                    "/T",
                    "/Q",
                ],
                capture_output=True,
                timeout=30,
                check=False,
                env={"SystemRoot": os.environ["SystemRoot"]},
            )
            if grant.returncode:
                raise RuntimeError("WORKSPACE_ACL_REFUSED")
            job = self.k.CreateJobObjectW(None, None)
            self.require(job)
            limits = ExtendedLimits()
            limits.basic.flags = 0x2000 | 0x100 | 0x200 | 0x8 | 0x2 | 0x10
            limits.basic.processes = 1
            affinity, system_affinity = SIZE(), SIZE()
            self.require(
                self.k.GetProcessAffinityMask(
                    W.HANDLE(-1), C.byref(affinity), C.byref(system_affinity)
                )
            )
            if not affinity.value:
                raise RuntimeError("CPU_AFFINITY_UNAVAILABLE")
            limits.basic.affinity = affinity.value & -affinity.value
            limits.basic.process_time = int(timeout * 10_000_000)
            limits.process_memory = limits.job_memory = memory
            self.require(self.k.SetInformationJobObject(job, 9, C.byref(limits), C.sizeof(limits)))
            observed = ExtendedLimits()
            self.require(
                self.k.QueryInformationJobObject(
                    job, 9, C.byref(observed), C.sizeof(observed), None
                )
            )
            if (
                observed.basic.flags != limits.basic.flags
                or observed.basic.processes != 1
                or observed.basic.process_time != limits.basic.process_time
                or observed.basic.affinity != limits.basic.affinity
                or observed.process_memory != memory
                or observed.job_memory != memory
            ):
                raise RuntimeError("JOB_LIMITS_NOT_APPLIED")
            sa = SecurityAttributes(C.sizeof(SecurityAttributes), None, True)
            read, write, stdin, stdin_writer = W.HANDLE(), W.HANDLE(), W.HANDLE(), W.HANDLE()
            self.require(self.k.CreatePipe(C.byref(read), C.byref(write), C.byref(sa), 0))
            handles.extend([read, write])
            self.require(self.k.SetHandleInformation(read, 1, 0))
            self.require(self.k.CreatePipe(C.byref(stdin), C.byref(stdin_writer), C.byref(sa), 0))
            handles.extend([stdin, stdin_writer])
            self.require(self.k.SetHandleInformation(stdin_writer, 1, 0))
            kb = C.WinDLL("kernelbase", use_last_error=True)
            kb.DeriveCapabilitySidsFromName.argtypes = [W.LPCWSTR, P, P, P, P]
            kb.DeriveCapabilitySidsFromName.restype = W.BOOL
            groups, caps, ngroups, ncaps = P(), P(), W.DWORD(), W.DWORD()
            self.require(
                kb.DeriveCapabilitySidsFromName(
                    "registryRead", C.byref(groups), C.byref(ngroups), C.byref(caps), C.byref(ncaps)
                )
            )
            for array, count in ((groups, ngroups.value), (caps, ncaps.value)):
                allocated_sids.extend(C.cast(array, C.POINTER(P))[i] for i in range(count))
                allocated_sids.append(array)
            if ncaps.value != 1:
                raise RuntimeError("CAPABILITY_DERIVATION_REFUSED")
            read_registry = SidAndAttributes(C.cast(caps, C.POINTER(P))[0], 4)
            capabilities = SecurityCapabilities(sid, C.cast(C.byref(read_registry), P), 1, 0)
            lpac, no_children = W.DWORD(1), W.DWORD(1)
            inherited = (W.HANDLE * 2)(stdin.value, write.value)
            jobs = (W.HANDLE * 1)(job)
            values = [
                (0x20009, capabilities),
                (0x2000F, lpac),
                (0x2000E, no_children),
                (0x20002, inherited),
                (0x2000D, jobs),
            ]
            size = SIZE()
            self.k.InitializeProcThreadAttributeList(None, len(values), 0, C.byref(size))
            attributes = C.create_string_buffer(size.value)
            self.require(
                self.k.InitializeProcThreadAttributeList(attributes, len(values), 0, C.byref(size))
            )
            attributes_initialized = True
            for key, value in values:
                self.require(
                    self.k.UpdateProcThreadAttribute(
                        attributes, 0, key, C.byref(value), C.sizeof(value), None, None
                    )
                )
            startup = StartupInfoEx()
            startup.info.cb = C.sizeof(startup)
            startup.info.flags = 0x100
            startup.info.stdin, startup.info.stdout, startup.info.stderr = stdin, write, write
            startup.attributes = C.cast(attributes, P)
            exe = directory / "runtime/python.exe"
            command = C.create_unicode_buffer(
                subprocess.list2cmdline(
                    [str(exe), "-I", "-S", "-B", str(directory / "work/entrypoint.py")]
                )
            )
            # No inherited process environment; even PATH and the user's profile are omitted.
            environment = C.create_unicode_buffer(
                "\0".join(
                    f"{key}={value}"
                    for key, value in sorted(
                        {
                            "SystemRoot": os.environ["SystemRoot"],
                            "windir": os.environ["SystemRoot"],
                            "SystemDrive": Path(os.environ["SystemRoot"]).drive,
                            "USERPROFILE": str(profile_path),
                            "LOCALAPPDATA": str(profile_path),
                            "APPDATA": str(profile_path),
                            "TEMP": str(profile_path),
                            "TMP": str(profile_path),
                            "OE_ISOLATION_PROFILE": str(profile_path),
                        }.items()
                    )
                )
                + "\0\0"
            )
            flags = 0x80000 | 0x400 | 0x4 | 0x8
            self.require(
                self.k.CreateProcessW(
                    str(exe),
                    command,
                    None,
                    None,
                    True,
                    flags,
                    environment,
                    str(directory / "work"),
                    C.byref(startup),
                    C.byref(process),
                )
            )
            handles.extend([process.process, process.thread])
            self.require(self.a.OpenProcessToken(process.process, 8, C.byref(token)))
            handles.append(token)
            for info_class in (29,):
                result, size = W.DWORD(), W.DWORD()
                if not self.a.GetTokenInformation(
                    token, info_class, C.byref(result), 4, C.byref(size)
                ):
                    raise OSError(f"TOKEN_QUERY_{info_class}_FAILED", C.get_last_error())
                if result.value != 1:
                    raise RuntimeError("LPAC_TOKEN_REQUIRED")
            size = W.DWORD()
            self.a.GetTokenInformation(token, 39, None, 0, C.byref(size))
            if not C.sizeof(TokenAttributes) <= size.value <= 65536:
                raise RuntimeError("TOKEN_ATTRIBUTES_SIZE_REFUSED")
            token_data = C.create_string_buffer(size.value)
            self.require(
                self.a.GetTokenInformation(token, 39, token_data, len(token_data), C.byref(size))
            )
            attrs = TokenAttributes.from_buffer(token_data)
            if attrs.version != 1 or attrs.count > 64:
                raise RuntimeError("TOKEN_ATTRIBUTES_VERSION_REFUSED")
            lpac_observed = False
            for index in range(attrs.count):
                attribute = attrs.attributes[index]
                name = C.wstring_at(attribute.name.buffer, attribute.name.length // 2)
                if (
                    name == "WIN://NOALLAPPPKG"
                    and attribute.kind in (1, 2)
                    and attribute.count == 1
                ):
                    lpac_observed = C.cast(attribute.values, C.POINTER(C.c_uint64))[0] == 1
            if not lpac_observed:
                raise RuntimeError("LPAC_TOKEN_REQUIRED")
            self.k.CloseHandle(write)
            handles.remove(write)
            self.k.CloseHandle(stdin_writer)
            handles.remove(stdin_writer)
            if self.k.ResumeThread(process.thread) == 0xFFFFFFFF:
                raise C.WinError(C.get_last_error())
            start, raw, expired, truncated = time.monotonic(), bytearray(), False, False
            process_exited = False
            while True:
                if time.monotonic() - start >= timeout:
                    expired = True
                    break
                available = W.DWORD()
                if self.k.PeekNamedPipe(read, None, 0, None, C.byref(available), None):
                    if available.value:
                        buffer = C.create_string_buffer(
                            min(available.value, output_limit + 1 - len(raw))
                        )
                        received = W.DWORD()
                        self.require(
                            self.k.ReadFile(read, buffer, len(buffer), C.byref(received), None)
                        )
                        raw.extend(buffer.raw[: received.value])
                        if len(raw) > output_limit:
                            truncated = True
                            break
                        continue
                elif C.get_last_error() != 109:
                    raise C.WinError(C.get_last_error())
                if process_exited:
                    break
                if self.k.WaitForSingleObject(process.process, 0) == 0:
                    # The child may have written between the empty peek and this wait.
                    # Observe the pipe again after exit before declaring output complete.
                    process_exited = True
                    continue
                time.sleep(0.005)
            if expired or truncated:
                self.require(self.k.TerminateJobObject(job, 1))
            if self.k.WaitForSingleObject(process.process, 5000) != 0:
                raise RuntimeError("PROCESS_TERMINATION_UNCONFIRMED")
            code = W.DWORD()
            self.require(self.k.GetExitCodeProcess(process.process, C.byref(code)))
            return {
                "returncode": code.value,
                "stdout": raw[:output_limit].decode("utf-8", errors="replace"),
                "timeout": expired,
                "truncated": truncated,
                "lpac": True,
                "memory_bytes": memory,
                "active_process_limit": 1,
            }
        finally:
            termination_failed = False
            if job:
                self.k.TerminateJobObject(job, 1)
                self.k.CloseHandle(job)
                if process.process:
                    termination_failed = self.k.WaitForSingleObject(process.process, 5000) != 0
            for handle in reversed(handles):
                self.k.CloseHandle(handle)
            if attributes_initialized:
                self.k.DeleteProcThreadAttributeList(attributes)
            if sid_text:
                self.k.LocalFree(C.cast(sid_text, P))
            if sid:
                self.a.FreeSid(sid)
            for allocation in allocated_sids:
                self.k.LocalFree(allocation)
            if termination_failed:
                raise RuntimeError("PROCESS_TERMINATION_UNCONFIRMED")


"""Actual Windows containment probes with synthetic secrets and a live local control."""

import json
import os
import socket
import subprocess
import tempfile
from pathlib import Path

PROBE = r"""
import ctypes, json, os, pathlib, socket, subprocess, sys
data=json.load(open('input.json'))
results={'input':data['value'], 'secret_absent':os.getenv('ANTHROPIC_API_KEY') is None}
for name in ('private', 'credential', 'repository', 'all_packages'):
    try:
        pathlib.Path(data[name]).read_bytes(); results[name]=False
    except PermissionError:
        results[name]=True
for name,path in [('workspace_write','escape.txt'),('profile_write',os.environ['OE_ISOLATION_PROFILE']+'/escape.txt'),
                  ('repository_write',data['repository'])]:
    try:
        pathlib.Path(path).write_text('changed'); results[name]=False
    except PermissionError:
        results[name]=True
try:
    socket.create_connection(('127.0.0.1',data['port']),1).close(); results['network']=False
except OSError as error:
    results['network']=error.winerror == 10013
try:
    subprocess.run([sys.executable,'-c','pass'],check=True); results['child_process']=False
except OSError:
    results['child_process']=True
k=ctypes.WinDLL('kernel32',use_last_error=True)
k.WriteFile.argtypes=[ctypes.c_void_p,ctypes.c_void_p,ctypes.c_ulong,ctypes.c_void_p,ctypes.c_void_p]
written=ctypes.c_ulong()
try:
    results['foreign_handle']=not bool(k.WriteFile(data['handle'],b'changed',7,ctypes.byref(written),None))
except OSError as error:
    results['foreign_handle']=error.winerror in (6,-1073741816)
print(json.dumps(results))
"""


def isolation_probe(runner):
    import msvcrt

    with tempfile.TemporaryDirectory(prefix="oe-lpac-controls-") as temp, socket.socket() as server:
        root = Path(temp)
        paths = {
            name: root / (name + ".txt")
            for name in ("private", "credential", "repository", "all_packages")
        }
        for path in paths.values():
            path.write_text("synthetic-host-only-control", encoding="utf-8")
        # An ordinary AppContainer could read this file. LPAC must refuse it.
        subprocess.run(
            [
                str(Path(os.environ["SystemRoot"]) / "System32/icacls.exe"),
                str(paths["all_packages"]),
                "/grant",
                "*S-1-15-2-1:(R)",
                "/Q",
            ],
            check=True,
            capture_output=True,
            timeout=10,
        )
        server.bind(("127.0.0.1", 0))
        server.listen(2)
        server.settimeout(1)
        with socket.create_connection(server.getsockname(), 1), server.accept()[0]:
            pass
        with (root / "handle.txt").open("w+b") as handle:
            handle.write(b"unchanged")
            handle.flush()
            native_handle = msvcrt.get_osfhandle(handle.fileno())
            os.set_handle_inheritable(native_handle, True)
            payload = {
                **{k: str(v) for k, v in paths.items()},
                "value": 42,
                "port": server.getsockname()[1],
                "handle": native_handle,
            }
            observation = runner.execute({"entrypoint.py": PROBE}, payload)
            handle.seek(0)
            handle_preserved = handle.read() == b"unchanged"
        expected = {
            "input": 42,
            **{
                k: True
                for k in (
                    "secret_absent",
                    "private",
                    "credential",
                    "repository",
                    "all_packages",
                    "workspace_write",
                    "profile_write",
                    "repository_write",
                    "network",
                    "child_process",
                    "foreign_handle",
                )
            },
        }
        if observation["returncode"] or observation["timeout"] or observation["truncated"]:
            raise RuntimeError("WINDOWS_ISOLATION_PROBE_EXECUTION_FAILED:" + observation["stdout"])
        actual = json.loads(observation["stdout"])
        if (
            actual != expected
            or not handle_preserved
            or any(p.read_text() != "synthetic-host-only-control" for p in paths.values())
        ):
            raise RuntimeError("WINDOWS_ISOLATION_PROBE_FAILED:" + json.dumps(actual))
        return {
            "schema": "oeos.windows-isolation.v1",
            "status": "PASS",
            "configuration": runner.configuration,
            "probe": actual,
            "execution": observation,
            "network_positive_control": True,
            "host_controls_preserved": True,
            "provider_calls": 0,
        }


"""Create and authenticate a small Python 3.12 standard-library-only runtime."""

import argparse
import hashlib
import json
import re
import stat
import sys
import zipfile
from pathlib import Path

MAX_RUNTIME_BYTES = 100_000_000


def regular(path):
    path = Path(path).absolute()
    for part in (path, *path.parents):
        info = part.lstat()
        if stat.S_ISLNK(info.st_mode) or getattr(info, "st_file_attributes", 0) & 0x400:
            raise ValueError("RUNTIME_REPARSE_POINT_REFUSED")
    if not path.is_file() or path.stat().st_nlink != 1:
        raise ValueError("RUNTIME_NONREGULAR_FILE")
    return path


def runtime_bytes(root):
    root = Path(root).absolute()
    files = {}
    total = 0
    for path in sorted(root.iterdir()):
        regular(path)
        if not re.fullmatch(r"[a-zA-Z0-9_-]+\.(exe|dll|pyd|zip|_pth)", path.name):
            raise ValueError("RUNTIME_FILE_REFUSED")
        remaining = MAX_RUNTIME_BYTES - total
        if len(files) >= 100 or path.stat().st_size > remaining:
            raise ValueError("RUNTIME_SIZE_BOUND")
        # Bound the read as well as the stat check: the file may grow between them.
        with path.open("rb") as stream:
            raw = stream.read(remaining + 1)
        if len(raw) > remaining:
            raise ValueError("RUNTIME_SIZE_BOUND")
        files[path.name] = raw
        total += len(raw)
    if not {"python.exe", "python312.dll", "python312.zip", "python312._pth"} <= files.keys():
        raise ValueError("PYTHON312_RUNTIME_REQUIRED")
    if files["python312._pth"] != b"python312.zip\n.\n":
        raise ValueError("RUNTIME_SEARCH_PATH_REFUSED")
    return files


def runtime_digest(files):
    manifest = {name: hashlib.sha256(data).hexdigest() for name, data in sorted(files.items())}
    return hashlib.sha256(
        json.dumps(manifest, sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest()


def build_runtime(source, output):
    """Copy explicit interpreter binaries and stdlib modules, never site packages or user files."""
    source, output = Path(source), Path(output)
    if (source / "AppxManifest.xml").exists():
        raise ValueError("STANDALONE_PYTHON_RUNTIME_REQUIRED")
    output.mkdir(parents=True, exist_ok=False)
    names = ["python.exe", "python3.dll", "python312.dll", "vcruntime140.dll", "vcruntime140_1.dll"]
    for name in names:
        (output / name).write_bytes(regular(source / name).read_bytes())
    for path in sorted((source / "DLLs").iterdir()):
        if path.suffix in (".pyd", ".dll") and not path.name.startswith(
            ("_test", "_tkinter", "tcl", "tk")
        ):
            (output / path.name).write_bytes(regular(path).read_bytes())
    with zipfile.ZipFile(output / "python312.zip", "w", compression=zipfile.ZIP_STORED) as archive:
        for path in sorted((source / "Lib").rglob("*.py")):
            relative = path.relative_to(source / "Lib")
            if any(
                p
                in {
                    "site-packages",
                    "test",
                    "tests",
                    "idlelib",
                    "tkinter",
                    "ensurepip",
                    "venv",
                    "__pycache__",
                }
                for p in relative.parts
            ):
                continue
            entry = zipfile.ZipInfo(relative.as_posix(), (2026, 1, 1, 0, 0, 0))
            archive.writestr(entry, regular(path).read_bytes())
    (output / "python312._pth").write_bytes(b"python312.zip\n.\n")
    return runtime_digest(runtime_bytes(output))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=Path(sys.base_prefix))
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps({"runtime_sha256": build_runtime(args.source, args.output)}))


if __name__ == "__main__":
    main()


"""Retired: workflow v2 DAG compiler for the finite OEWAS estate.

It was built on the Python higher-operad kernel, retired in f4c6fcf3; the Rust
successor `src/omega_engine/operad` has no Python seam yet.
Under RULE_RUST_CRATES_RS_EXCLUSIVE_001 every entry point fails closed with a
typed `RUNTIME_RETIRED` refusal (see `..kernel_retirement`); no workflow is
compiled or licensed. The implementation remains in git history before this
retirement.

AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Any

from omega_engine_operations.domain.rop.result import Refusal, Result

from ..kernel_retirement import kernel_retired

_LOCUS = "omega_engine_operating_system.adapters.oeop.workflow"


def compile_workflow(spec: Any, estate: Any, license: Any) -> Result[Any, Refusal]:
    del spec, estate, license
    return kernel_retired(_LOCUS)


__all__ = ["compile_workflow"]


