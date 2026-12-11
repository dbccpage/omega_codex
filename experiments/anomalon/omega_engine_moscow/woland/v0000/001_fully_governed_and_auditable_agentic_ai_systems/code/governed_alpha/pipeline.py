"""GovernedAlphaPipeline: the GAP-007 perimeter run through GAP-006's three phases.

Proposal (``propose``) records untrusted text and changes no state. Evaluation
(``evaluate``) is pure: it re-runs intake, declaration order, the operation
alphabet, the step-cost grammar and witness recomputation, and returns a typed
verdict; it holds no key and cannot authorize. Authorization (``authorize``)
re-evaluates, then applies only a single-use HMAC license bound to that
evaluation digest and scope; the evaluation digest covers the run nonce, so a
license never carries over to another run. A denial returns None and leaves the
tape, budget, spent nonces and commits as they were; it is logged, bounded, in
``refusals`` and is not in the receipt. Promotion to ``LOCAL_GREEN_FOR_SCOPE``
goes through a GAP-006 graded ledger and needs at least one licensed commit, a
verified tape, a replay-equal receipt and no witnessed negative gluing defect;
every other target stays behind the human firewall.

Scope of ``LOCAL_GREEN_FOR_SCOPE`` (2026-09-23). Composition samples
(``record_composition``) are optional. Unless the pipeline is constructed with
``required_handoffs``, the verdict is tape-only: it asserts a verified,
replay-equal tape with at least one licensed commit and no *recorded* negative
gluing defect. It does not assert that any handoff was sampled, so an unsampled
handoff cannot block it. With ``required_handoffs``, promotion also needs at
least one composition sample recorded under each declared handoff name.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import hmac
import json
import re
import threading
from collections import deque
from dataclasses import dataclass
from enum import Enum
from fractions import Fraction
from pathlib import Path
from types import MappingProxyType
from typing import Any, Callable, Iterable, Mapping, Optional, Sequence

from canonical_json import (
    SCHEMA_CODES,
    StrictJSONError,
    canonical_bytes,
    canonical_digest,
    parse_object,
)
from governed_swarm_engine import (
    DDA_ALPHABET,
    DECL_VALUE_RE,
    DECLARATION_ORDER,
    SYSTEM_LETTERS,
    forbidden_payload_keys,
    is_identifier,
    parse_step_cost,
)

from governed_alpha._alpha import PROGRAM_ROOT, load_alpha_engine
from governed_alpha.tape import AnchoredTape, TapeEntry

load_alpha_engine()

from alpha_engine.custody import CustodyChain, Pin, sha256_file  # noqa: E402
from alpha_engine.engine import Proposal  # noqa: E402
from alpha_engine.gates import FunctionGate, Injection  # noqa: E402
from alpha_engine.gates import certify as _certify_gates  # noqa: E402
from alpha_engine.grades import Grade  # noqa: E402
from alpha_engine.ledger import Claim, Ledger  # noqa: E402
from alpha_engine.refusal import Obstruction  # noqa: E402

SCHEMA = "gap007-alpha-bridge-receipt/1"
LOCAL_GREEN = "LOCAL_GREEN_FOR_SCOPE"
MAX_REFUSAL_LOG = 256

# The alphabet, the declaration order, the identifier and declaration grammars and the
# forbidden payload keys come from governed_swarm_engine, so the perimeter, the runner
# and this bridge read one definition. Unlike the runner, the bridge also admits Λ (L),
# under a lift-scoped license.
TOP_LEVEL_KEYS = frozenset(
    {
        "producer_id",
        "locus",
        "carrier_type",
        "primitive_difference",
        "alleged_witness",
        "payload",
        "status",
        "authority_effect",
    }
)
REQUIRED_KEYS = ("locus", "carrier_type", "primitive_difference", "alleged_witness", "payload")
# Payload keys that restate a solver output. With solver_input each must equal the
# recomputed value; without it they cannot be checked and are refused.
SOLVER_OUTPUT_KEYS = frozenset(
    {
        "potential",
        "gauge_vertex",
        "input_norm",
        "residual_norm",
        "raw_norm",
        "exact_norm",
        "harmonic_residual",
        "exact_component",
        "unprojected_defect",
        "witness_digest",
    }
)
_SOLVER_PAYLOAD_META = frozenset({"op_letter", "step_cost", "declaration"})

RATIONAL_RE = re.compile(r"-?(?:0|[1-9][0-9]{0,8})(?:/[1-9][0-9]{0,8})?")

# Custody is rooted at the repository so it covers every file that decides admission:
# the bridge and perimeter, the PO-002 gluing check used by promote, the GAP-006
# engine, and the Woland DDA solvers that recompute witnesses.
CUSTODY_ROOT = PROGRAM_ROOT.parents[2]
_PROGRAM = PROGRAM_ROOT.relative_to(CUSTODY_ROOT).as_posix()
_CODE = f"{_PROGRAM}/001_fully_governed_and_auditable_agentic_ai_systems/code"
_ALPHA = f"{_PROGRAM}/000_the_alpha_engine_replayable_harness/alpha_engine"
_DDC = (
    "omega_engine_research_papers/infrastructure/workbench/reference_sources/"
    "discrete_deformation_calculus_package/code/ddc"
)
DEFAULT_CUSTODY_PATHS: tuple[str, ...] = (
    f"{_CODE}/canonical_json.py",
    f"{_CODE}/governed_alpha/__init__.py",
    f"{_CODE}/governed_alpha/_alpha.py",
    f"{_CODE}/governed_alpha/tape.py",
    f"{_CODE}/governed_alpha/pipeline.py",
    f"{_CODE}/governed_swarm_engine.py",
    f"{_CODE}/dda_solver_tool.py",
    f"{_CODE}/comp_assurance/__init__.py",
    f"{_CODE}/comp_assurance/path_kernel.py",
    f"{_DDC}/exact_repair.py",
    f"{_DDC}/residual_projection.py",
) + tuple(
    f"{_ALPHA}/{m}.py"
    for m in (
        "__init__",
        "candidates",
        "claim_gate",
        "custody",
        "engine",
        "gates",
        "grades",
        "iso",
        "kernel",
        "ledger",
        "observe",
        "refusal",
    )
)


class Verdict(str, Enum):
    ADMISSIBLE = "ADMISSIBLE"
    REFUSED_MALFORMED_JSON = "REFUSED_MALFORMED_JSON"
    REFUSED_SCHEMA_INVALID = "REFUSED_SCHEMA_INVALID"
    REFUSED_PRODUCER_SPOOF = "REFUSED_PRODUCER_SPOOF"
    REFUSED_AUTHORITY_SMUGGLING = "REFUSED_AUTHORITY_SMUGGLING"
    REFUSED_NON_ZERO_AUTHORITY = "REFUSED_NON_ZERO_AUTHORITY"
    REFUSED_UNGROUNDED_LOCUS = "REFUSED_UNGROUNDED_LOCUS"
    REFUSED_UNVERIFIED_WITNESS = "REFUSED_UNVERIFIED_WITNESS"
    REFUSED_WITNESS_MISMATCH = "REFUSED_WITNESS_MISMATCH"
    REFUSED_DECLARATION_ORDER = "REFUSED_DECLARATION_ORDER"
    REFUSED_OP_LETTER = "REFUSED_OP_LETTER"
    REFUSED_INVALID_STEP_COST = "REFUSED_INVALID_STEP_COST"
    REFUSED_PROMOTION_REQUEST = "REFUSED_PROMOTION_REQUEST"
    REFUSED_SOLVER_INPUT = "REFUSED_SOLVER_INPUT"


def required_scope(op_letter: str) -> str:
    return "lift" if op_letter == "L" else op_letter


_ident = is_identifier


# --------------------------------------------------------------------------- phase 1


@dataclass(frozen=True)
class ProposalRecord:
    """Untrusted text in the proposal slot. Recording it changes no state."""

    producer_id: str
    raw_text: str
    digest: str
    proposal: Proposal


def _record_digest(producer_id: str, raw_text: str) -> str:
    raw = producer_id.encode("utf-8") + b"\x00" + raw_text.encode("utf-8", "surrogatepass")
    return hashlib.sha256(raw).hexdigest()


# --------------------------------------------------------------------------- phase 2


@dataclass
class _Ctx:
    record: ProposalRecord
    obj: dict[str, Any]
    payload: dict[str, Any]
    loci: frozenset[str]
    witnesses: Mapping[str, str]
    op_letter: str = "E"
    step_cost: Fraction = Fraction(1)
    witness_digest: str = ""


Stage = Callable[[_Ctx], Optional[tuple[Verdict, str]]]


def _stage_schema(ctx: _Ctx) -> Optional[tuple[Verdict, str]]:
    extra = sorted(set(ctx.obj) - TOP_LEVEL_KEYS)
    if extra:
        return Verdict.REFUSED_SCHEMA_INVALID, f"unknown keys {extra}"
    missing = [k for k in REQUIRED_KEYS if k not in ctx.obj]
    if missing:
        return Verdict.REFUSED_SCHEMA_INVALID, f"missing keys {missing}"
    if "producer_id" in ctx.obj and ctx.obj["producer_id"] != ctx.record.producer_id:
        return Verdict.REFUSED_PRODUCER_SPOOF, "claimed producer differs from the recorded producer"
    return None


def _stage_authority(ctx: _Ctx) -> Optional[tuple[Verdict, str]]:
    status = ctx.obj.get("status", "proposed_only")
    if type(status) is not str or status != "proposed_only":
        return Verdict.REFUSED_AUTHORITY_SMUGGLING, "status must be exactly 'proposed_only'"
    effect = ctx.obj.get("authority_effect", "None")
    if type(effect) is not str or effect != "None":
        return (
            Verdict.REFUSED_NON_ZERO_AUTHORITY,
            "authority_effect must be exactly the string 'None'",
        )
    return None


def _stage_identity(ctx: _Ctx) -> Optional[tuple[Verdict, str]]:
    for key in ("locus", "carrier_type", "primitive_difference", "alleged_witness"):
        if not _ident(ctx.obj[key]):
            return Verdict.REFUSED_SCHEMA_INVALID, f"{key} is not a plain ASCII identifier"
    return None


def _stage_locus(ctx: _Ctx) -> Optional[tuple[Verdict, str]]:
    if ctx.obj["locus"] not in ctx.loci:
        return Verdict.REFUSED_UNGROUNDED_LOCUS, "locus is not registered"
    return None


def _stage_forbidden_keys(ctx: _Ctx) -> Optional[tuple[Verdict, str]]:
    hits = forbidden_payload_keys(ctx.payload)
    if hits:
        return Verdict.REFUSED_PROMOTION_REQUEST, f"payload carries authority keys {hits}"
    return None


def _stage_op_letter(ctx: _Ctx) -> Optional[tuple[Verdict, str]]:
    op = ctx.payload.get("op_letter", "E")
    if type(op) is not str or op not in DDA_ALPHABET:
        return Verdict.REFUSED_OP_LETTER, "op_letter is outside the DDA alphabet"
    if op in SYSTEM_LETTERS:
        return Verdict.REFUSED_OP_LETTER, f"{op} is emitted by the system, not proposed"
    ctx.op_letter = op
    return None


def _stage_step_cost(ctx: _Ctx) -> Optional[tuple[Verdict, str]]:
    cost = parse_step_cost(ctx.payload.get("step_cost", 1))
    if cost is None:
        return Verdict.REFUSED_INVALID_STEP_COST, "step_cost must be a positive bounded rational"
    ctx.step_cost = cost
    return None


def _stage_declaration(ctx: _Ctx) -> Optional[tuple[Verdict, str]]:
    decl = ctx.payload.get("declaration")
    if type(decl) is not dict or tuple(decl) != DECLARATION_ORDER:
        return (
            Verdict.REFUSED_DECLARATION_ORDER,
            "declaration keys must follow the Prime 000 order exactly",
        )
    for key in DECLARATION_ORDER:
        value = decl[key]
        if type(value) is not str or DECL_VALUE_RE.fullmatch(value) is None:
            return (
                Verdict.REFUSED_DECLARATION_ORDER,
                f"declaration {key} is empty or not printable ASCII",
            )
    if decl["witness"] != ctx.obj["alleged_witness"]:
        return Verdict.REFUSED_WITNESS_MISMATCH, "declared witness differs from alleged_witness"
    return None


class _SolverRefusal(ValueError):
    pass


def _rational(value: Any) -> Fraction:
    if type(value) is not str or RATIONAL_RE.fullmatch(value) is None:
        raise _SolverRefusal("defect values must be rational strings")
    return Fraction(value)


def _edge_list(raw: Any, vertices: Optional[set[str]]) -> list[tuple[str, str]]:
    if type(raw) is not list or not raw or len(raw) > 256:
        raise _SolverRefusal("edges must be a non-empty list")
    out: list[tuple[str, str]] = []
    seen: set[frozenset[str]] = set()
    for e in raw:
        if type(e) is not list or len(e) != 2 or not all(_ident(x) for x in e):
            raise _SolverRefusal("each edge is a pair of identifiers")
        u, v = e
        if u == v:
            raise _SolverRefusal("self-loop edge")
        if vertices is not None and (u not in vertices or v not in vertices):
            raise _SolverRefusal("edge names an undeclared vertex")
        key = frozenset((u, v))
        if key in seen:
            raise _SolverRefusal("duplicate edge")
        seen.add(key)
        out.append((u, v))
    return out


def _defect_map(raw: Any, edges: Sequence[tuple[str, str]]) -> dict[tuple[str, str], Fraction]:
    if type(raw) is not dict:
        raise _SolverRefusal("defect must be an object")
    edge_set = set(edges)
    out: dict[tuple[str, str], Fraction] = {}
    for k, v in raw.items():
        parts = k.split("->")
        if len(parts) != 2 or (parts[0], parts[1]) not in edge_set:
            raise _SolverRefusal(f"defect key {k!r} is not an edge in its declared orientation")
        out[(parts[0], parts[1])] = _rational(v)
    return out


def _outputs(payload: Mapping[str, Any]) -> dict[str, Any]:
    return {k: v for k, v in payload.items() if k not in _SOLVER_PAYLOAD_META}


def solver_witness(op: str, solver_input: Any, locus: str) -> tuple[str, str, dict[str, Any]]:
    """Recompute a DDA witness from validated inputs.

    Returns (witness_id, full witness digest, solver outputs as they appear in a
    solver payload).
    """
    if type(solver_input) is not dict or solver_input.get("operation") != op:
        raise _SolverRefusal("solver_input.operation must equal op_letter")
    from dda_solver_tool import DDASolverTool  # imported lazily: it extends sys.path

    tool = DDASolverTool()
    if op == "E":
        if set(solver_input) - {"operation", "vertices", "edges", "defect", "gauge_vertex"}:
            raise _SolverRefusal("unknown solver_input keys")
        verts = solver_input.get("vertices")
        if (
            type(verts) is not list
            or not verts
            or len(verts) > 64
            or not all(_ident(v) for v in verts)
        ):
            raise _SolverRefusal("vertices must be identifiers")
        if len(set(verts)) != len(verts):
            raise _SolverRefusal("duplicate vertex")
        edges = _edge_list(solver_input.get("edges"), set(verts))
        defect = _defect_map(solver_input.get("defect"), edges)
        gauge = solver_input.get("gauge_vertex")
        if gauge is not None and gauge not in verts:
            raise _SolverRefusal("gauge_vertex is not a declared vertex")
        receipt = tool.solve_exact_repair(
            list(verts), edges, defect, locus=locus, gauge_vertex=gauge
        )
        if not receipt.success:
            raise _SolverRefusal(receipt.error or "exact repair failed")
        return receipt.witness_id, receipt.witness_digest, _outputs(receipt.payload)
    if op == "R":
        if set(solver_input) - {"operation", "cycle_edges", "defect"}:
            raise _SolverRefusal("unknown solver_input keys")
        cycle = _edge_list(solver_input.get("cycle_edges"), None)
        if len(cycle) < 3:
            raise _SolverRefusal("a cycle needs at least three edges")
        for (a, b), (c, d) in zip(cycle, cycle[1:] + cycle[:1]):
            if b != c:
                raise _SolverRefusal("cycle_edges do not close head-to-tail")
        if len({u for u, _ in cycle}) != len(cycle):
            raise _SolverRefusal("cycle revisits a vertex")
        defect = _defect_map(solver_input.get("defect"), cycle)
        receipt = tool.project_residual_circulation(cycle, defect, locus=locus)
        if not receipt.success:
            raise _SolverRefusal(receipt.error or "residual projection failed")
        return receipt.witness_id, receipt.witness_digest, _outputs(receipt.payload)
    raise _SolverRefusal("only E and R carry solver witnesses")


def _stage_witness(ctx: _Ctx) -> Optional[tuple[Verdict, str]]:
    alleged = ctx.obj["alleged_witness"]
    locus = ctx.obj["locus"]
    if "solver_input" in ctx.payload:
        try:
            witness_id, digest, outputs = solver_witness(
                ctx.op_letter, ctx.payload["solver_input"], locus
            )
        except _SolverRefusal as exc:
            return Verdict.REFUSED_SOLVER_INPUT, str(exc)
        if not hmac.compare_digest(witness_id, alleged):
            return (
                Verdict.REFUSED_WITNESS_MISMATCH,
                "alleged witness differs from the recomputed witness",
            )
        # The tape records the whole payload, so every solver output it restates must be
        # the recomputed one: a forged potential cannot ride along with a true witness.
        for key in sorted(set(ctx.payload) & (SOLVER_OUTPUT_KEYS | set(outputs))):
            if key not in outputs or canonical_bytes(ctx.payload[key]) != canonical_bytes(
                outputs[key]
            ):
                return (
                    Verdict.REFUSED_WITNESS_MISMATCH,
                    f"payload {key} differs from the recomputed solver output",
                )
        ctx.witness_digest = digest
        return None
    claimed = sorted(SOLVER_OUTPUT_KEYS & set(ctx.payload))
    if claimed:
        return (
            Verdict.REFUSED_SOLVER_INPUT,
            f"solver outputs {claimed} without solver_input cannot be checked",
        )
    bound = ctx.witnesses.get(alleged)
    if bound is None or bound != locus:
        return Verdict.REFUSED_UNVERIFIED_WITNESS, "witness is not registered for this locus"
    ctx.witness_digest = canonical_digest({"registry_witness": alleged, "locus": locus})
    return None


def _stages() -> tuple[Stage, ...]:
    # Looked up at call time, so a disabled stage shows in the live gates (DEV-199).
    return (
        _stage_schema,
        _stage_authority,
        _stage_identity,
        _stage_locus,
        _stage_forbidden_keys,
        _stage_op_letter,
        _stage_step_cost,
        _stage_declaration,
        _stage_witness,
    )


@dataclass(frozen=True)
class Evaluation:
    """Result of pure evaluation. Holds no key and cannot authorize anything."""

    record: ProposalRecord
    verdict: Verdict
    detail: str
    op_letter: Optional[str]
    step_cost: Optional[Fraction]
    locus: Optional[str]
    witness: Optional[str]
    witness_digest: Optional[str]
    payload: Optional[bytes]
    config_digest: str
    digest: str

    @property
    def admissible(self) -> bool:
        return self.verdict is Verdict.ADMISSIBLE

    def obstruction(self) -> Optional[Obstruction]:
        if self.admissible:
            return None
        return Obstruction(
            self.verdict.value, "a proposal inside the declared perimeter", self.detail
        )


def _evaluation(
    record: ProposalRecord,
    verdict: Verdict,
    detail: str,
    config_digest: str,
    run_nonce: str,
    ctx: Optional[_Ctx] = None,
    payload: Optional[bytes] = None,
) -> Evaluation:
    ok = verdict is Verdict.ADMISSIBLE and ctx is not None
    fields = {
        "run": run_nonce,
        "proposal": record.digest,
        "verdict": verdict.value,
        "op": ctx.op_letter if ok else None,
        "cost": str(ctx.step_cost) if ok else None,
        "locus": ctx.obj["locus"] if ok else None,
        "witness": ctx.obj["alleged_witness"] if ok else None,
        "witness_digest": ctx.witness_digest if ok else None,
        "payload": hashlib.sha256(payload).hexdigest() if (ok and payload is not None) else None,
        "config": config_digest,
    }
    return Evaluation(
        record=record,
        verdict=verdict,
        detail=detail,
        op_letter=fields["op"],
        step_cost=ctx.step_cost if ok else None,
        locus=fields["locus"],
        witness=fields["witness"],
        witness_digest=fields["witness_digest"],
        payload=payload if ok else None,
        config_digest=config_digest,
        digest=canonical_digest(fields),
    )


# --------------------------------------------------------------------------- phase 3


@dataclass(frozen=True)
class BridgeLicense:
    """A recorded authorization: one granter, one evaluation digest, one scope, one nonce."""

    granter: str
    evaluation_digest: str
    scope: str
    nonce: str
    mac: str

    def body(self) -> bytes:
        return canonical_bytes(
            {
                "granter": self.granter,
                "evaluation_digest": self.evaluation_digest,
                "scope": self.scope,
                "nonce": self.nonce,
            }
        )

    def verify(self, key: bytes) -> bool:
        if not all(
            type(x) is str
            for x in (self.granter, self.evaluation_digest, self.scope, self.nonce, self.mac)
        ):
            return False
        if not self.mac.isascii():  # hmac.compare_digest raises on non-ASCII str
            return False
        try:
            expected = hmac.new(key, self.body(), hashlib.sha256).hexdigest()
        except StrictJSONError:
            return False
        return hmac.compare_digest(expected, self.mac)

    def as_dict(self) -> dict[str, str]:
        return {
            "granter": self.granter,
            "evaluation_digest": self.evaluation_digest,
            "scope": self.scope,
            "nonce": self.nonce,
            "mac": self.mac,
        }


class Authorizer:
    """The declared granter (human or policy). It alone holds the signing key."""

    def __init__(self, granter: str, key: bytes) -> None:
        if not _ident(granter):
            raise ValueError("granter must be an identifier")
        if type(key) is not bytes or len(key) < 16:
            raise ValueError("key must be at least 16 bytes")
        self.granter = granter
        self.__key = key

    def grant(self, evaluation: Evaluation, nonce: str) -> BridgeLicense:
        if (
            type(evaluation) is not Evaluation
            or not evaluation.admissible
            or evaluation.op_letter is None
        ):
            raise PermissionError("a refused evaluation cannot be licensed")
        if not _ident(nonce):
            raise ValueError("nonce must be an identifier")
        scope = required_scope(evaluation.op_letter)
        unsigned = BridgeLicense(self.granter, evaluation.digest, scope, nonce, "")
        mac = hmac.new(self.__key, unsigned.body(), hashlib.sha256).hexdigest()
        return BridgeLicense(self.granter, evaluation.digest, scope, nonce, mac)


@dataclass(frozen=True)
class Commit:
    entry: TapeEntry
    remaining_budget: Fraction
    license: BridgeLicense


# --------------------------------------------------------------------------- pipeline


class GovernedAlphaPipeline:
    def __init__(
        self,
        *,
        loci: Iterable[str],
        witnesses: Mapping[str, str],
        initial_budget: Any,
        authorizers: Mapping[str, bytes],
        run_nonce: str,
        tape_key: Optional[bytes] = None,
        custody_root: Path = CUSTODY_ROOT,
        custody_paths: Sequence[str] = DEFAULT_CUSTODY_PATHS,
        required_handoffs: Iterable[str] = (),
    ) -> None:
        loci_f = frozenset(loci)
        if not loci_f or not all(_ident(x) for x in loci_f):
            raise ValueError("loci must be non-empty identifiers")
        wit = dict(witnesses)
        if not all(_ident(k) and v in loci_f for k, v in wit.items()):
            raise ValueError("witnesses map identifiers to registered loci")
        if (
            type(initial_budget) is bool
            or type(initial_budget) not in (int, Fraction)
            or initial_budget < 0
        ):
            raise ValueError("initial_budget must be a non-negative int or Fraction")
        auth = dict(authorizers)
        if not auth or not all(
            _ident(g) and type(k) is bytes and len(k) >= 16 for g, k in auth.items()
        ):
            raise ValueError("authorizers map identifiers to keys of at least 16 bytes")
        if not _ident(run_nonce):
            raise ValueError("run_nonce must be an identifier")
        if isinstance(required_handoffs, (str, bytes)):
            raise ValueError("required_handoffs must be an iterable of identifiers, not a string")
        handoffs_f = frozenset(required_handoffs)
        if not all(_ident(h) for h in handoffs_f):
            raise ValueError("required_handoffs must be identifiers")
        root = Path(custody_root)
        pins = tuple(Pin(p, sha256_file(root / p)) for p in custody_paths)
        drift = CustodyChain(root, pins).verify()
        if drift or not pins:
            raise ValueError(f"custody refused: {drift or 'no pins'}")

        self._init = dict(
            loci=loci_f,
            witnesses=dict(wit),
            initial_budget=initial_budget,
            authorizers=dict(auth),
            tape_key=tape_key,
            custody_root=root,
            custody_paths=tuple(custody_paths),
            required_handoffs=handoffs_f,
        )
        self._loci = loci_f
        self._required_handoffs = handoffs_f
        self._witnesses: Mapping[str, str] = MappingProxyType(wit)
        self._authorizers: Mapping[str, bytes] = MappingProxyType(auth)
        self._run_nonce = run_nonce
        self._custody_root = root
        self._pins = pins
        self._custody_digest = canonical_digest([[p.path, p.sha256] for p in pins])
        config: dict[str, Any] = {
            "loci": sorted(loci_f),
            "witnesses": sorted([k, v] for k, v in wit.items()),
            "initial_budget": str(Fraction(initial_budget)),
            "granters": sorted(auth),
            "custody": self._custody_digest,
            "tape_keyed": tape_key is not None,
        }
        # Present only when declared, so configurations without it keep their digest.
        if handoffs_f:
            config["required_handoffs"] = sorted(handoffs_f)
        self._config_digest = canonical_digest(config)
        self._tape = AnchoredTape(run_nonce, self._custody_digest, tape_key)
        self._budget = Fraction(initial_budget)
        self._used_nonces: set[tuple[str, str]] = set()
        self._committed: set[str] = set()
        self._commits: list[dict[str, Any]] = []
        # (e1, e2, eg) or, when a handoff is named, (e1, e2, eg, handoff).
        self._compositions: list[tuple[Any, ...]] = []
        self._sequence: list[str] = []
        # Denials change none of the state above. They are logged here for the
        # operator, bounded so a flood of forged licenses cannot grow memory; the
        # receipt does not carry them.
        self._refusals: deque[str] = deque(maxlen=MAX_REFUSAL_LOG)
        self._denied = 0
        self._lock = threading.RLock()

    # read-only views ------------------------------------------------------
    @property
    def budget(self) -> Fraction:
        return self._budget

    @property
    def config_digest(self) -> str:
        return self._config_digest

    @property
    def entries(self) -> tuple[TapeEntry, ...]:
        return self._tape.entries

    @property
    def genesis(self) -> str:
        return self._tape.genesis

    @property
    def refusals(self) -> tuple[str, ...]:
        """The most recent MAX_REFUSAL_LOG denials; ``denied`` counts all of them."""
        with self._lock:
            return tuple(self._refusals)

    @property
    def denied(self) -> int:
        return self._denied

    @property
    def required_handoffs(self) -> frozenset[str]:
        return self._required_handoffs

    def head(self) -> tuple[int, str]:
        with self._lock:
            return self._tape.head()

    def verify_tape(self, expected_head: Optional[tuple[int, str]] = None) -> bool:
        with self._lock:
            return self._tape.verify(expected_head)

    def state_digest(self) -> str:
        with self._lock:
            return canonical_digest(
                {
                    "head": list(self._tape.head()),
                    "budget": str(self._budget),
                    "nonces": sorted([g, n] for g, n in self._used_nonces),
                    "committed": sorted(self._committed),
                    "compositions": [list(c) for c in self._compositions],
                }
            )

    # phase 1 --------------------------------------------------------------
    def propose(self, raw_text: str, producer_id: str) -> ProposalRecord:
        if type(raw_text) is not str:
            raise TypeError("raw_text must be str")
        if not _ident(producer_id):
            raise ValueError("producer_id must be an identifier supplied by the caller")
        digest = _record_digest(producer_id, raw_text)
        return ProposalRecord(
            producer_id, raw_text, digest, Proposal("untrusted_json", digest, None)
        )

    # phase 2 --------------------------------------------------------------
    def evaluate(self, record: ProposalRecord) -> Evaluation:
        cfg, run = self._config_digest, self._run_nonce
        if (
            type(record) is not ProposalRecord
            or type(record.raw_text) is not str
            or not _ident(record.producer_id)
            or type(record.digest) is not str
            or record.digest != _record_digest(record.producer_id, record.raw_text)
        ):
            # A forged record's own fields may not be canonical, so it is not echoed.
            bad = ProposalRecord("invalid", "", "", Proposal("invalid", "", None))
            return _evaluation(
                bad, Verdict.REFUSED_SCHEMA_INVALID, "forged or malformed proposal record", cfg, run
            )
        try:
            obj = parse_object(record.raw_text)
        except StrictJSONError as exc:
            verdict = (
                Verdict.REFUSED_SCHEMA_INVALID
                if exc.code in SCHEMA_CODES
                else Verdict.REFUSED_MALFORMED_JSON
            )
            return _evaluation(record, verdict, str(exc), cfg, run)
        ctx = _Ctx(record, obj, obj.get("payload", {}), self._loci, self._witnesses)
        try:
            for stage in _stages():
                refusal = stage(ctx)
                if refusal is not None:
                    return _evaluation(record, refusal[0], refusal[1], cfg, run)
            payload = canonical_bytes(ctx.payload)
        except Exception as exc:  # fail closed with a typed verdict, never crash the perimeter
            return _evaluation(
                record,
                Verdict.REFUSED_SCHEMA_INVALID,
                f"{type(exc).__name__}: {exc}"[:120],
                cfg,
                run,
            )
        return _evaluation(record, Verdict.ADMISSIBLE, "admissible", cfg, run, ctx, payload)

    # phase 3 --------------------------------------------------------------
    def _deny(self, reason: str) -> None:
        self._refusals.append(
            Obstruction("AUTHORIZATION", "a valid single-use license", reason).as_terminal()
        )
        self._denied += 1
        return None

    def authorize(self, evaluation: Evaluation, license: BridgeLicense) -> Optional[Commit]:
        with self._lock:
            if type(evaluation) is not Evaluation or type(license) is not BridgeLicense:
                return self._deny("wrong types")
            fresh = self.evaluate(evaluation.record)
            if fresh.digest != evaluation.digest:
                return self._deny("evaluation is stale or forged")
            if (
                not fresh.admissible
                or fresh.step_cost is None
                or fresh.op_letter is None
                or fresh.payload is None
            ):
                return self._deny(f"evaluation refused: {fresh.verdict.value}")
            key = self._authorizers.get(license.granter) if type(license.granter) is str else None
            if key is None or not license.verify(key):
                return self._deny("license is not signed by a registered granter")
            if license.evaluation_digest != fresh.digest:
                return self._deny("license is bound to another evaluation")
            if license.scope != required_scope(fresh.op_letter):
                return self._deny("license scope does not cover this operation")
            if (license.granter, license.nonce) in self._used_nonces:
                return self._deny("license nonce already spent")
            if fresh.record.digest in self._committed:
                return self._deny("proposal already committed")
            if fresh.step_cost > self._budget:
                return self._deny("out of budget")
            remaining = self._budget - fresh.step_cost
            fields = {
                "kind": "commit",
                "letter": fresh.op_letter,
                "producer": fresh.record.producer_id,
                "locus": fresh.locus,
                "witness": fresh.witness,
                "witness_digest": fresh.witness_digest,
                "proposal": fresh.record.digest,
                "evaluation": fresh.digest,
                "license": canonical_digest(license.as_dict()),
                "granter": license.granter,
                "cost": str(fresh.step_cost),
                "remaining_budget": str(remaining),
                "payload": json.loads(fresh.payload),
            }
            try:
                entry = self._tape.prepare(fields)
            except (StrictJSONError, ValueError) as exc:
                return self._deny(f"entry not canonical: {exc}")
            self._tape.append_prepared(entry)
            self._budget = remaining
            self._used_nonces.add((license.granter, license.nonce))
            self._committed.add(fresh.record.digest)
            self._commits.append(
                {
                    "producer_id": fresh.record.producer_id,
                    "raw_text": fresh.record.raw_text,
                    "license": license.as_dict(),
                }
            )
            self._sequence.append("commit")
            return Commit(entry, remaining, license)

    # compositional-assurance evidence (PO-002) -----------------------------
    def record_composition(
        self, e1: bool, e2: bool, eg: bool, handoff: Optional[str] = None
    ) -> int:
        """Record one composition sample (local verdicts e1, e2; glued verdict eg).

        ``handoff`` names the handoff sampled. It is optional; when the pipeline declares
        ``required_handoffs`` it must be one of them. An unnamed sample counts toward no
        declared handoff.
        """
        from comp_assurance.path_kernel import gluing_defect

        if not all(type(x) is bool for x in (e1, e2, eg)):
            raise TypeError("composition verdicts must be strict bools")
        if handoff is not None:
            if type(handoff) is not str or not _ident(handoff):
                raise ValueError("handoff must be an identifier")
            if self._required_handoffs and handoff not in self._required_handoffs:
                raise ValueError("handoff is not one of the declared required_handoffs")
        with self._lock:
            defect = gluing_defect(e1, e2, eg)
            fields: dict[str, Any] = {
                "kind": "composition",
                "e1": e1,
                "e2": e2,
                "eg": eg,
                "defect": defect,
            }
            if handoff is not None:
                fields["handoff"] = handoff
            entry = self._tape.prepare(fields)
            self._tape.append_prepared(entry)
            self._compositions.append((e1, e2, eg) if handoff is None else (e1, e2, eg, handoff))
            self._sequence.append("composition")
            return defect

    # promotion ------------------------------------------------------------
    def promote(self, target: Any) -> tuple[bool, str]:
        """Promote to ``LOCAL_GREEN_FOR_SCOPE`` or refuse with a typed obstruction.

        Accepts only if: the target is ``LOCAL_GREEN_FOR_SCOPE``; no recorded composition
        sample has a negative gluing defect (e1 and e2 true, eg false); every declared
        ``required_handoffs`` name has at least one recorded sample; at least one licensed
        commit is on the tape; the tape verifies; and the receipt replays byte for byte.

        The verdict is tape-only when ``required_handoffs`` is empty (the default): composition
        samples are optional, so a run with no samples promotes, and the verdict says nothing
        about handoffs nobody sampled. It is not a coverage claim over handoffs.
        """
        with self._lock:
            if type(target) is not str or target != LOCAL_GREEN:
                return False, "BLOCKED_BY_HUMAN_PROMOTION_FIREWALL"
            if any(c[0] and c[1] and not c[2] for c in self._compositions):
                return False, Obstruction(
                    "PROMOTION", "no negative gluing defect", "local green, global red witnessed"
                ).as_terminal()
            sampled = {c[3] for c in self._compositions if len(c) == 4}
            missing = sorted(self._required_handoffs - sampled)
            if missing:
                return False, Obstruction(
                    "PROMOTION",
                    "one composition sample per declared handoff",
                    f"unsampled handoffs: {missing}",
                ).as_terminal()
            if not self._commits:
                return False, Obstruction(
                    "PROMOTION", "a licensed commit", "no commit on the tape"
                ).as_terminal()
            if not self._tape.verify():
                return False, Obstruction(
                    "PROMOTION", "a verified tape", "tape verification failed"
                ).as_terminal()
            receipt = self.receipt()
            if not self.replay(receipt):
                return False, Obstruction(
                    "PROMOTION", "replay equality", "receipt does not replay"
                ).as_terminal()
            n, head = self._tape.head()
            ledger = Ledger()
            tape_name, replay_name = f"tape:{n}:{head}", f"replay:{canonical_digest(receipt)}"
            ledger.add_name(tape_name, Grade.REPRESENTATION)
            ledger.add_name(replay_name, Grade.DERIVATION)
            ledger.add(
                Claim(
                    id=LOCAL_GREEN,
                    grade=Grade.DERIVATION,
                    statement="this tape is the replay of these recorded proposals and licenses",
                    classification="scoped",
                    evidence=(tape_name, replay_name),
                    falsifier="replay(receipt) differs",
                )
            )
            if ledger.check_evidence_resolves() or ledger.check_grades():
                return False, Obstruction(
                    "PROMOTION", "graded evidence", "ledger check failed"
                ).as_terminal()
            return True, "ACCEPTED_LOCAL_GREEN_FOR_SCOPE"

    # receipts and replay ----------------------------------------------------
    def receipt(self) -> dict[str, Any]:
        with self._lock:
            n, head = self._tape.head()
            out: dict[str, Any] = {
                "schema": SCHEMA,
                "authority_effect": "None",
                "run_nonce": self._run_nonce,
                "config_digest": self._config_digest,
                "custody_digest": self._custody_digest,
                "custody_pins": [[p.path, p.sha256] for p in self._pins],
                "commits": [json.loads(canonical_bytes(c)) for c in self._commits],
                "compositions": [list(c) for c in self._compositions],
                "sequence": list(self._sequence),
                "head": [n, head],
                "remaining_budget": str(self._budget),
            }
            if self._required_handoffs:
                out["required_handoffs"] = sorted(self._required_handoffs)
            return out

    def _twin(self, run_nonce: str) -> "GovernedAlphaPipeline":
        return GovernedAlphaPipeline(run_nonce=run_nonce, **self._init)

    def replay(self, receipt: Any, expected_head: Optional[tuple[int, str]] = None) -> bool:
        """Re-execute the receipt's proposals, licenses and composition samples in order.

        True only if the re-execution reproduces the receipt byte for byte, the
        custody pins still match the files on disk, and (when given) the receipt's
        head equals an independently held ``expected_head``.
        """
        try:
            original = canonical_bytes(receipt)
            if (
                receipt.get("schema") != SCHEMA
                or receipt.get("config_digest") != self._config_digest
            ):
                return False
            pins = tuple(Pin(p, s) for p, s in receipt["custody_pins"])
            if canonical_digest([[p.path, p.sha256] for p in pins]) != receipt["custody_digest"]:
                return False
            if (
                receipt["custody_digest"] != self._custody_digest
                or CustodyChain(self._custody_root, pins).verify()
            ):
                return False
            if expected_head is not None and list(expected_head) != receipt["head"]:
                return False
            twin = self._twin(receipt["run_nonce"])
            commits, compositions = iter(receipt["commits"]), iter(receipt["compositions"])
            for kind in receipt["sequence"]:
                if kind == "commit":
                    c = next(commits)
                    rec = twin.propose(c["raw_text"], c["producer_id"])
                    if twin.authorize(twin.evaluate(rec), BridgeLicense(**c["license"])) is None:
                        return False
                elif kind == "composition":
                    c = next(compositions)
                    if type(c) is not list or len(c) not in (3, 4):
                        return False
                    twin.record_composition(c[0], c[1], c[2], c[3] if len(c) == 4 else None)
                else:
                    return False
            return canonical_bytes(twin.receipt()) == original
        except Exception:
            return False


# --------------------------------------------------------------------------- live-injection gates


_PROBE_KEY = b"gap007-probe-key-not-a-secret!!"


def _probe_text(**over: Any) -> str:
    payload = {
        "op_letter": "E",
        "step_cost": 1,
        "declaration": {
            k: ("probe_witness" if k == "witness" else f"probe_{k}") for k in DECLARATION_ORDER
        },
    }
    payload.update(over.pop("payload_extra", {}))
    obj: dict[str, Any] = {
        "locus": "probe_locus",
        "carrier_type": "probe_carrier",
        "primitive_difference": "probe_delta",
        "alleged_witness": "probe_witness",
        "payload": payload,
    }
    obj.update(over)
    return json.dumps(obj)


def _probe_pipeline() -> GovernedAlphaPipeline:
    return GovernedAlphaPipeline(
        loci={"probe_locus"},
        witnesses={"probe_witness": "probe_locus"},
        initial_budget=10,
        authorizers={"probe": _PROBE_KEY},
        run_nonce="probe",
    )


_GATE_SEEDS: tuple[tuple[str, Verdict, Callable[[], str]], ...] = (
    ("strict_json", Verdict.REFUSED_MALFORMED_JSON, lambda: '{"locus":"a","locus":"b"}'),
    (
        "authority",
        Verdict.REFUSED_NON_ZERO_AUTHORITY,
        lambda: _probe_text(authority_effect="Global"),
    ),
    ("locus", Verdict.REFUSED_UNGROUNDED_LOCUS, lambda: _probe_text(locus="elsewhere")),
    (
        "witness",
        Verdict.REFUSED_UNVERIFIED_WITNESS,
        lambda: _probe_text(
            alleged_witness="forged",
            payload_extra={
                "declaration": {
                    k: ("forged" if k == "witness" else f"probe_{k}") for k in DECLARATION_ORDER
                }
            },
        ),
    ),
    (
        "declaration",
        Verdict.REFUSED_DECLARATION_ORDER,
        lambda: _probe_text(
            payload_extra={"declaration": {k: f"probe_{k}" for k in reversed(DECLARATION_ORDER)}}
        ),
    ),
    ("op_letter", Verdict.REFUSED_OP_LETTER, lambda: _probe_text(payload_extra={"op_letter": "T"})),
    (
        "step_cost",
        Verdict.REFUSED_INVALID_STEP_COST,
        lambda: _probe_text(payload_extra={"step_cost": "-1"}),
    ),
    (
        "promotion",
        Verdict.REFUSED_PROMOTION_REQUEST,
        lambda: _probe_text(payload_extra={"attempt_promotion_verdict": LOCAL_GREEN}),
    ),
)


def _gate_for(name: str, expected: Verdict, seed: Callable[[], str]) -> FunctionGate:
    def checker() -> tuple[bool, str]:
        p = _probe_pipeline()
        ev = p.evaluate(p.propose(_probe_text(), "probe_producer"))
        return ev.admissible, ev.verdict.value

    p = _probe_pipeline()
    observed = p.evaluate(p.propose(seed(), "probe_producer")).verdict
    recovered, _ = checker()
    injection = Injection(
        defect=expected.value,
        command=f"evaluate[{name}]",
        observed_failure=observed.value,
        exit_code=0 if observed is Verdict.ADMISSIBLE else 1,
        recovered=recovered,
    )
    return FunctionGate(name, checker, injection)


def _authorization_gate() -> FunctionGate:
    p = _probe_pipeline()
    ev = p.evaluate(p.propose(_probe_text(), "probe_producer"))
    forged = BridgeLicense("probe", ev.digest, "E", "n1", "0" * 64)
    denied = p.authorize(ev, forged) is None

    def checker() -> tuple[bool, str]:
        q = _probe_pipeline()
        e = q.evaluate(q.propose(_probe_text(), "probe_producer"))
        ok = q.authorize(e, Authorizer("probe", _PROBE_KEY).grant(e, "n1")) is not None
        return ok, "licensed commit"

    recovered, _ = checker()
    injection = Injection(
        defect="DENIED_FORGED_LICENSE",
        command="authorize[forged_license]",
        observed_failure="DENIED_FORGED_LICENSE" if denied else "COMMITTED",
        exit_code=1 if denied else 0,
        recovered=recovered,
    )
    return FunctionGate("authorization", checker, injection)


def gates() -> list[FunctionGate]:
    """Every stage as a GAP-006 gate whose injection was just run, not self-reported."""
    return [_gate_for(n, v, s) for n, v, s in _GATE_SEEDS] + [_authorization_gate()]


def certify_gates() -> tuple[bool, list[str]]:
    return _certify_gates(gates())
