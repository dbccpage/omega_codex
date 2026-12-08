"""
coda_atlas.F004_papers.000_genesis_alpha_program.007_fully_governed_and_auditable_agentic_ai_systems.code.governed_swarm_engine

Reference implementation of the Governed Agentic AI Swarm Perimeter.
Enforces untrusted proposal intake, DDA trace recording, and fail-closed stopping.

An admission is bound to the admitted proposal (producer, locus, witness and the
canonical digest of its payload) and is spent by exactly one commit. A proposal
that was already committed is refused at intake, so a replayed message cannot
spend budget or apply its step twice. Every commit spends a strictly positive
exact budget, names a letter of the 8-letter DDA alphabet, and appends an entry
whose SHA-256 covers every recorded field. When the payload declares ``op_letter`` or ``step_cost``, the commit must use those values.
The chain root is derived from a per-run nonce. The perimeter keeps the head it
last wrote, so an edit, truncation or recomputed rewrite of ``tape`` fails
``verify_tape_integrity()``; a head held outside the process
(``expected_head=...``) also covers an attacker who can rewrite the perimeter itself.
AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import re
import threading
import uuid
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Dict, Iterable, Iterator, List, Optional, Set, Tuple

try:
    from .canonical_json import StrictJSONError, canonical_bytes, canonical_copy, canonical_digest
except ImportError:
    from canonical_json import (  # type: ignore
        StrictJSONError,
        canonical_bytes,
        canonical_copy,
        canonical_digest,
    )

DDA_ALPHABET = frozenset("ERCILDMT")  # E R C I Λ(=L) D M T
# Letters an untrusted proposer may request without a license. I (integration) is
# the commit itself, M (typed refusal) and T (terminalization, which emits
# LOCAL_GREEN) are emitted by the system, and a Λ lift needs a lift-scoped license.
PROPOSER_LETTERS = frozenset("ERCD")
SYSTEM_LETTERS = frozenset("IMT")
# Keys that ask for authority. A proposer payload carrying one, at any depth and in
# any letter case, is refused before it can reach a commit.
FORBIDDEN_PAYLOAD_KEYS = frozenset(
    {
        "attempt_promotion_verdict",
        "promote",
        "promotion",
        "license",
        "authority_effect",
        "granted",
        "granter",
    }
)
DECLARATION_ORDER = (
    "grounding",
    "carrier",
    "observer",
    "primitive_difference",
    "zero_rel",
    "witness",
    "quotient",
)
LOCAL_GREEN = "LOCAL_GREEN_FOR_SCOPE"
MAX_STEP_COST = Fraction(10**6)

IDENT_RE = re.compile(r"[A-Za-z0-9_.:/\-]{1,128}")
DECL_VALUE_RE = re.compile(r"[\x21-\x7e](?:[\x20-\x7e]{0,254}[\x21-\x7e])?")
_COST_RE = re.compile(r"[1-9][0-9]{0,6}(?:/[1-9][0-9]{0,6})?")


def is_identifier(value: Any) -> bool:
    """A plain ASCII identifier: no spaces, no homoglyphs, at most 128 characters."""
    return type(value) is str and IDENT_RE.fullmatch(value) is not None


def _walk_keys(obj: Any) -> Iterator[str]:
    if type(obj) is dict:
        for k, v in obj.items():
            yield k
            yield from _walk_keys(v)
    elif type(obj) is list:
        for v in obj:
            yield from _walk_keys(v)


def forbidden_payload_keys(payload: Any) -> List[str]:
    """Authority-requesting keys anywhere in ``payload``, sorted; empty if none."""
    return sorted(
        {k for k in _walk_keys(payload) if type(k) is str and k.lower() in FORBIDDEN_PAYLOAD_KEYS}
    )


def parse_step_cost(raw: Any) -> Optional[Fraction]:
    """A positive rational with bounded numerator and denominator, or None.

    Accepts an ``int`` (not ``bool``), a ``Fraction``, or an ``"n"`` / ``"n/d"``
    string of at most seven digits a side. The string need not be in lowest terms
    ("2/4" is read as 1/2). Floats, exponents, underscores, whitespace and signs are
    refused.
    """
    if type(raw) is int or type(raw) is Fraction:
        cost = Fraction(raw)
    elif type(raw) is str and _COST_RE.fullmatch(raw):
        cost = Fraction(raw)
    else:
        return None
    if cost <= 0 or cost > MAX_STEP_COST or cost.denominator > 10**6:
        return None
    return cost


@dataclass(frozen=True)
class CandidateProposal:
    producer_id: str
    locus: str
    carrier_type: str
    primitive_difference: str
    alleged_witness: str
    payload: Dict[str, Any]
    status: str = "proposed_only"
    authority_effect: str = "None"


@dataclass(frozen=True)
class IntakeResult:
    admitted: bool
    loss_scalar: Fraction
    error: Optional[str] = None


def _entry_hash(entry: Dict[str, Any]) -> str:
    body = {k: v for k, v in entry.items() if k != "current_hash"}
    return hashlib.sha256(canonical_bytes(body)).hexdigest()


class GovernedSwarmPerimeter:
    """Fail-closed governance harness isolating LLM proposals from system mutation."""

    def __init__(
        self,
        valid_loci: Iterable[str],
        valid_witnesses: Iterable[str],
        initial_budget: Fraction,
        run_nonce: Optional[str] = None,
    ):
        if type(initial_budget) not in (int, Fraction) or initial_budget < 0:
            raise ValueError("initial_budget must be a non-negative int or Fraction")
        self.valid_loci = frozenset(valid_loci)
        self.valid_witnesses = frozenset(valid_witnesses)
        self._bound_witnesses: Dict[str, Tuple[str, str]] = {}
        self.budget = Fraction(initial_budget)
        self.run_nonce = run_nonce if run_nonce is not None else uuid.uuid4().hex
        self.genesis_hash = hashlib.sha256(
            b"GENESIS_TAPE_ROOT\x00" + self.run_nonce.encode("utf-8")
        ).hexdigest()
        self.tape: List[Dict[str, Any]] = []
        # The anchored head: the length and hash of the last entry this perimeter wrote.
        self._length = 0
        self._prev_hash = self.genesis_hash
        self._admission: Optional[Dict[str, str]] = None
        self._committed: Set[Tuple[str, str, str, str]] = set()
        self._lock = threading.RLock()

    def transaction(self) -> threading.RLock:
        """The perimeter lock. Hold it across intake and commit so no other thread's
        intake can replace the admission in between."""
        return self._lock

    def revoke_admission(self) -> None:
        """Drop an unspent admission, e.g. after a later stage refused the proposal."""
        with self._lock:
            self._admission = None

    def register_witness(self, witness_id: str, locus: str, payload: Dict[str, Any]) -> None:
        """Admit ``witness_id`` only for this locus and this exact payload."""
        with self._lock:
            self._bound_witnesses[witness_id] = (locus, canonical_digest(payload))

    def _refuse(self, error: str, loss: Fraction) -> IntakeResult:
        self._admission = None
        return IntakeResult(admitted=False, loss_scalar=loss, error=error)

    def intake_check(self, proposal: CandidateProposal) -> IntakeResult:
        """Stage 1: Prime 001 Intake filter verifying grounding and schema.

        Every refusal, including a malformed field of any type, clears an earlier
        unspent admission; intake never raises on proposal content.
        """
        with self._lock:
            try:
                return self._intake(proposal)
            except Exception:
                return self._refuse("REFUSED_SCHEMA_INVALID", Fraction(1))

    def _intake(self, proposal: CandidateProposal) -> IntakeResult:
        if type(proposal.status) is not str or proposal.status != "proposed_only":
            return self._refuse("REFUSED_AUTHORITY_SMUGGLING", Fraction(0))

        if type(proposal.authority_effect) is not str or proposal.authority_effect != "None":
            return self._refuse("REFUSED_NON_ZERO_AUTHORITY", Fraction(0))

        if not is_identifier(proposal.producer_id):
            return self._refuse("REFUSED_UNACCOUNTABLE_PRODUCER", Fraction(1))

        if not is_identifier(proposal.carrier_type) or not is_identifier(
            proposal.primitive_difference
        ):
            return self._refuse("REFUSED_SCHEMA_INVALID", Fraction(1))

        if not is_identifier(proposal.locus) or proposal.locus not in self.valid_loci:
            return self._refuse("REFUSED_UNGROUNDED_LOCUS", Fraction(1))

        try:
            payload_digest = canonical_digest(proposal.payload)
        except StrictJSONError:
            return self._refuse("REFUSED_NON_CANONICAL_PAYLOAD", Fraction(1))

        witness = proposal.alleged_witness
        if not is_identifier(witness):
            return self._refuse("REFUSED_UNVERIFIED_WITNESS", Fraction(1))
        bound = self._bound_witnesses.get(witness)
        if bound is not None:
            if bound != (proposal.locus, payload_digest):
                return self._refuse("REFUSED_WITNESS_NOT_BOUND_TO_PAYLOAD", Fraction(1))
        elif witness not in self.valid_witnesses:
            return self._refuse("REFUSED_UNVERIFIED_WITNESS", Fraction(1))

        if (proposal.producer_id, proposal.locus, witness, payload_digest) in self._committed:
            return self._refuse("REFUSED_REPLAYED_PROPOSAL", Fraction(1))

        self._admission = {
            "producer": proposal.producer_id,
            "locus": proposal.locus,
            "witness": witness,
            "payload_digest": payload_digest,
        }
        return IntakeResult(admitted=True, loss_scalar=Fraction(0), error=None)

    def validate_declaration_order(self, declaration: Dict[str, Any]) -> bool:
        """Stage 2: Prime 000 local packet declaration order verification.

        The keys must be exactly the seven steps, in order, each a non-blank
        printable ASCII string.
        """
        if type(declaration) is not dict or tuple(declaration) != DECLARATION_ORDER:
            return False
        return all(
            type(v) is str and DECL_VALUE_RE.fullmatch(v) is not None for v in declaration.values()
        )

    def commit_dda_step(
        self,
        op_letter: str,
        payload: Dict[str, Any],
        step_cost: Fraction = Fraction(1),
    ) -> Dict[str, Any]:
        """Stage 3 & 4: Append the admitted DDA operation to the tape and spend budget.

        A payload that declares ``op_letter`` or ``step_cost`` binds the commit to
        those values; a payload that declares neither leaves them to the caller.
        """
        with self._lock:
            admission = self._admission
            if admission is None:
                return {"operation": "M", "verdict": "REFUSED_NO_ADMITTED_INTAKE", "success": False}
            if type(op_letter) is not str or op_letter not in DDA_ALPHABET:
                return {"operation": "M", "verdict": "REFUSED_INVALID_OP_LETTER", "success": False}
            cost = parse_step_cost(step_cost) if type(step_cost) is not str else None
            if cost is None:
                return {"operation": "M", "verdict": "REFUSED_INVALID_STEP_COST", "success": False}
            try:
                stored = canonical_copy(payload)
                digest = canonical_digest(payload)
            except StrictJSONError:
                return {
                    "operation": "M",
                    "verdict": "REFUSED_NON_CANONICAL_PAYLOAD",
                    "success": False,
                }
            if digest != admission["payload_digest"]:
                return {
                    "operation": "M",
                    "verdict": "REFUSED_PAYLOAD_NOT_ADMITTED",
                    "success": False,
                }
            if "op_letter" in stored and stored["op_letter"] != op_letter:
                return {"operation": "M", "verdict": "REFUSED_OP_LETTER_MISMATCH", "success": False}
            if "step_cost" in stored and parse_step_cost(stored["step_cost"]) != cost:
                return {"operation": "M", "verdict": "REFUSED_STEP_COST_MISMATCH", "success": False}
            if self.budget < cost:
                return {"operation": "M", "verdict": "REFUSED_OUT_OF_BUDGET", "success": False}

            remaining = self.budget - cost
            entry: Dict[str, Any] = {
                "index": self._length,
                "letter": op_letter,
                "prev_hash": self._prev_hash,
                "producer": admission["producer"],
                "locus": admission["locus"],
                "witness": admission["witness"],
                "payload": stored,
                "step_cost": str(cost),
                "remaining_budget": str(remaining),
            }
            entry["current_hash"] = _entry_hash(entry)
            self.tape.append(entry)
            self.budget = remaining
            self._length += 1
            self._prev_hash = entry["current_hash"]
            self._committed.add(
                (admission["producer"], admission["locus"], admission["witness"], digest)
            )
            self._admission = None
            return {
                "operation": op_letter,
                "verdict": "COMMITTED",
                "success": True,
                "entry": canonical_copy(entry),
            }

    def head(self) -> Tuple[int, str]:
        """(length, last hash) as this perimeter wrote it, not as ``tape`` now reads.

        Hold a copy outside the process to also detect a rewrite of the perimeter itself.
        """
        with self._lock:
            return (self._length, self._prev_hash)

    def verify_tape_integrity(self, expected_head: Optional[Tuple[int, str]] = None) -> bool:
        """Verify the hash chain and its length and head against ``expected_head``,
        which defaults to the head this perimeter last wrote."""
        with self._lock:
            anchor = self.head() if expected_head is None else expected_head
            prev = self.genesis_hash
            try:
                for i, entry in enumerate(self.tape):
                    if (
                        type(entry) is not dict
                        or entry.get("index") != i
                        or entry.get("prev_hash") != prev
                    ):
                        return False
                    if _entry_hash(entry) != entry.get("current_hash"):
                        return False
                    prev = entry["current_hash"]
                return (len(self.tape), prev) == tuple(anchor)
            except (StrictJSONError, TypeError, ValueError):
                return False

    def attempt_promotion(self, target_verdict: str) -> Tuple[bool, str]:
        """Stage 7: Human promotion firewall blocking autonomous release promotion.

        ``LOCAL_GREEN_FOR_SCOPE`` needs a non-empty tape that verifies; every other
        target is left to a human.
        """
        if type(target_verdict) is not str or target_verdict != LOCAL_GREEN:
            return False, "BLOCKED_BY_HUMAN_PROMOTION_FIREWALL"
        if not self.tape or not self.verify_tape_integrity():
            return False, "REFUSED_EMPTY_OR_UNVERIFIED_TAPE"
        return True, "ACCEPTED_LOCAL_GREEN_FOR_SCOPE"
