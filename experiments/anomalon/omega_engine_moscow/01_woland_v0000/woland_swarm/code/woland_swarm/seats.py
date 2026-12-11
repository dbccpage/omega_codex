"""Five-seat protocol and StimulusProjectionV1 allowlist.

AuthorityEffect: None.
authorized_by: None.

Terms: each run `holds_on` a frozen `Terms` record and `supplies_terms` a
`Receipt` digest. Integrate does not receive the other seats' raw text before
the seal step.

What this supports: seats Construct, Discriminate, Check, Critique, and
Integrate; an allowlist projection that drops keys outside the allowlist; a
refusal when a hidden-key synonym is present.

What this does not support: a model call, a grade stored as float, or a
non-None `authorized_by`.

Narrowest claim: on these terms, Integrate's view is built only after seal
and that view has no other seat raw text.

Next test: record two proposal texts, call the Integrate view before seal,
then seal and confirm those texts are absent from the view.
"""

from __future__ import annotations

import copy
import hashlib
import json
from collections.abc import Mapping
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

AUTHORITY_EFFECT: str = "None"
AUTHORIZED_BY: None = None

SEATS: tuple[str, ...] = (
    "Construct",
    "Discriminate",
    "Check",
    "Critique",
    "Integrate",
)
_PROPOSAL_SEATS: frozenset[str] = frozenset({"Construct", "Discriminate"})
_POST_SEAL_SEATS: frozenset[str] = frozenset({"Check", "Critique", "Integrate"})

ALLOWED_STIMULUS_KEYS: frozenset[str] = frozenset(
    {
        "task_id",
        "attempt_id",
        "objective",
        "public_input",
        "answer_schema",
        "input_sha256",
        "authority_effect",
    }
)
REQUIRED_STIMULUS_KEYS: frozenset[str] = frozenset(
    {"task_id", "objective", "public_input", "answer_schema"}
)

# Normalized names refused at nested depth, and at top level when the key is
# not on ALLOWED_STIMULUS_KEYS. A match is a refusal, not a dropped key.
_HIDDEN_KEY_SYNONYMS: frozenset[str] = frozenset(
    {
        "held_out_terms",
        "test_databases",
        "ground_truth",
        "groundtruth",
        "optimal_cost",
        "solution",
        "category",
        "note",
        "oracle_answer",
        "oracle",
        "host_diagnostics",
        "judge_diagnostics",
        "checker_diagnostics",
        "diagnostics",
        "expected",
        "answer",
        "gold",
        "gold_answer",
        "reference_answer",
        "target_answer",
        "correct_answer",
        "label",
        "labels",
        "rubric",
        "grading_key",
        "grader_notes",
        "hidden_tests",
        "private_tests",
        "sealed_grader",
        "sealed_tests",
        "api_key",
        "apikey",
        "secret",
        "secrets",
        "secret_key",
        "private_key",
        "token",
        "access_token",
        "refresh_token",
        "api_token",
        "auth_token",
        "bearer_token",
        "bearer",
        "authorization",
        "auth_header",
        "headers",
        "provider_headers",
        "provider_secrets",
        "omega_provider_secret_headers",
        "openrouter_api_key",
        "credentials",
        "password",
        "authorized_by",
        "authority_effect",
        "promoted",
        "promotion_decision",
        "admitted_by",
        "admission",
    }
)
_HIDDEN_PREFIXES: tuple[str, ...] = (
    "expected_",
    "oracle_",
    "secret_",
    "private_",
    "sealed_",
    "hidden_",
    "gold_",
    "judge_",
    "checker_",
)
_HIDDEN_SUFFIXES: tuple[str, ...] = (
    "_expected",
    "_oracle",
    "_secret",
    "_secrets",
    "_password",
    "_api_key",
    "_credentials",
    "_ground_truth",
    "_diagnostics",
)


class SeatError(ValueError):
    """Fail-closed seat refusal with a code."""

    def __init__(self, code: str, detail: str) -> None:
        self.code = code
        self.detail = detail
        super().__init__(f"{code}: {detail}")


def require_bool(value: object, name: str) -> bool:
    """Accept only `bool`. Reject `0` and `1`."""
    if type(value) is not bool:
        raise SeatError(
            "BOOL_TYPE_REQUIRED",
            f"{name} requires bool, got {type(value).__name__}",
        )
    return value


def require_int(value: object, name: str) -> int:
    """Accept only `int`. `bool` is not an int here."""
    if type(value) is not int:
        raise SeatError(
            "INT_TYPE_REQUIRED",
            f"{name} requires int, got {type(value).__name__}",
        )
    return value


def _normalize_key(key: str) -> str:
    parts: list[str] = []
    for ch in key.strip():
        if ch == "-" or ch == " ":
            parts.append("_")
            continue
        if ch.isupper():
            if parts and parts[-1] != "_":
                parts.append("_")
            parts.append(ch.lower())
            continue
        parts.append(ch.lower())
    return "".join(parts)


def _is_hidden_synonym(key: str) -> bool:
    norm = _normalize_key(key)
    if norm in _HIDDEN_KEY_SYNONYMS:
        return True
    if norm.startswith(_HIDDEN_PREFIXES) or norm.endswith(_HIDDEN_SUFFIXES):
        return True
    return (
        "secret_header" in norm
        or "api_key" in norm
        or "ground_truth" in norm
        or "omega_provider_secret" in norm
    )


def _fraction_token(value: Fraction) -> str:
    return f"{value.numerator}/{value.denominator}"


def _canonical_json(value: object) -> str:
    if value is None:
        return "null"
    if type(value) is bool:
        return "true" if value else "false"
    if type(value) is int:
        return str(value)
    if type(value) is Fraction:
        return json.dumps(_fraction_token(value), ensure_ascii=False)
    if type(value) is str:
        return json.dumps(value, ensure_ascii=False)
    if type(value) is list or type(value) is tuple:
        return "[" + ",".join(_canonical_json(item) for item in value) + "]"
    if type(value) is dict:
        parts: list[str] = []
        for key in sorted(value.keys()):
            if type(key) is not str:
                raise SeatError(
                    "INVALID_JSON_KEY",
                    f"mapping key must be str, got {type(key).__name__}",
                )
            parts.append(json.dumps(key, ensure_ascii=False) + ":" + _canonical_json(value[key]))
        return "{" + ",".join(parts) + "}"
    if type(value) is float:
        raise SeatError("FLOAT_FORBIDDEN", "float is refused in canonical bytes")
    raise SeatError(
        "UNSUPPORTED_VALUE",
        f"unsupported value type {type(value).__name__}",
    )


def sha256_hex(value: object) -> str:
    payload = _canonical_json(value).encode("utf-8")
    return hashlib.sha256(payload).hexdigest()


def _reject_noncanonical(value: object, *, path: str) -> None:
    if value is None or type(value) is bool or type(value) is int or type(value) is str:
        return
    if type(value) is float:
        raise SeatError("FLOAT_FORBIDDEN", f"float is refused at {path}")
    if type(value) is list:
        for index, item in enumerate(value):
            _reject_noncanonical(item, path=f"{path}[{index}]")
        return
    if type(value) is dict:
        for key, item in value.items():
            if type(key) is not str:
                raise SeatError(
                    "INVALID_JSON_KEY",
                    f"mapping key must be str, got {type(key).__name__}",
                )
            _reject_noncanonical(item, path=f"{path}.{key}")
        return
    raise SeatError(
        "UNSUPPORTED_VALUE",
        f"unsupported value type {type(value).__name__} at {path}",
    )


def _scan_hidden_keys(value: object, *, path: str) -> None:
    if type(value) is dict:
        for key, item in value.items():
            if type(key) is not str:
                raise SeatError(
                    "INVALID_JSON_KEY",
                    f"mapping key must be str, got {type(key).__name__}",
                )
            if _is_hidden_synonym(key):
                raise SeatError(
                    "HIDDEN_KEY_SYNONYM",
                    f"hidden-key synonym {key!r} is refused at {path}.{key}",
                )
            _scan_hidden_keys(item, path=f"{path}.{key}")
        return
    if type(value) is list:
        for index, item in enumerate(value):
            _scan_hidden_keys(item, path=f"{path}[{index}]")


def _sha256_hex_text(value: str) -> bool:
    if len(value) != 64:
        return False
    for ch in value:
        if ch not in "0123456789abcdef":
            return False
    return True


@dataclass(frozen=True)
class Terms:
    """Frozen terms for one seat run."""

    term_id: str
    version: int
    holds_on: str
    supplies_terms: str

    def __post_init__(self) -> None:
        if type(self.term_id) is not str or not self.term_id.strip():
            raise SeatError("TERMS_REQUIRED", "term_id must be a non-empty str")
        if type(self.version) is not int or self.version < 1:
            raise SeatError("TERMS_VERSION", "version must be an int >= 1")
        if type(self.holds_on) is not str or not self.holds_on.strip():
            raise SeatError("TERMS_REQUIRED", "holds_on must be a non-empty str")
        if type(self.supplies_terms) is not str or not self.supplies_terms.strip():
            raise SeatError("TERMS_REQUIRED", "supplies_terms must be a non-empty str")


@dataclass(frozen=True)
class Receipt:
    """Seat receipt. `authorized_by` stays None."""

    seat: str
    holds_on: str
    supplies_terms: str
    digest: str
    authority_effect: str = AUTHORITY_EFFECT
    authorized_by: None = AUTHORIZED_BY

    def __post_init__(self) -> None:
        if self.seat not in SEATS:
            raise SeatError("UNKNOWN_SEAT", f"seat {self.seat!r} is not in the five")
        if type(self.holds_on) is not str or not self.holds_on:
            raise SeatError("TERMS_REQUIRED", "holds_on must be a non-empty str")
        if type(self.supplies_terms) is not str or not self.supplies_terms:
            raise SeatError("TERMS_REQUIRED", "supplies_terms must be a non-empty str")
        if type(self.digest) is not str or not _sha256_hex_text(self.digest):
            raise SeatError("DIGEST_REQUIRED", "digest must be 64 lowercase hex characters")
        if self.authority_effect != AUTHORITY_EFFECT:
            raise SeatError("AUTHORITY_EFFECT_NON_NONE", "authority_effect must be None")
        if self.authorized_by is not None:
            raise SeatError("AUTHORIZED_BY_NON_NONE", "authorized_by must stay None")


@dataclass(frozen=True)
class StimulusProjectionV1:
    """Allowlist projection. Extra keys are dropped. Hidden-key synonyms are refused."""

    task_id: str
    objective: str
    public_input: dict[str, Any]
    answer_schema: dict[str, Any]
    authority_effect: str
    attempt_id: str | None
    input_sha256: str
    dropped_keys: tuple[str, ...]
    holds_on: str
    supplies_terms: str
    authorized_by: None = AUTHORIZED_BY

    def payload(self) -> dict[str, Any]:
        body: dict[str, Any] = {
            "task_id": self.task_id,
            "objective": self.objective,
            "public_input": copy.deepcopy(self.public_input),
            "answer_schema": copy.deepcopy(self.answer_schema),
            "authority_effect": self.authority_effect,
        }
        if self.attempt_id is not None:
            body["attempt_id"] = self.attempt_id
        return body

    @classmethod
    def project(
        cls,
        payload: Mapping[str, Any],
        *,
        holds_on: str,
        supplies_terms: str,
        verify_digest: object = True,
    ) -> StimulusProjectionV1:
        check_digest = require_bool(verify_digest, "verify_digest")
        if type(holds_on) is not str or not holds_on.strip():
            raise SeatError("TERMS_REQUIRED", "holds_on must be a non-empty str")
        if type(supplies_terms) is not str or not supplies_terms.strip():
            raise SeatError("TERMS_REQUIRED", "supplies_terms must be a non-empty str")
        if type(payload) is not dict:
            raise SeatError(
                "INVALID_STIMULUS_PAYLOAD",
                f"stimulus payload must be a dict, got {type(payload).__name__}",
            )
        kept: dict[str, Any] = {}
        dropped: list[str] = []
        for key, item in payload.items():
            if type(key) is not str:
                raise SeatError(
                    "INVALID_STIMULUS_KEY",
                    f"top-level key must be str, got {type(key).__name__}",
                )
            if key in ALLOWED_STIMULUS_KEYS:
                kept[key] = item
                continue
            if _is_hidden_synonym(key):
                raise SeatError(
                    "HIDDEN_KEY_SYNONYM",
                    f"hidden-key synonym {key!r} is refused",
                )
            dropped.append(key)
        missing = sorted(REQUIRED_STIMULUS_KEYS - set(kept.keys()))
        if missing:
            raise SeatError(
                "MISSING_REQUIRED_STIMULUS_KEYS",
                f"missing required keys: {missing}",
            )
        authority = kept.get("authority_effect", AUTHORITY_EFFECT)
        if authority != AUTHORITY_EFFECT:
            raise SeatError(
                "AUTHORITY_EFFECT_NON_NONE",
                "authority_effect must be None",
            )
        task_id = kept["task_id"]
        objective = kept["objective"]
        attempt_id = kept.get("attempt_id")
        if type(task_id) is not str or not task_id.strip() or len(task_id) > 200:
            raise SeatError("INVALID_TASK_OR_ATTEMPT_ID", "task_id must be 1..200 characters")
        if attempt_id is not None and (
            type(attempt_id) is not str or not attempt_id.strip() or len(attempt_id) > 200
        ):
            raise SeatError("INVALID_TASK_OR_ATTEMPT_ID", "attempt_id must be 1..200 characters")
        if type(objective) is not str or not objective.strip():
            raise SeatError("INVALID_OBJECTIVE", "objective must be a non-empty str")
        public_input = kept["public_input"]
        answer_schema = kept["answer_schema"]
        if type(public_input) is not dict:
            raise SeatError("INVALID_PUBLIC_INPUT", "public_input must be a dict")
        if type(answer_schema) is not dict:
            raise SeatError("INVALID_ANSWER_SCHEMA", "answer_schema must be a dict")
        _scan_hidden_keys(public_input, path="public_input")
        _scan_hidden_keys(answer_schema, path="answer_schema")
        _reject_noncanonical(public_input, path="public_input")
        _reject_noncanonical(answer_schema, path="answer_schema")
        supplied = kept.get("input_sha256")
        if supplied is not None and (type(supplied) is not str or not _sha256_hex_text(supplied)):
            raise SeatError("INVALID_INPUT_SHA256", "input_sha256 must be 64 lowercase hex characters")
        projected_body: dict[str, Any] = {
            "task_id": task_id,
            "objective": objective,
            "public_input": public_input,
            "answer_schema": answer_schema,
            "authority_effect": AUTHORITY_EFFECT,
        }
        if attempt_id is not None:
            projected_body["attempt_id"] = attempt_id
        digest = sha256_hex(projected_body)
        if supplied is not None and supplied != digest:
            raise SeatError("INPUT_SHA256_MISMATCH", "input_sha256 does not match the projection")
        stored_digest = digest if check_digest else digest
        return cls(
            task_id=task_id,
            objective=objective,
            public_input=copy.deepcopy(public_input),
            answer_schema=copy.deepcopy(answer_schema),
            authority_effect=AUTHORITY_EFFECT,
            attempt_id=attempt_id if type(attempt_id) is str else None,
            input_sha256=stored_digest,
            dropped_keys=tuple(sorted(dropped)),
            holds_on=holds_on,
            supplies_terms=supplies_terms,
            authorized_by=AUTHORIZED_BY,
        )


class FiveSeatRun:
    """Construct and Discriminate stay isolated until both outcomes are sealed.

    Check, Critique, and Integrate read sealed digests. Integrate has no view
    before the seal step, and that view does not carry other seats' raw text.
    """

    def __init__(self, terms: Terms, stimulus: Mapping[str, Any]) -> None:
        if type(terms) is not Terms:
            raise SeatError("TERMS_REQUIRED", "terms must be Terms")
        self.terms = terms
        self.projection = StimulusProjectionV1.project(
            stimulus,
            holds_on=terms.holds_on,
            supplies_terms=terms.supplies_terms,
        )
        self.authority_effect = AUTHORITY_EFFECT
        self.authorized_by = AUTHORIZED_BY
        self._sealed = False
        self._seal_digest: str | None = None
        self._raw: dict[str, str] = {}
        self._digests: dict[str, str] = {}
        self._checks: list[dict[str, object]] = []
        self._critiques: list[dict[str, object]] = []
        self._events: list[dict[str, object]] = []
        self._ledger: object | None = None
        self._origin = sha256_hex(
            {
                "term_id": terms.term_id,
                "version": terms.version,
                "holds_on": terms.holds_on,
                "supplies_terms": terms.supplies_terms,
                "stimulus_sha256": self.projection.input_sha256,
                "authority_effect": AUTHORITY_EFFECT,
                "authorized_by": AUTHORIZED_BY,
            }
        )

    def __repr__(self) -> str:
        return (
            f"FiveSeatRun(sealed={self._sealed}, events={len(self._events)}, "
            "authority_effect='None')"
        )

    def attach_ledger(self, ledger: object) -> None:
        """Keep a budget object whose public counters are ints. Raw text is not read."""
        self._ledger = ledger

    def open_context(self, seat: str) -> dict[str, object]:
        """Return the input view for one seat. Proposal seats do not see each other."""
        self._known_seat(seat)
        if seat == "Integrate":
            return self.integrate_view()
        if seat in _POST_SEAL_SEATS:
            self._require_seal(seat)
            return self._sealed_branch_view(seat)
        if self._sealed:
            raise SeatError("PROPOSAL_AFTER_SEAL", f"{seat} is closed after the seal step")
        return {
            "seat": seat,
            "authority_effect": AUTHORITY_EFFECT,
            "authorized_by": AUTHORIZED_BY,
            "holds_on": self.terms.holds_on,
            "supplies_terms": self.terms.supplies_terms,
            "stimulus": self.projection.payload(),
        }

    def record_outcome(self, seat: str, raw_text: str) -> Receipt:
        """Record one proposal. The text stays on that seat until seal digests it."""
        if seat not in _PROPOSAL_SEATS:
            raise SeatError("NOT_A_PROPOSAL_SEAT", f"{seat} does not record a proposal text")
        if self._sealed:
            raise SeatError("PROPOSAL_AFTER_SEAL", f"{seat} is closed after the seal step")
        if type(raw_text) is not str:
            raise SeatError("RAW_TEXT_TYPE", "raw_text must be str")
        prior = self._raw.get(seat)
        if prior is not None:
            if prior != raw_text:
                raise SeatError("ACTION_ID_CONFLICT", f"{seat} already recorded different text")
            digest = self._digests[seat]
        else:
            digest = sha256_hex(
                {
                    "seat": seat,
                    "holds_on": self.terms.holds_on,
                    "raw_sha256": hashlib.sha256(raw_text.encode("utf-8")).hexdigest(),
                }
            )
            self._raw[seat] = raw_text
            self._digests[seat] = digest
            self._append_event(seat, digest)
        return self._receipt(seat, digest, supplies_terms=f"{seat}:recorded")

    def seal(self) -> str:
        """Seal both proposal digests. Integrate still does not receive raw text."""
        if self._sealed and self._seal_digest is not None:
            return self._seal_digest
        if "Construct" not in self._digests or "Discriminate" not in self._digests:
            raise SeatError(
                "SEAL_BEFORE_BOTH_OUTCOMES",
                "Construct and Discriminate both need a recorded outcome before seal",
            )
        digest = sha256_hex(
            {
                "construct_digest": self._digests["Construct"],
                "discriminate_digest": self._digests["Discriminate"],
                "holds_on": self.terms.holds_on,
                "authority_effect": AUTHORITY_EFFECT,
                "authorized_by": AUTHORIZED_BY,
            }
        )
        self._seal_digest = digest
        self._sealed = True
        self._append_event("seal", digest)
        return digest

    def record_check(
        self,
        *,
        passed: object,
        coverage_numerator: object,
        coverage_denominator: object,
        residual: object,
    ) -> Receipt:
        """Bind a check to the sealed digests. Coverage is an exact `Fraction`."""
        self._require_seal("Check")
        passed_bit = require_bool(passed, "passed")
        numerator = require_int(coverage_numerator, "coverage_numerator")
        denominator = require_int(coverage_denominator, "coverage_denominator")
        residual_int = require_int(residual, "residual")
        if denominator <= 0:
            raise SeatError("COVERAGE_DENOMINATOR", "coverage_denominator must be an int > 0")
        coverage = Fraction(numerator, denominator)
        body: dict[str, object] = {
            "seat": "Check",
            "passed": passed_bit,
            "coverage": _fraction_token(coverage),
            "residual": residual_int,
            "seal_digest": self._seal_digest,
            "holds_on": self.terms.holds_on,
            "authority_effect": AUTHORITY_EFFECT,
            "authorized_by": AUTHORIZED_BY,
        }
        digest = sha256_hex(body)
        stored = dict(body)
        stored["digest"] = digest
        stored["coverage_fraction"] = coverage
        self._checks.append(stored)
        self._append_event("Check", digest)
        return self._receipt("Check", digest, supplies_terms=f"Check:{_fraction_token(coverage)}")

    def record_critique(self, uncovered_term: str) -> Receipt:
        """Record one candidate-bound objection after seal."""
        self._require_seal("Critique")
        if type(uncovered_term) is not str or not uncovered_term.strip():
            raise SeatError("OBJECTION_REQUIRED", "uncovered_term must be a non-empty str")
        self._reject_other_raw(uncovered_term, target="Critique")
        digest = sha256_hex(
            {
                "seat": "Critique",
                "uncovered_term": uncovered_term,
                "seal_digest": self._seal_digest,
                "holds_on": self.terms.holds_on,
                "authority_effect": AUTHORITY_EFFECT,
                "authorized_by": AUTHORIZED_BY,
            }
        )
        self._critiques.append(
            {
                "uncovered_term": uncovered_term,
                "digest": digest,
                "seal_digest": self._seal_digest,
            }
        )
        self._append_event("Critique", digest)
        return self._receipt("Critique", digest, supplies_terms="Critique:objection")

    def integrate(self, *, stop: object, revision_text: str | None = None) -> Receipt:
        """Read the sealed view only. `stop` must be a bool."""
        stop_bit = require_bool(stop, "stop")
        view = self.integrate_view()
        if stop_bit:
            if revision_text is not None:
                raise SeatError("STOP_WITH_REVISION", "a stop does not carry revision text")
            digest = sha256_hex(
                {
                    "seat": "Integrate",
                    "stop": True,
                    "view_digest": sha256_hex(_view_for_hash(view)),
                    "holds_on": self.terms.holds_on,
                    "authority_effect": AUTHORITY_EFFECT,
                    "authorized_by": AUTHORIZED_BY,
                }
            )
            self._append_event("Integrate", digest)
            return self._receipt("Integrate", digest, supplies_terms="Integrate:stop")
        if type(revision_text) is not str or not revision_text.strip():
            raise SeatError("REVISION_REQUIRED", "a revision must be a non-empty str")
        self._reject_other_raw(revision_text, target="Integrate")
        revision_digest = hashlib.sha256(revision_text.encode("utf-8")).hexdigest()
        digest = sha256_hex(
            {
                "seat": "Integrate",
                "stop": False,
                "revision_sha256": revision_digest,
                "parent_seal": self._seal_digest,
                "view_digest": sha256_hex(_view_for_hash(view)),
                "holds_on": self.terms.holds_on,
                "authority_effect": AUTHORITY_EFFECT,
                "authorized_by": AUTHORIZED_BY,
            }
        )
        self._append_event("Integrate", digest)
        return self._receipt("Integrate", digest, supplies_terms="Integrate:revision")

    def integrate_view(self) -> dict[str, object]:
        """Sealed digests, objections, and integer budget. No other seat raw text."""
        self._require_seal("Integrate")
        checks: list[dict[str, object]] = []
        for item in self._checks:
            checks.append(
                {
                    "digest": item["digest"],
                    "passed": item["passed"],
                    "coverage": item["coverage"],
                    "residual": item["residual"],
                    "seal_digest": item["seal_digest"],
                }
            )
        critiques = [
            {
                "digest": item["digest"],
                "uncovered_term": item["uncovered_term"],
                "seal_digest": item["seal_digest"],
            }
            for item in self._critiques
        ]
        view: dict[str, object] = {
            "seat": "Integrate",
            "authority_effect": AUTHORITY_EFFECT,
            "authorized_by": AUTHORIZED_BY,
            "holds_on": self.terms.holds_on,
            "supplies_terms": self.terms.supplies_terms,
            "seal_digest": self._seal_digest,
            "construct_digest": self._digests.get("Construct"),
            "discriminate_digest": self._digests.get("Discriminate"),
            "checks": checks,
            "objections": critiques,
            "events": [dict(event) for event in self._events],
            "budget": self._budget_ints(),
        }
        self._reject_raw_in_view(view)
        return view

    def _budget_ints(self) -> dict[str, int]:
        ledger = self._ledger
        if ledger is None:
            return {}
        out: dict[str, int] = {}
        for name in (
            "available_microusd",
            "spent_microusd",
            "held_microusd",
            "held_slots",
            "spent_slots",
            "model_calls",
        ):
            value = getattr(ledger, name)
            if callable(value):
                value = value()
            if type(value) is not int:
                raise SeatError("BUDGET_NOT_INT", f"{name} must be int")
            out[name] = value
        return out

    def _require_seal(self, seat: str) -> None:
        if not self._sealed:
            raise SeatError(
                "INTEGRATE_BEFORE_SEAL" if seat == "Integrate" else "SEAT_BEFORE_SEAL",
                f"{seat} does not receive other seat raw text before the seal step",
            )

    def _sealed_branch_view(self, seat: str) -> dict[str, object]:
        view: dict[str, object] = {
            "seat": seat,
            "authority_effect": AUTHORITY_EFFECT,
            "authorized_by": AUTHORIZED_BY,
            "holds_on": self.terms.holds_on,
            "supplies_terms": self.terms.supplies_terms,
            "seal_digest": self._seal_digest,
            "construct_digest": self._digests.get("Construct"),
            "discriminate_digest": self._digests.get("Discriminate"),
        }
        self._reject_raw_in_view(view)
        return view

    def _reject_other_raw(self, text: str, *, target: str) -> None:
        for seat, raw in self._raw.items():
            if text == raw:
                raise SeatError(
                    "RAW_TEXT_TO_INTEGRATE",
                    f"{target} matches {seat} raw text",
                )

    def _reject_raw_in_view(self, value: object) -> None:
        banned = {raw for raw in self._raw.values() if raw}
        def walk(item: object) -> None:
            if type(item) is str:
                if item in banned:
                    raise SeatError(
                        "RAW_TEXT_TO_INTEGRATE",
                        "Integrate view contains another seat raw text",
                    )
                return
            if type(item) is dict:
                for key, child in item.items():
                    if key == "raw_text":
                        raise SeatError(
                            "RAW_TEXT_TO_INTEGRATE",
                            "Integrate view contains a raw_text field",
                        )
                    walk(key)
                    walk(child)
                return
            if type(item) is list:
                for child in item:
                    walk(child)
        walk(value)

    def _append_event(self, kind: str, digest: str) -> None:
        predecessor = self._events[-1]["event_digest"] if self._events else self._origin
        body = {
            "kind": kind,
            "digest": digest,
            "predecessor": predecessor,
            "authority_effect": AUTHORITY_EFFECT,
            "authorized_by": AUTHORIZED_BY,
        }
        event = dict(body)
        event["event_digest"] = sha256_hex(body)
        self._events.append(event)

    def _receipt(self, seat: str, digest: str, *, supplies_terms: str) -> Receipt:
        return Receipt(
            seat=seat,
            holds_on=self.terms.holds_on,
            supplies_terms=supplies_terms,
            digest=digest,
            authority_effect=AUTHORITY_EFFECT,
            authorized_by=AUTHORIZED_BY,
        )

    def _known_seat(self, seat: str) -> None:
        if seat not in SEATS:
            raise SeatError("UNKNOWN_SEAT", f"seat {seat!r} is not in the five")


def _view_for_hash(view: Mapping[str, object]) -> dict[str, object]:
    """Drop live Fraction objects before hashing the Integrate view."""
    budget = view.get("budget")
    if type(budget) is not dict:
        budget_out: dict[str, object] = {}
    else:
        budget_out = {key: budget[key] for key in sorted(budget.keys())}
    return {
        "seal_digest": view.get("seal_digest"),
        "construct_digest": view.get("construct_digest"),
        "discriminate_digest": view.get("discriminate_digest"),
        "checks": view.get("checks"),
        "objections": view.get("objections"),
        "budget": budget_out,
        "authority_effect": AUTHORITY_EFFECT,
        "authorized_by": AUTHORIZED_BY,
    }
