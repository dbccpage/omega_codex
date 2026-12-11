"""Read the finite triangle result from an operator-bound teamwork episode."""

from __future__ import annotations

import hashlib
import json
import stat
from pathlib import Path
from typing import Any

from ..use_cases.intelligence_digestion.archive_custody import checked_path
from ..use_cases.teamwork import TeamworkRun
from ..use_cases.teamwork.verdict import CHECK_FAILED, CHECK_PASSED, OPEN_RESIDUAL, recheck_pairs

_INPUT_NAMES = ("checker", "candidate", "source", "policy")
_MAX_INPUT_BYTES = 1024 * 1024
_ROUTES = {
    "Verified": "CheckPassed",
    "VerifiedWithResiduals": "CheckPassed",
    "OpenObstruction": "Refusal",
    "InfrastructureFailure": "Refusal",
    "Refused": "Refused",
    "NeedsExternalOracle": "RequiresLift",
    "InvalidateAndRecheck": "Repair",
    "BudgetExhausted": "BudgetUnknown",
}


def _triangle_paths(command: tuple[str, ...]) -> dict[str, Path]:
    if len(command) != 6 or command[1] != "-B" or not Path(command[0]).is_absolute():
        raise ValueError("TRIANGLE_OPERATOR_BINDING: require interpreter -B checker candidate source policy")
    paths = {name: Path(value) for name, value in zip(_INPUT_NAMES, command[2:], strict=True)}
    if len(set(paths.values())) != 4 or any(not p.is_absolute() or ".." in p.parts for p in paths.values()):
        raise ValueError("TRIANGLE_OPERATOR_BINDING: require four distinct absolute input paths")
    return paths


def validate_triangle_selection(checker_id: str, command: tuple[str, ...], source_paths: dict[str, str]) -> None:
    from ..domain.swarm_triangle import CHECKER_ID

    if checker_id == CHECKER_ID:
        paths = _triangle_paths(command)
        if set(map(Path, source_paths)) != {paths[key] for key in ("checker", "source", "policy")}:
            raise ValueError("TRIANGLE_OPERATOR_BINDING: pin checker, source and policy at intake")


def captured_stdout(capture: Any, command: tuple[str, ...], exit_status: int, output_sha256: str) -> bytes:
    """Recover exactly the bytes committed to by TaskCheck, including the stderr separator."""
    if not isinstance(capture, dict) or (
        capture.get("schema_version") != "woland.unsigned-checker-capture.v1"
        or capture.get("command") != list(command)
        or type(capture.get("exit_code")) is not int or capture["exit_code"] != exit_status
        or capture.get("authority_effect") != "None" or capture.get("authenticated") is not False
    ):
        raise ValueError("TRIANGLE_CAPTURE: process envelope differs")
    try:
        stdout, stderr = (bytes.fromhex(capture[field]) for field in ("stdout_hex", "stderr_hex"))
    except (KeyError, ValueError, TypeError) as exc:
        raise ValueError("TRIANGLE_CAPTURE: invalid captured bytes") from exc
    if hashlib.sha256(stdout + b"\n--- stderr ---\n" + stderr).hexdigest() != output_sha256:
        raise ValueError("TRIANGLE_CAPTURE: child bytes differ from the host check")
    return stdout


def _read_input(path: Path) -> bytes:
    checked_path(Path(path.anchor), path)
    info = path.stat()
    if not stat.S_ISREG(info.st_mode) or info.st_size > _MAX_INPUT_BYTES:
        raise ValueError("TRIANGLE_INPUT_UNAVAILABLE")
    with path.open("rb") as stream:
        raw = stream.read(_MAX_INPUT_BYTES + 1)
    if len(raw) > _MAX_INPUT_BYTES:
        raise ValueError("TRIANGLE_INPUT_UNAVAILABLE")
    return raw


def _decision(finding: str, reason: str | None, disposition: str, *, certificate: dict | None = None) -> dict:
    return {
        "finding": finding, "reason": reason, "disposition": disposition,
        "routing_terminal": _ROUTES[disposition],
        "residual_ids": list(certificate["residual_ids"]) if certificate else [],
        "certificate": certificate, "authority_effect": "None",
    }


def _current_decision(action, observed, verdict, raw_inputs: dict[str, bytes], bindings: dict) -> dict:
    from ..domain.swarm_triangle import validate_triangle_certificate

    if observed.blocked or verdict["verdict"] == OPEN_RESIDUAL:
        reason = observed.metadata.get("failure_code") if observed.blocked else None
        return _decision(OPEN_RESIDUAL, reason or verdict["reason"], "NeedsExternalOracle")
    if not bindings["checked_inputs"] or bindings["checked_inputs"] != bindings["current_inputs"]:
        return _decision(OPEN_RESIDUAL, "TRIANGLE_INPUTS_CHANGED", "InvalidateAndRecheck")
    if verdict["verdict"] == CHECK_FAILED:
        return _decision(OPEN_RESIDUAL, "CHECKER_EXECUTION_FAILED", "InfrastructureFailure")
    check = observed.check
    if check is None or verdict["verdict"] != CHECK_PASSED:
        return _decision(OPEN_RESIDUAL, "NO_HOST_CHECK_ON_RECORD", "NeedsExternalOracle")
    try:
        stdout = captured_stdout(observed.metadata.get("checker_capture"), tuple(action.check_command),
                                 check.exit_status, check.output_sha256)
        certificate = validate_triangle_certificate(stdout, raw_inputs["candidate"],
                                                   raw_inputs["source"], raw_inputs["policy"])
    except ValueError:
        return _decision(OPEN_RESIDUAL, "TRIANGLE_CERTIFICATE_INVALID", "InfrastructureFailure")
    finding = certificate["finding"]
    if finding == "VERIFIED_ON_TERMS":
        disposition = "VerifiedWithResiduals" if certificate["residual_ids"] else "Verified"
    elif finding == "REFUTED_ON_TERMS":
        disposition = "OpenObstruction"
    elif finding == "REFUSED":
        disposition = "Refused"
    else:
        return _decision(OPEN_RESIDUAL, "TRIANGLE_CERTIFICATE_INVALID", "InfrastructureFailure")
    return _decision(finding, certificate["reason"], disposition, certificate=certificate)


def _evaluate(run: TeamworkRun, verdict: dict) -> dict:
    from .teamwork_intelligence_host import episode_matches_observation

    bindings: dict[str, dict] = {"checked_inputs": {}, "current_inputs": {}}
    process = {key: verdict.get(key) for key in ("verdict", "exit_status", "output_sha256",
                                                "check_action_id", "blocked", "reason", "checker_id", "command",
                                                "initial_task_id", "source_id", "final_artifacts_sha256")}
    result: dict[str, Any] = {"schema_version": "omega.woland.triangle-evaluation.v1", "process": process,
                              "check_identity_sha256": None, **bindings}
    last = next(recheck_pairs(run), None)
    if last is None:
        reason = run.continuation_status.get("reason")
        if reason in {"ACTION_ALLOWANCE_EXHAUSTED", "EVALUATION_ALLOWANCE_EXHAUSTED", "REPAIR_ALLOWANCE_EXHAUSTED"}:
            return {**result, **_decision("STOPPED", reason, "BudgetExhausted")}
        return {**result, **_decision(OPEN_RESIDUAL, verdict["reason"], "NeedsExternalOracle")}
    _, action, observed = last
    raw_inputs: dict[str, bytes] = {}
    try:
        paths = _triangle_paths(tuple(action.check_command))
        sources = {Path(path): digest for path, digest in action.check_source_paths.items()}
        if observed.check:
            if not episode_matches_observation(run, observed, exact_wire=True):
                return {**result, **_decision(OPEN_RESIDUAL, "TRIANGLE_EPISODE_MISMATCH", "NeedsExternalOracle")}
            artifacts = {Path(path): digest.removeprefix("sha256:") for path, digest in observed.check.artifacts.items()}
            if paths["candidate"] not in artifacts:
                return {**result, **_decision(OPEN_RESIDUAL, "TRIANGLE_CANDIDATE_UNBOUND", "NeedsExternalOracle")}
            bindings["checked_inputs"].update({name: sources[path] if name != "candidate" else artifacts[path]
                                               for name, path in paths.items()})
            identity = [run.run_id, action.action_id, observed.check.model_dump(mode="json"), bindings["checked_inputs"]]
            wire = json.dumps(identity, sort_keys=True, separators=(",", ":")).encode("ascii")
            result["check_identity_sha256"] = hashlib.sha256(wire).hexdigest()
        for name, path in paths.items():
            raw_inputs[name] = _read_input(path)
            bindings["current_inputs"][name] = hashlib.sha256(raw_inputs[name]).hexdigest()
    except (KeyError, OSError, RuntimeError, ValueError):
        return {**result, **_decision(OPEN_RESIDUAL, "TRIANGLE_INPUT_UNAVAILABLE", "InvalidateAndRecheck")}
    return {**result, **_current_decision(action, observed, verdict, raw_inputs, bindings)}


def public_verdict_record(run: TeamworkRun) -> dict:
    """The persisted process record plus a current semantic read for the retained triangle profile."""
    from ..domain.swarm_triangle import CHECKER_ID
    from ..use_cases.teamwork import effective_acceptance

    verdict = run.verdict_record
    acceptance = effective_acceptance(run)
    if (run.schema_version == "omega.woland.teamwork.v3"
            and acceptance is not None and acceptance.checker_id == CHECKER_ID):
        return {**verdict, "triangle_evaluation": _evaluate(run, verdict)}
    return verdict
