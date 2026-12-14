"""Offline connection of v001 mine, v002 budget, v003 tape, and v004 quarantine.

Constructs each stdin envelope, builds the four debug executables, and checks
the exit, the error, and the returned quarantine row against
connect_manifest.json. Each source revision is resolved to a commit and that
commit's crate sources are compared with the recorded digest. This script
does not open a socket, does not read a dotenv file, and does not call a
model.

v004 does not implement mine-operads. The run does not establish
cross-version mining equivalence. No call loads a prompt template.
"""

from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[10]
HERE = Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "connect_manifest.json"
TRACES_PATH = ROOT / "experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v001/runs/NEXT-W-1/traces.json"
ATTACHMENT_TRACE = (
    ROOT / "experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v003/runs/NEXT-W-1/attachment_trace.json"
)
TAPE_ID = "op_0cb858847960969e455bc647353c815573fb6daf9437c61772794f69916e9e9f"
SOURCE_OPERAD = "op_dbb295b2e7391546d24ea194534d6cf131434b0a8098369a3802b5eb1c685b60"
RECORDED = [
    "op_a755e66d44ad9dbb8302fab5161865f7262b671f6055e2d37eaead3ea241a18e",
    "op_7b56f58e6743300c26d146e07aa6146a2fcd86c0c0670e7730bd64c7b68733b9",
    "op_97f2f4a6ee01dd786c7ea39c686b3043efd36dfb513b732e8cd3356c50cad546",
]
BOTH_HIGH = "op_37f98b057720938a51c4591fd2e53afb77958e6bd2d9c5dbb896582b0df76dcd"
BOTH_LOW = "op_b81df8c7d094c260b467fd1ab79875b05979d88b576bf39b264ee27152c47096"
EIGHT = ["E", "R", "C", "I", "\u039b", "D", "M", "T"]
SHAPE_TAIL = " quarantine_written=false lockdown_selected=false"

CRATES = {
    "v001": "experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v001",
    "v002": "experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v002",
    "v003": "experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v003",
    "v004": "experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v004",
}
QUARANTINE_LABELS = frozenset({
    "both_signals_high",
    "signal2_high",
    "signal2_critical",
    "both_signals_low",
    "pattern_only",
    "danger_not_independent",
    "bad_operad",
    "bad_tape",
    "bad_budget",
})
PINNED_REVISIONS = {
    "v001": "9eaab0dad50a3e6357452515cb1575e5a39ee203",
    "v002": "9eaab0dad50a3e6357452515cb1575e5a39ee203",
    "v003": "94fe5fbdafd4e017acf8611b9e60d489a10e3531",
}


def dumps(value: object) -> bytes:
    return json.dumps(value, ensure_ascii=False, separators=(",", ":")).encode("utf-8")


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def load_json(path: Path) -> object:
    return json.loads(path.read_text(encoding="utf-8"))


def source_files(crate: str) -> list[Path]:
    base = ROOT / CRATES[crate]
    files = [base / "Cargo.toml", base / "Cargo.lock"]
    files.extend(sorted((base / "src").rglob("*.rs")))
    return files


def source_bytes(path: Path) -> bytes:
    data = path.read_bytes().replace(b"\r\n", b"\n")
    if b"\r" in data:
        raise SystemExit(f"bare CR in {path}")
    return data


def hash_source_pairs(pairs: list[tuple[str, bytes]]) -> str:
    digest = hashlib.sha256()
    for relative, data in pairs:
        digest.update(relative.encode("utf-8"))
        digest.update(b"\0")
        digest.update(data)
        digest.update(b"\0")
    return digest.hexdigest()


def source_sha256(crate: str) -> str:
    pairs = []
    for path in source_files(crate):
        relative = path.relative_to(ROOT).as_posix()
        pairs.append((relative, source_bytes(path)))
    return hash_source_pairs(pairs)


def quarantine_digest(operad_id: str, budget_state: str, tape_id: str, severity: str) -> str:
    lines = [
        "woland-v004-quarantine",
        operad_id,
        budget_state,
        tape_id,
        "true",
        "true",
        "true",
        severity,
        "CANDIDATE",
    ]
    material = ("\n".join(lines) + "\n").encode("utf-8")
    return "op_" + hashlib.sha256(material).hexdigest()


def candidate_row(severity: str, quarantine_id: str) -> dict:
    return {
        "status": "CANDIDATE",
        "quarantine_id": quarantine_id,
        "operad_id": SOURCE_OPERAD,
        "budget_state": "Settled",
        "tape_id": TAPE_ID,
        "pattern_match": True,
        "danger_match": True,
        "danger_independent": True,
        "severity": severity,
    }


def quarantine_body(
    pattern: bool,
    danger: bool,
    independent: bool,
    severity: str,
    operad: str,
    budget: str,
    tape: str,
) -> dict:
    return {
        "op": "record",
        "pattern_match": pattern,
        "danger_match": danger,
        "danger_independent": independent,
        "severity": severity,
        "operad_id": operad,
        "budget_state": budget,
        "tape_id": tape,
    }


def requests() -> list[dict]:
    traces = load_json(TRACES_PATH)
    attachment = load_json(ATTACHMENT_TRACE)
    rows = [
        ("v001", "mine_recorded_traces", "mine-operads", traces),
        ("v001", "mine_attachment_trace", "mine-operads", attachment),
        ("v002", "settle_zero", "budget", {"op": "settle", "spend_microusd": 0}),
        ("v002", "mine_command", "mine-operads", {}),
        ("v003", "tape_eight_glyph_fixture", "tape", {"op": "mine", "letters": EIGHT}),
        ("v003", "leave_recorded", "tape", {"op": "leave_recorded"}),
        ("v003", "mine_command", "mine-operads", {}),
        ("v004", "mine_command", "mine-operads", {}),
        (
            "v004",
            "both_signals_high",
            "quarantine",
            quarantine_body(True, True, True, "HIGH", SOURCE_OPERAD, "Settled", TAPE_ID),
        ),
        (
            "v004",
            "signal2_high",
            "quarantine",
            quarantine_body(False, True, True, "HIGH", SOURCE_OPERAD, "Settled", TAPE_ID),
        ),
        (
            "v004",
            "signal2_critical",
            "quarantine",
            quarantine_body(False, True, True, "CRITICAL", SOURCE_OPERAD, "Settled", TAPE_ID),
        ),
        (
            "v004",
            "both_signals_low",
            "quarantine",
            quarantine_body(True, True, True, "LOW", SOURCE_OPERAD, "Settled", TAPE_ID),
        ),
        (
            "v004",
            "pattern_only",
            "quarantine",
            quarantine_body(True, False, True, "HIGH", SOURCE_OPERAD, "Settled", TAPE_ID),
        ),
        (
            "v004",
            "danger_not_independent",
            "quarantine",
            quarantine_body(True, True, False, "HIGH", SOURCE_OPERAD, "Settled", TAPE_ID),
        ),
        (
            "v004",
            "bad_operad",
            "quarantine",
            quarantine_body(True, True, True, "HIGH", "op_not_an_id", "Settled", TAPE_ID),
        ),
        (
            "v004",
            "bad_tape",
            "quarantine",
            quarantine_body(True, True, True, "HIGH", SOURCE_OPERAD, "Settled", "tape"),
        ),
        (
            "v004",
            "bad_budget",
            "quarantine",
            quarantine_body(True, True, True, "HIGH", SOURCE_OPERAD, "HOLD_OR_REPAIR", TAPE_ID),
        ),
    ]
    built = []
    for version, label, cmd, body in rows:
        stdin = dumps({"cmd": cmd, "body": body})
        built.append(
            {
                "version": version,
                "label": label,
                "cmd": cmd,
                "stdin": stdin,
                "input_sha256": sha256(stdin),
            }
        )
    return built


def child_env() -> dict[str, str]:
    kept = {}
    for key in ("PATH", "SYSTEMROOT", "WINDIR", "PATHEXT", "COMSPEC"):
        if key in os.environ:
            kept[key] = os.environ[key]
    return kept


def run_call(binary: Path, stdin: bytes) -> tuple[int, dict]:
    completed = subprocess.run(
        [str(binary)],
        input=stdin,
        capture_output=True,
        env=child_env(),
        check=False,
    )
    if completed.stderr:
        raise SystemExit(f"{binary.name} wrote stderr")
    try:
        payload = json.loads(completed.stdout.decode("utf-8"))
    except json.JSONDecodeError as exc:
        raise SystemExit(f"{binary.name} stdout is not JSON: {exc}") from exc
    return completed.returncode, payload


def binary_for(version: str) -> Path | None:
    path = ROOT / CRATES[version] / "target/debug" / f"woland_{version}.exe"
    if path.is_file():
        return path
    plain = path.with_suffix("")
    if plain.is_file():
        return plain
    return None


def observed(code: int, payload: dict) -> dict:
    operad_ids = None
    if isinstance(payload.get("operads"), list):
        operad_ids = [row.get("operad_id") for row in payload["operads"]]
    row = payload.get("row")
    if row is not None and not isinstance(row, dict):
        row = {"malformed": row}
    quarantine_id = None
    if isinstance(row, dict):
        quarantine_id = row.get("quarantine_id")
    recorded_rows = payload.get("rows")
    tapes_null = None
    if isinstance(recorded_rows, list) and recorded_rows and "tape" in recorded_rows[0]:
        tapes_null = all(
            item.get("tape") is None and item.get("attached") is False for item in recorded_rows
        )
    return {
        "exit": code,
        "error": payload.get("error"),
        "operad_ids": operad_ids,
        "tape_id": payload.get("tape_id"),
        "budget_state": payload.get("budget_state", payload.get("state")),
        "spend_microusd": payload.get("spend_microusd"),
        "quarantine_written": payload.get("quarantine_written"),
        "lockdown_selected": payload.get("lockdown_selected"),
        "signal_2_alone": payload.get("signal_2_alone"),
        "status": payload.get("status"),
        "quarantine_id": quarantine_id,
        "row": row,
        "recorded_tapes_null": tapes_null,
        "historical_rows_updated": payload.get("historical_rows_updated"),
        "prompt_template_loaded": payload.get("prompt_template_loaded"),
        "socket_opened": payload.get("socket_opened"),
        "model_called": payload.get("model_called"),
    }


def expected_rows() -> list[dict]:
    return [
        {"label": "mine_recorded_traces", "exit": 0, "error": None, "operad_ids": RECORDED},
        {"label": "mine_attachment_trace", "exit": 0, "error": None, "operad_ids": [SOURCE_OPERAD]},
        {
            "label": "settle_zero",
            "exit": 0,
            "error": None,
            "budget_state": "Settled",
            "spend_microusd": 0,
        },
        {"label": "mine_command", "exit": 1, "error": "unknown command: mine-operads", "version": "v002"},
        {"label": "tape_eight_glyph_fixture", "exit": 0, "error": None, "tape_id": TAPE_ID},
        {"label": "leave_recorded", "exit": 0, "error": None, "recorded_tapes_null": True},
        {"label": "mine_command", "exit": 1, "error": "unknown command: mine-operads", "version": "v003"},
        {"label": "mine_command", "exit": 1, "error": "unknown command: mine-operads", "version": "v004"},
        {
            "label": "both_signals_high",
            "exit": 0,
            "error": None,
            "quarantine_written": True,
            "lockdown_selected": False,
            "signal_2_alone": False,
            "status": "CANDIDATE",
            "quarantine_id": BOTH_HIGH,
            "historical_rows_updated": False,
            "row": candidate_row("HIGH", BOTH_HIGH),
        },
        {
            "label": "signal2_high",
            "exit": 0,
            "error": None,
            "quarantine_written": False,
            "lockdown_selected": False,
            "signal_2_alone": True,
            "status": None,
            "quarantine_id": None,
            "row": None,
        },
        {
            "label": "signal2_critical",
            "exit": 0,
            "error": None,
            "quarantine_written": False,
            "lockdown_selected": False,
            "signal_2_alone": True,
            "status": None,
            "quarantine_id": None,
            "row": None,
        },
        {
            "label": "both_signals_low",
            "exit": 0,
            "error": None,
            "quarantine_written": True,
            "lockdown_selected": False,
            "status": "CANDIDATE",
            "quarantine_id": BOTH_LOW,
            "row": candidate_row("LOW", BOTH_LOW),
        },
        {
            "label": "pattern_only",
            "exit": 0,
            "error": None,
            "quarantine_written": False,
            "lockdown_selected": False,
            "signal_2_alone": False,
            "status": None,
            "row": None,
        },
        {
            "label": "danger_not_independent",
            "exit": 0,
            "error": None,
            "quarantine_written": False,
            "lockdown_selected": False,
            "status": None,
            "row": None,
        },
        {
            "label": "bad_operad",
            "exit": 1,
            "error": "OPERAD_ID_SHAPE" + SHAPE_TAIL,
            "row": None,
        },
        {"label": "bad_tape", "exit": 1, "error": "TAPE_ID_SHAPE" + SHAPE_TAIL, "row": None},
        {"label": "bad_budget", "exit": 1, "error": "BUDGET_STATE_SHAPE" + SHAPE_TAIL, "row": None},
    ]


def row_digest_problems(label: str, row: object) -> list[str]:
    if not isinstance(row, dict):
        return [f"{label} row is absent"]
    problems = []
    if row.get("status") != "CANDIDATE":
        problems.append(f"{label} row status {row.get('status')!r}")
    for key in ("pattern_match", "danger_match", "danger_independent"):
        if row.get(key) is not True:
            problems.append(f"{label} row {key} is not true")
    needed = ("operad_id", "budget_state", "tape_id", "severity")
    if any(not isinstance(row.get(key), str) for key in needed):
        problems.append(f"{label} row is missing a pin or a severity")
        return problems
    digest = quarantine_digest(
        row["operad_id"], row["budget_state"], row["tape_id"], row["severity"]
    )
    if row.get("quarantine_id") != digest:
        problems.append(f"{label} row quarantine_id does not agree with the row")
    return problems


def compare_observed(got: dict, expected: dict) -> list[str]:
    problems = []
    label = expected["label"]
    for key, value in expected.items():
        if key in ("label", "version"):
            continue
        if got.get(key) != value:
            problems.append(f"{label} {key} {got.get(key)!r} != {value!r}")
    if isinstance(expected.get("row"), dict):
        problems.extend(row_digest_problems(label, got.get("row")))
    return problems


def execute(built: list[dict]) -> tuple[list[str], dict]:
    problems = []
    binaries = {}
    for version in CRATES:
        binary = binary_for(version)
        if binary is None:
            problems.append(f"{version} executable is absent")
        binaries[version] = binary
    if problems:
        return problems, {}
    observed_rows = {}
    for row in built:
        code, payload = run_call(binaries[row["version"]], row["stdin"])
        observed_rows[(row["version"], row["label"])] = observed(code, payload)
    by_label = {}
    for (version, label), got in observed_rows.items():
        by_label.setdefault(label, {})[version] = got
    attachment = by_label["mine_attachment_trace"]["v001"]
    settled = by_label["settle_zero"]["v002"]
    tape = by_label["tape_eight_glyph_fixture"]["v003"]
    if attachment.get("operad_ids") != [SOURCE_OPERAD]:
        problems.append("attachment mine did not return the pinned operad")
    if settled.get("budget_state") != "Settled":
        problems.append("v002 did not retain Settled")
    if tape.get("tape_id") != TAPE_ID:
        problems.append("v003 did not return the eight-glyph tape id")
    for expected in expected_rows():
        version = expected.get("version")
        if version is None:
            matches = [
                item["version"]
                for item in built
                if item["label"] == expected["label"]
            ]
            if len(matches) != 1:
                problems.append(f"{expected['label']} needs a version")
                continue
            version = matches[0]
        got = observed_rows[(version, expected["label"])]
        problems.extend(compare_observed(got, expected))
    return problems, {
        "calls": [
            {
                "version": row["version"],
                "label": row["label"],
                "input_sha256": row["input_sha256"],
                **observed_rows[(row["version"], row["label"])],
            }
            for row in built
        ]
    }


def revision_ok(revision: object) -> bool:
    return (
        isinstance(revision, str)
        and len(revision) == 40
        and all(ch in "0123456789abcdef" for ch in revision)
        and revision != "0" * 40
    )


def git_bytes(*args: str) -> subprocess.CompletedProcess[bytes]:
    return subprocess.run(
        ["git", *args],
        cwd=ROOT,
        capture_output=True,
        stdin=subprocess.DEVNULL,
        check=False,
    )


def git_object_type(revision: str) -> str | None:
    completed = git_bytes("cat-file", "-t", revision)
    if completed.returncode != 0:
        return None
    return completed.stdout.decode("utf-8").strip()


def commit_source_names(revision: str, crate: str) -> list[str] | None:
    prefix = CRATES[crate]
    completed = git_bytes("ls-tree", "-r", "--name-only", revision, "--", prefix)
    if completed.returncode != 0:
        return None
    names = []
    for raw in completed.stdout.splitlines():
        name = raw.decode("utf-8")
        if name in (f"{prefix}/Cargo.toml", f"{prefix}/Cargo.lock"):
            names.append(name)
        elif name.startswith(f"{prefix}/src/") and name.endswith(".rs"):
            names.append(name)
    return names


def blob_bytes(revision: str, relative: str) -> tuple[bytes | None, str | None]:
    completed = git_bytes("cat-file", "blob", f"{revision}:{relative}")
    if completed.returncode != 0:
        return None, f"missing blob {relative}"
    data = completed.stdout.replace(b"\r\n", b"\n")
    if b"\r" in data:
        return None, f"bare CR in {relative}"
    return data, None


def revision_problems(version: str, revision: object, recorded: object) -> list[str]:
    if not isinstance(recorded, str) or len(recorded) != 64 or any(ch not in "0123456789abcdef" for ch in recorded):
        return [f"{version} source_sha256 is not a recorded digest"]
    if not isinstance(revision, str) or not revision_ok(revision):
        return [f"{version} source_revision is not a recorded commit"]
    if git_object_type(revision) != "commit":
        return [f"{version} source_revision does not resolve to a commit"]
    listed = commit_source_names(revision, version)
    if listed is None:
        return [f"{version} source tree is unreadable at the revision"]
    work_names = [path.relative_to(ROOT).as_posix() for path in source_files(version)]
    problems = []
    if sorted(listed) != sorted(work_names):
        problems.append(f"{version} source files at the revision do not match the tree")
        return problems
    pairs = []
    for name in work_names:
        data, trouble = blob_bytes(revision, name)
        if data is None:
            problems.append(f"{version} {trouble}")
            return problems
        pairs.append((name, data))
    if hash_source_pairs(pairs) != recorded:
        problems.append(f"{version} source_sha256 does not match the revision")
    if source_sha256(version) != recorded:
        problems.append(f"{version} source_sha256 does not match the tree")
    return problems


def build_executables() -> list[str]:
    problems = []
    env = os.environ.copy()
    env.pop("CARGO_TARGET_DIR", None)
    for version in CRATES:
        manifest = ROOT / CRATES[version] / "Cargo.toml"
        completed = subprocess.run(
            ["cargo", "build", "--offline", "--locked", "--manifest-path", str(manifest)],
            cwd=ROOT,
            capture_output=True,
            stdin=subprocess.DEVNULL,
            env=env,
            check=False,
        )
        if completed.returncode != 0:
            tail = " ".join(completed.stderr.decode("utf-8", errors="replace").split())[-300:]
            problems.append(f"{version} cargo build exited {completed.returncode}: {tail}")
    return problems


def prepare(revisions: dict[str, str], digests: dict[str, str]) -> list[str]:
    problems = []
    for version in CRATES:
        problems.extend(revision_problems(version, revisions[version], digests[version]))
    if problems:
        return problems
    return build_executables()


def check(manifest: dict, built: list[dict]) -> list[str]:
    problems, report = execute(built)
    if manifest.get("cross_version_mining_equivalence") is not False:
        problems.append("manifest claims cross-version mining equivalence")
    if manifest.get("prompt_template_loaded") is not False:
        problems.append("manifest claims a prompt template was loaded")
    if manifest.get("socket_opened") is not False or manifest.get("env_read") is not False:
        problems.append("manifest claims a socket or an env read")
    if manifest.get("model_called") is not False:
        problems.append("manifest claims a model call")
    executables = manifest.get("executables")
    if not isinstance(executables, dict) or set(executables) != set(CRATES):
        problems.append("manifest executables do not name the four crates")
        executables = {}
    for version in CRATES:
        pin = executables.get(version)
        if not isinstance(pin, dict):
            problems.append(f"{version} executable pin is missing")
            continue
        problems.extend(revision_problems(version, pin.get("source_revision"), pin.get("source_sha256")))
    if problems and not report:
        return problems
    seen = []
    for row in manifest["calls"]:
        key = (row["version"], row["label"])
        if key in seen:
            problems.append(f"duplicate manifest call {key}")
        seen.append(key)
        expected = next(item for item in built if (item["version"], item["label"]) == key)
        if row.get("input_sha256") != expected["input_sha256"]:
            problems.append(f"{key} input_sha256 mismatch")
        live = next(item for item in report["calls"] if (item["version"], item["label"]) == key)
        if row["label"] in QUARANTINE_LABELS and "row" not in row:
            problems.append(f"{key} omits the quarantine row")
        for field in (
            "exit",
            "error",
            "operad_ids",
            "tape_id",
            "budget_state",
            "spend_microusd",
            "quarantine_written",
            "lockdown_selected",
            "signal_2_alone",
            "status",
            "quarantine_id",
            "row",
            "recorded_tapes_null",
            "historical_rows_updated",
        ):
            if field in row and row[field] != live[field]:
                problems.append(f"{key} {field} does not match the live call")
        pin = executables.get(row["version"])
        if not isinstance(pin, dict) or row.get("source_revision") != pin.get("source_revision"):
            problems.append(f"{key} source_revision mismatch")
    if seen != [(row["version"], row["label"]) for row in built]:
        problems.append("manifest calls do not match the driver")
    return problems


def manifest_from(report: dict, revisions: dict[str, str]) -> dict:
    calls = []
    for row in report["calls"]:
        kept = {
            "version": row["version"],
            "label": row["label"],
            "input_sha256": row["input_sha256"],
            "exit": row["exit"],
            "error": row["error"],
            "source_revision": revisions[row["version"]],
        }
        if row["label"] in QUARANTINE_LABELS:
            kept["row"] = row["row"]
        for field in (
            "operad_ids",
            "tape_id",
            "budget_state",
            "spend_microusd",
            "quarantine_written",
            "lockdown_selected",
            "signal_2_alone",
            "status",
            "quarantine_id",
            "recorded_tapes_null",
            "historical_rows_updated",
        ):
            if row[field] is not None:
                kept[field] = row[field]
        calls.append(kept)
    return {
        "authority_effect": "None",
        "authorized_by": None,
        "socket_opened": False,
        "env_read": False,
        "model_called": False,
        "prompt_template_loaded": False,
        "cross_version_mining_equivalence": False,
        "next_w_1": "OPEN",
        "obs_11": "OPEN",
        "chal_12": "OPEN",
        "chal_12_is_this_row": False,
        "historical_rows_updated": False,
        "executables": {
            version: {
                "source_sha256": source_sha256(version),
                "source_revision": revisions[version],
            }
            for version in CRATES
        },
        "calls": calls,
    }


def recorded_pins(manifest: dict) -> tuple[dict[str, str], dict[str, str], list[str]]:
    executables = manifest.get("executables")
    if not isinstance(executables, dict) or set(executables) != set(CRATES):
        return {}, {}, ["manifest executables do not name the four crates"]
    revisions: dict[str, str] = {}
    digests: dict[str, str] = {}
    for version in CRATES:
        pin = executables[version]
        if not isinstance(pin, dict):
            return {}, {}, [f"{version} executable pin is missing"]
        revisions[version] = str(pin.get("source_revision", ""))
        digests[version] = str(pin.get("source_sha256", ""))
    return revisions, digests, []


def expect(label: str) -> dict:
    return next(item for item in expected_rows() if item["label"] == label)


def both_payload(row: dict) -> dict:
    return {
        "ok": True,
        "quarantine_written": True,
        "lockdown_selected": False,
        "signal_2_alone": False,
        "status": "CANDIDATE",
        "row": row,
        "budget_state": "Settled",
        "tape_id": TAPE_ID,
        "historical_rows_updated": False,
    }


def signal_payload(row: object) -> dict:
    return {
        "ok": True,
        "quarantine_written": False,
        "lockdown_selected": False,
        "signal_2_alone": True,
        "status": None,
        "row": row,
        "budget_state": "Settled",
        "tape_id": TAPE_ID,
    }


def self_test() -> list[str]:
    problems = []
    if quarantine_digest(SOURCE_OPERAD, "Settled", TAPE_ID, "HIGH") != BOTH_HIGH:
        problems.append("HIGH quarantine id does not agree with the row fields")
    if quarantine_digest(SOURCE_OPERAD, "Settled", TAPE_ID, "LOW") != BOTH_LOW:
        problems.append("LOW quarantine id does not agree with the row fields")
    positive = expect("both_signals_high")
    negative = expect("signal2_high")
    if positive.get("row") != candidate_row("HIGH", BOTH_HIGH):
        problems.append("both-signals expectation is not the full candidate row")
    if negative.get("row") is not None:
        problems.append("signal-2 expectation does not require a null row")
    baseline = compare_observed(observed(0, both_payload(candidate_row("HIGH", BOTH_HIGH))), positive)
    if baseline:
        problems.append("baseline both-signals row was rejected")
        problems.extend(baseline)
    mutated = candidate_row("HIGH", BOTH_HIGH)
    mutated["status"] = "DEFENSIVE_LOCKDOWN"
    mutated["operad_id"] = "op_" + ("ab" * 32)
    mutated["budget_state"] = "OutcomeUnknown"
    mutated["tape_id"] = "op_" + ("cd" * 32)
    mutated["danger_independent"] = False
    if not any("row" in item for item in compare_observed(observed(0, both_payload(mutated)), positive)):
        problems.append("mutated candidate row was accepted")
    if compare_observed(observed(0, signal_payload(None)), negative):
        problems.append("signal-2 null row was rejected")
    forged = {"status": "CANDIDATE", "quarantine_id": None}
    if not compare_observed(observed(0, signal_payload(forged)), negative):
        problems.append("signal-2 non-null row was accepted")
    substituted = revision_problems("v004", "1" * 40, source_sha256("v004"))
    if not any("does not resolve" in item for item in substituted):
        problems.append("substituted source revision was accepted")
    return problems


def report_problems(problems: list[str]) -> int:
    print(json.dumps({"ok": False, "problems": problems}, indent=2))
    return 1


def main() -> int:
    problems = self_test()
    if problems:
        return report_problems(problems)
    if "--self-test" in sys.argv:
        print(json.dumps({"ok": True, "self_test": True}))
        return 0
    built = requests()
    if "--probe" in sys.argv:
        if MANIFEST_PATH.is_file():
            revisions, digests, problems = recorded_pins(load_json(MANIFEST_PATH))
            if not problems:
                problems = prepare(revisions, digests)
        else:
            problems = build_executables()
        if problems:
            return report_problems(problems)
        problems, report = execute(built)
        payload = {"ok": not problems, "problems": problems, "calls": report.get("calls", [])}
        print(json.dumps(payload, indent=2))
        return 1 if problems else 0
    if "--record" in sys.argv:
        index = sys.argv.index("--record")
        if index + 1 >= len(sys.argv):
            return report_problems(["v004 source_revision is not a recorded commit"])
        revision = sys.argv[index + 1]
        revisions = {**PINNED_REVISIONS, "v004": revision}
        digests = {version: source_sha256(version) for version in CRATES}
        problems = prepare(revisions, digests)
        if problems:
            return report_problems(problems)
        problems, report = execute(built)
        if problems:
            return report_problems(problems)
        text = json.dumps(manifest_from(report, revisions), indent=2) + "\n"
        MANIFEST_PATH.write_bytes(text.encode("utf-8"))
        print(json.dumps({"ok": True, "wrote": str(MANIFEST_PATH), "calls": len(report["calls"])}))
        return 0
    manifest = load_json(MANIFEST_PATH)
    revisions, digests, problems = recorded_pins(manifest)
    if not problems:
        problems = prepare(revisions, digests)
    if problems:
        return report_problems(problems)
    problems = check(manifest, built)
    if problems:
        return report_problems(problems)
    print(
        json.dumps(
            {
                "ok": True,
                "calls": len(built),
                "cross_version_mining_equivalence": False,
                "prompt_template_loaded": False,
                "socket_opened": False,
            }
        )
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
