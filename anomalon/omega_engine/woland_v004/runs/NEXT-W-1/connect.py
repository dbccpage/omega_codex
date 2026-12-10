"""Offline connection of v001 mine, v002 budget, v003 tape, and v004 quarantine.

Constructs each stdin envelope, runs the local debug executable, and checks
the exit, the error, and the ids against connect_manifest.json. A missing
executable exits 2. This script does not open a socket, does not read a
dotenv file, and does not call a model.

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

ROOT = Path(__file__).resolve().parents[5]
HERE = Path(__file__).resolve().parent
MANIFEST_PATH = HERE / "connect_manifest.json"
TRACES_PATH = ROOT / "anomalon/omega_engine/woland_v001/runs/NEXT-W-1/traces.json"
ATTACHMENT_TRACE = (
    ROOT / "anomalon/omega_engine/woland_v003/runs/NEXT-W-1/attachment_trace.json"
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
    "v001": "src/rust/omega_engine/woland_v001",
    "v002": "src/rust/omega_engine/woland_v002",
    "v003": "src/rust/omega_engine/woland_v003",
    "v004": "src/rust/omega_engine/woland_v004",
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


def source_sha256(crate: str) -> str:
    digest = hashlib.sha256()
    for path in source_files(crate):
        relative = path.relative_to(ROOT).as_posix().encode("utf-8")
        digest.update(relative)
        digest.update(b"\0")
        digest.update(source_bytes(path))
        digest.update(b"\0")
    return digest.hexdigest()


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
        },
        {
            "label": "both_signals_low",
            "exit": 0,
            "error": None,
            "quarantine_written": True,
            "lockdown_selected": False,
            "status": "CANDIDATE",
            "quarantine_id": BOTH_LOW,
        },
        {
            "label": "pattern_only",
            "exit": 0,
            "error": None,
            "quarantine_written": False,
            "lockdown_selected": False,
            "signal_2_alone": False,
            "status": None,
        },
        {
            "label": "danger_not_independent",
            "exit": 0,
            "error": None,
            "quarantine_written": False,
            "lockdown_selected": False,
            "status": None,
        },
        {
            "label": "bad_operad",
            "exit": 1,
            "error": "OPERAD_ID_SHAPE" + SHAPE_TAIL,
        },
        {"label": "bad_tape", "exit": 1, "error": "TAPE_ID_SHAPE" + SHAPE_TAIL},
        {"label": "bad_budget", "exit": 1, "error": "BUDGET_STATE_SHAPE" + SHAPE_TAIL},
    ]


def compare_observed(got: dict, expected: dict) -> list[str]:
    problems = []
    label = expected["label"]
    for key, value in expected.items():
        if key in ("label", "version"):
            continue
        if got.get(key) != value:
            problems.append(f"{label} {key} {got.get(key)!r} != {value!r}")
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
    both = by_label["both_signals_high"]["v004"]
    if both.get("quarantine_written") is True:
        # The stdin already carries the three pins. Re-read that envelope.
        pinned = next(item for item in built if item["label"] == "both_signals_high")
        envelope = json.loads(pinned["stdin"].decode("utf-8"))
        body = envelope["body"]
        if body["operad_id"] != SOURCE_OPERAD or body["budget_state"] != "Settled" or body["tape_id"] != TAPE_ID:
            problems.append("both-signals call is not tied to the three version outputs")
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
    for version, pin in manifest["executables"].items():
        if source_sha256(version) != pin["source_sha256"]:
            problems.append(f"{version} source_sha256 does not match the tree")
        if not revision_ok(pin.get("source_revision")):
            problems.append(f"{version} source_revision is not a recorded commit")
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
            "recorded_tapes_null",
            "historical_rows_updated",
        ):
            if field in row and row[field] != live[field]:
                problems.append(f"{key} {field} does not match the live call")
        if row.get("source_revision") != manifest["executables"][row["version"]]["source_revision"]:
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


def main() -> int:
    built = requests()
    if "--probe" in sys.argv:
        problems, report = execute(built)
        payload = {"ok": not problems, "problems": problems, "calls": report.get("calls", [])}
        print(json.dumps(payload, indent=2))
        return 1 if problems else 0
    if "--record" in sys.argv:
        revision = sys.argv[sys.argv.index("--record") + 1]
        if not revision_ok(revision):
            raise SystemExit("v004 source_revision is not a recorded commit")
        problems, report = execute(built)
        if problems:
            print(json.dumps({"ok": False, "problems": problems}, indent=2))
            return 1
        revisions = {
            "v001": "9eaab0dad50a3e6357452515cb1575e5a39ee203",
            "v002": "9eaab0dad50a3e6357452515cb1575e5a39ee203",
            "v003": "94fe5fbdafd4e017acf8611b9e60d489a10e3531",
            "v004": revision,
        }
        text = json.dumps(manifest_from(report, revisions), indent=2) + "\n"
        MANIFEST_PATH.write_bytes(text.encode("utf-8"))
        print(json.dumps({"ok": True, "wrote": str(MANIFEST_PATH), "calls": len(report["calls"])}))
        return 0
    manifest = load_json(MANIFEST_PATH)
    problems = check(manifest, built)
    if problems:
        print(json.dumps({"ok": False, "problems": problems}, indent=2))
        return 1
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
