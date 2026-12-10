"""Offline replay of the v001-v003 NEXT-W-1 calls.

Constructs each stdin envelope, checks its sha256 against replay_manifest.json,
and runs the local debug executable when that file is present. A missing
executable exits 2. This script does not open a socket, does not read a
dotenv file, and does not call a model.

The recorded binary sha256 identifies the executable used when the manifest
was written. A later debug build can hash differently. The checked results
are the exit, the error, and the ids.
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
MANIFEST_PATH = HERE / "replay_manifest.json"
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
EVIDENCE = (
    "caller_supplied. The source operad is the v001 mine of attachment_trace.json. "
    "The letters are the eight-glyph fixture. This call does not update the three "
    "leave_recorded rows. NEXT-W-1 stays OPEN."
)
EIGHT = ["E", "R", "C", "I", "\u039b", "D", "M", "T"]

CRATES = {
    "v001": "src/rust/omega_engine/woland_v001",
    "v002": "src/rust/omega_engine/woland_v002",
    "v003": "src/rust/omega_engine/woland_v003",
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


def requests() -> list[dict]:
    traces = load_json(TRACES_PATH)
    attachment = load_json(ATTACHMENT_TRACE)
    body_template = json.loads(json.dumps(traces))
    body_template["prompt_template_id"] = "operad_compressed"
    trace_template = json.loads(json.dumps(traces))
    trace_template["traces"][0]["prompt_template_id"] = "operad_compressed"
    rows = [
        ("v001", "mine_recorded_traces", "mine-operads", traces),
        ("v001", "mine_rejects_template_on_body", "mine-operads", body_template),
        ("v001", "mine_rejects_template_on_trace", "mine-operads", trace_template),
        ("v001", "screen_command_present", "screen", {}),
        ("v001", "mine_attachment_trace", "mine-operads", attachment),
        ("v002", "mine_command", "mine-operads", {}),
        ("v002", "screen_command", "screen", {}),
        ("v003", "mine_command", "mine-operads", {}),
        ("v003", "screen_command", "screen", {}),
        ("v003", "tape_of_stage_names", "tape", {"op": "mine", "letters": ["PROPOSE", "CHECK"]}),
        ("v003", "tape_of_template_slug", "tape", {"op": "mine", "letters": ["operad_compressed"]}),
        ("v003", "tape_eight_glyph_fixture", "tape", {"op": "mine", "letters": EIGHT}),
        (
            "v003",
            "tape_rejects_template_field",
            "tape",
            {"op": "mine", "letters": EIGHT, "prompt_template_id": "operad_compressed"},
        ),
        (
            "v003",
            "attach_explicit_fixture",
            "tape",
            {
                "op": "attach",
                "operad_id": SOURCE_OPERAD,
                "letters": EIGHT,
                "evidence": EVIDENCE,
            },
        ),
        ("v003", "leave_recorded", "tape", {"op": "leave_recorded"}),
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


def observed_ids(payload: dict) -> dict:
    operad_ids = []
    if isinstance(payload.get("operads"), list):
        operad_ids = [row.get("operad_id") for row in payload["operads"]]
    recorded_rows = payload.get("rows")
    tapes_null = None
    if isinstance(recorded_rows, list):
        tapes_null = all(row.get("tape") is None and row.get("attached") is False for row in recorded_rows)
    return {
        "exit_ok": payload.get("ok"),
        "error": payload.get("error"),
        "operad_ids": operad_ids,
        "tape_id": payload.get("tape_id"),
        "source_operad_id": payload.get("operad_id") if payload.get("tape_id") else None,
        "recorded_tapes_null": tapes_null,
    }


def binary_for(version: str) -> Path | None:
    path = ROOT / CRATES[version] / "target/debug" / f"woland_{version}.exe"
    if path.is_file():
        return path
    plain = path.with_suffix("")
    if plain.is_file():
        return plain
    return None


def check(manifest: dict) -> list[str]:
    problems = []
    built = {(row["version"], row["label"]): row for row in requests()}
    expected_rows = manifest["calls"]
    expected_keys = [(row["version"], row["label"]) for row in expected_rows]
    if expected_keys != list(built):
        problems.append("manifest call order does not match the driver")
    binaries: dict[str, Path | None] = {}
    for version in CRATES:
        pin = manifest["executables"][version]
        if source_sha256(version) != pin["source_sha256"]:
            problems.append(f"{version} source_sha256 does not match the tree")
        revision = pin["source_revision"]
        if len(revision) != 40 or any(ch not in "0123456789abcdef" for ch in revision) or revision == "0" * 40:
            problems.append(f"{version} source_revision is not a recorded commit")
        binaries[version] = binary_for(version)
        if binaries[version] is None:
            problems.append(f"{version} executable is absent")
    if problems:
        return problems
    for expected in expected_rows:
        row = built[(expected["version"], expected["label"])]
        if row["input_sha256"] != expected["input_sha256"]:
            problems.append(f"{expected['label']} input_sha256 mismatch")
            continue
        code, payload = run_call(binaries[row["version"]], row["stdin"])
        got = observed_ids(payload)
        if code != expected["exit"]:
            problems.append(f"{expected['label']} exit {code} != {expected['exit']}")
        if got["error"] != expected["error"]:
            problems.append(f"{expected['label']} error {got['error']!r}")
        if got["operad_ids"] != expected["operad_ids"]:
            problems.append(f"{expected['label']} operad_ids {got['operad_ids']!r}")
        if got["tape_id"] != expected["tape_id"]:
            problems.append(f"{expected['label']} tape_id {got['tape_id']!r}")
        if got["source_operad_id"] != expected["source_operad_id"]:
            problems.append(f"{expected['label']} source_operad_id mismatch")
        if got["recorded_tapes_null"] != expected["recorded_tapes_null"]:
            problems.append(f"{expected['label']} recorded tape rows changed")
    compare = load_json(HERE / "mine_compare.json")
    if compare.get("cross_version_mining_equivalence") is not False:
        problems.append("mine_compare claims cross-version mining equivalence")
    seen = set()
    for row in compare["calls"]:
        key = (row["version"], row["label"])
        if key in seen:
            problems.append(f"duplicate compare call {key}")
        seen.add(key)
        expected = built[key]
        manifest_row = next(item for item in expected_rows if (item["version"], item["label"]) == key)
        if row.get("input_sha256") != expected["input_sha256"]:
            problems.append(f"{key} compare input_sha256 mismatch")
        if row.get("exit") != manifest_row["exit"] or row.get("error") != manifest_row["error"]:
            problems.append(f"{key} compare result mismatch")
        if row.get("source_revision") != manifest["executables"][row["version"]]["source_revision"]:
            problems.append(f"{key} compare source_revision mismatch")
    if seen != set(built):
        problems.append("mine_compare calls do not match the driver")
    return problems


def main() -> int:
    if not MANIFEST_PATH.is_file():
        print("replay_manifest.json is absent", file=sys.stderr)
        return 2
    manifest = load_json(MANIFEST_PATH)
    problems = check(manifest)
    if problems:
        for problem in problems:
            print(problem, file=sys.stderr)
        return 1
    print(
        json.dumps(
            {
                "ok": True,
                "calls": len(manifest["calls"]),
                "cross_version_mining_equivalence": False,
                "prompt_template_loaded": False,
                "socket_opened": False,
            },
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
