"""Bundle explicitly selected AutoP evidence without rewriting producer bytes."""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import shutil

COMMANDS = (
    "stage-minus1-battery",
    "stage1-append-1", "stage1-resolve-1",
    "stage1-append-2", "stage1-resolve-2",
    "stage1-append-3", "stage1-resolve-3",
    "stage2-canary", "stage2-python", "stage4-budget",
    "stage5-parity-utf8-before", "stage5-mirror-repair",
    "stage5-parity-after", "stage5-knowledge",
    "stage6-agents", "stage6-skills", "stage6-evals", "stage6-usage",
    "stage6-surface", "stage6-python", "repair-markdown-lint",
    "final-source-budget", "final-source-knowledge",
    "final-source-parity", "final-source-battery",
)
CANARIES = (
    "truth-bounded-as-unrestricted",
    "truth-model-self-certification",
    "truth-proposal-authority-collapse",
)


def digest(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def strict_text(path: Path) -> tuple[bytes, str]:
    raw = path.read_bytes()
    if raw.startswith(b"\xef\xbb\xbf"):
        raise ValueError(f"BOM: {path}")
    text = raw.decode("utf-8", errors="strict")
    if text.encode("utf-8") != raw:
        raise ValueError(f"UTF8_ROUNDTRIP: {path}")
    return raw, text


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    source, destination = args.input.resolve(), args.output.resolve()
    if destination.exists():
        raise ValueError("OUTPUT_EXISTS: preserve earlier evidence")
    commands = []
    for name in COMMANDS:
        raw, receipt_text = strict_text(source / f"commands/{name}.receipt.json")
        receipt = json.loads(receipt_text)
        if receipt["name"] != name or receipt["authority_effect"] != "None":
            raise ValueError(f"RECEIPT_BINDING: {name}")
        if receipt["exit_code"] != 0 or receipt["failure"] is not None:
            raise ValueError(f"UNEXPECTED_COMMAND_FAILURE: {name}")
        if receipt["source_commit"] != receipt["source_commit_after"]:
            raise ValueError(f"SOURCE_MOVED: {name}")
        row = {"name": name, "receipt_utf8": receipt_text, "receipt_sha256": digest(raw)}
        for stream in ("stdout", "stderr"):
            stream_raw, stream_text = strict_text(source / f"commands/{name}.{stream}.log")
            if digest(stream_raw) != receipt[f"{stream}_sha256"]:
                raise ValueError(f"OUTPUT_DIGEST: {name}/{stream}")
            row[f"{stream}_utf8"] = stream_text
        commands.append(row)
    files = ["report.md", "capture.py", "inspect_surface.py", "bundle_evidence.py"]
    files += [f"intake/episode-{n}.json" for n in (1, 2, 3)]
    files += [f"canary/{name}.{suffix}.json"
              for name in CANARIES for suffix in ("spec", "evaluation-receipt")]
    files += ["canary/truth-boundary.fixture-bank.json", "canary/admission-request.json"]
    files += [f"{batch}/{name}" for batch in ("stage2-python", "stage6-python")
              for name in ("receipt.json", "pytest.session.json", "pytest.junit.xml",
                           "pytest-batch.stdout.log", "pytest-batch.stderr.log")]
    if len(files) != len(set(files)):
        raise ValueError("DUPLICATE_SELECTION")
    for name in files:
        strict_text(source / name)
    destination.mkdir(parents=True)
    for name in sorted(files):
        target = destination / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source / name, target)
    payload = {"schema": "omega.autop.command-bundle.v1",
               "authority_effect": "None", "commands": commands}
    (destination / "commands.json").write_text(
        json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n"
    )
    files.append("commands.json")
    inventory = [{"path": name, "bytes": (destination / name).stat().st_size,
                  "sha256": digest((destination / name).read_bytes())}
                 for name in sorted(files, key=lambda name: name.encode("utf-8"))]
    manifest = {"schema": "omega.autop.evidence-inventory.v1", "authority_effect": "None",
                "scope": "explicit evidence files; inventory excludes itself",
                "intake_commit": "58e57f8eae38688c3b222c40851806dce380202f",
                "repair_commit": "333abe77f4cdd7060611abee3edec0d21b4cb093",
                "entries": inventory}
    (destination / "inventory.json").write_text(
        json.dumps(manifest, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n"
    )
    print(json.dumps({"files_including_inventory": len(files) + 1,
                      "commands": len(commands), "output": str(destination)}))


if __name__ == "__main__":
    main()
