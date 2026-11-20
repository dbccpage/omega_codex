"""Replay the supplied Newton-flow review against the seven files reviewed in v0.2."""

import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from zipfile import ZipFile


PAPER = Path(__file__).resolve().parents[1]
ARTIFACTS = PAPER / "docs/proof_artifacts"
REVIEW_DIGEST = "8adf3c141565f10f3ea7fbe910a04388d034b909ebd1fdad0bcf9a9e71e828fd"
SHARED = {
    "rspa.2025.0413.pdf": PAPER / "rspa.2025.0413.pdf",
    "replay_paper.py": PAPER / "code/replay_paper.py",
    "analytic_checks.json": ARTIFACTS / "analytic_checks.json",
}


def main():
    archive = ARTIFACTS / "classical_action_review_checks.zip"
    if hashlib.sha256(archive.read_bytes()).hexdigest() != REVIEW_DIGEST:
        raise ValueError("The supplied review archive has changed")
    with ZipFile(archive) as review:
        recorded = json.loads(review.read("review_checks.json"))
        program = review.read("independent_checks.py")
    if hashlib.sha256(program).hexdigest() != recorded["checker_sha256"]:
        raise ValueError("The submitted Newton-flow checker differs from its receipt")

    with tempfile.TemporaryDirectory() as path, ZipFile(ARTIFACTS / "reviewed_texts_v02.zip") as texts:
        directory = Path(path)
        for name, expected in recorded["input_sha256"].items():
            data = SHARED[name].read_bytes() if name in SHARED else texts.read(name)
            if hashlib.sha256(data).hexdigest() != expected:
                raise ValueError(f"Original review input differs: {name}")
            (directory / name).write_bytes(data)
        checker = directory / "independent_checks.py"
        checker.write_bytes(program)
        output = directory / "result.json"
        subprocess.run(
            [sys.executable, "-B", str(checker), "--inputs", path, "--output", str(output)],
            cwd=directory, check=True,
        )
        if json.loads(output.read_text(encoding="utf-8")) != recorded:
            raise ValueError("Recomputed quantities, inputs, checker or SymPy version differ")
    print("All seven input hashes and the complete original review receipt matched.")


if __name__ == "__main__":
    main()
