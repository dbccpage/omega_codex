"""Replay the corrected OWE-200 sort rules and the native observations."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent


def dependency_census(output):
    pattern = r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
    return {
        name: [item.strip() for item in entries.split(",") if item.strip()]
        for name, entries in re.findall(pattern, output)
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean_bin", type=Path)
    parser.add_argument("lean4lean", type=Path)
    parser.add_argument("batteries", type=Path)
    args = parser.parse_args()
    receipt = json.loads((HERE / "receipt.json").read_text())
    modules = json.loads((HERE / "upstream_blobs.json").read_text())
    lean_bin = args.lean_bin.resolve()
    lean = lean_bin / "lean"
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if receipt["target_commit"] not in version:
        raise SystemExit(f"Wrong toolchain: {version}")
    for name, digest in receipt["file_sha256"].items():
        if hashlib.sha256((HERE / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Changed input: {name}")
    with tempfile.TemporaryDirectory(prefix="owe200-corrected-") as scratch:
        work = Path(scratch)
        env = dict(os.environ, PATH=f"{lean_bin}{os.pathsep}{os.environ['PATH']}", LEAN_PATH=scratch)
        for module, expected in modules.items():
            rel = Path(*module.split(".")).with_suffix(".lean")
            checkout = args.batteries if module.startswith("Batteries.") else args.lean4lean
            data = (checkout / rel).read_bytes()
            if hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest() != expected:
                raise SystemExit(f"Wrong upstream source: {rel}")
            (work / rel.parent).mkdir(parents=True, exist_ok=True)
            (work / rel).write_bytes(data)
            subprocess.run([lean, "-o", rel.with_suffix(".olean"), rel], cwd=work, env=env, check=True)
        for module in receipt["module_order"]:
            src = f"{module}.lean"
            shutil.copyfile(HERE / src, work / src)
            run = subprocess.run([lean, "-o", f"{module}.olean", src], cwd=work, env=env,
                                 stdout=subprocess.PIPE, text=True, check=True)
            if module == "KernelObservations":
                if run.stdout.splitlines() != receipt["native_observations"]:
                    raise SystemExit("Native observations differ from the receipt")
            elif dependency_census(run.stdout) != receipt["theorem_dependencies"][module]:
                raise SystemExit(f"Dependency census differs for {module}")
        (work / "CorrectedReview.lean").write_text(receipt["replay_driver"])
        subprocess.run([lean, "-o", "CorrectedReview.olean", "CorrectedReview.lean"],
                       cwd=work, env=env, check=True)
        subprocess.run([lean_bin / "leanchecker", "--fresh", "-v", "CorrectedReview"],
                       cwd=work, env=env, check=True)
    print(f"Verified the OWE-200 corrected-host receipt against {version}")


if __name__ == "__main__":
    main()
