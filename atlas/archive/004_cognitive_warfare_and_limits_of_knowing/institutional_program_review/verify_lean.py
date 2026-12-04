"""Compile this review's scoped Lean sources in a fresh private import library.

Does not refresh historical receipts or rely on existing project .olean files.
Prints a new JSON record to stdout; redirect it to a new file for a later review.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import zipfile

ARCHIVE = Path(__file__).resolve().parents[1]
ROOT = ARCHIVE.parents[2]
LEAN_ROOTS = (ROOT / "lean4", ROOT / "fm/lean/Math")
DARK = ARCHIVE / "institutional_darkening"
IK = ARCHIVE / "institutional_knowledge_transfer"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def run(args, *, cwd=ROOT, env=None, source=None):
    p = subprocess.run([str(a) for a in args], cwd=cwd, env=env, input=source,
                       text=True, capture_output=True, timeout=180)
    if p.returncode:
        raise RuntimeError(f"{args}: {p.stdout}\n{p.stderr}")
    return p.stdout


def imports(data):
    paths = []
    for line in data.decode("utf-8-sig").splitlines():
        match = re.match(r"^\s*(?:(?:public|meta)\s+)*import\s+(.+)", line)
        if match:
            for name in match[1].split("--")[0].split():
                relative = Path(*name.split(".")).with_suffix(".lean")
                for root in LEAN_ROOTS:
                    path = root / relative
                    if path.is_file():
                        paths.append(path)
                        break
    return paths


def axioms(output):
    pattern = r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
    result = {m[1]: sorted(v.strip() for v in (m[2] or "").split(",") if v.strip())
              for m in re.finditer(pattern, output)}
    for name, deps in result.items():
        if set(deps) - {"propext", "Quot.sound"}:
            raise ValueError(f"Unexpected dependencies for {name}: {deps}")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", required=True, help="Pinned Lean 4.33.0 executable")
    args = parser.parse_args()
    version = run([args.lean, "--version"]).strip()
    if "version 4.33.0," not in version or "d8b18978322de05a8f3dba51ef03cf5461676c17" not in version:
        raise ValueError(version)
    active = run(["ps", "-A", "-o", "comm="])
    if any(Path(s.strip()).name in {"lean", "lake", "cargo", "rustc", "leanc"}
           for s in active.splitlines()):
        raise RuntimeError("Another compiler is running; follow its result before starting this review.")
    archive = DARK / "receipts/promotion/submitted_sources.zip"
    member = "experiments/institutional_dark_age/lean4/InstitutionalCorrectionModel.lean"
    with zipfile.ZipFile(archive) as z:
        submitted = z.read(member)
    sources = [IK / "lean4/PartialSender.lean", DARK / "lean4/ObserverCompletionModel.lean",
               DARK / "lean4/InstitutionalCorrectionModel.lean", DARK / "lean4/SourceAudit.lean"]
    promoted = [ROOT / "lean4/CognitiveWarfare" / (n + ".lean")
                for n in ("ObserverCompletion", "BenchmarkWarrant")]
    claims = json.loads((IK / "claims.yaml").read_text())
    canonical = {d["name"]: ROOT / d["path"] for c in claims
                 if c["receipt_ids"] == ["IK-RCT-FORMAL-02"] for d in c["lean_declarations"]}
    records, compiled = [], {}
    with tempfile.TemporaryDirectory(prefix="institutional-lean-") as temp:
        base = Path(temp)
        src, lib = base / "src", base / "lib"
        src.mkdir()
        lib.mkdir()
        env = {**os.environ, "LEAN_PATH": str(lib)}

        def build(path):
            key = path.relative_to(ROOT).as_posix()
            if key in compiled:
                return
            data = path.read_bytes()
            dependencies = imports(data)
            for dep in dependencies:
                build(dep)
            short = next(path.relative_to(root) for root in LEAN_ROOTS if path.is_relative_to(root))
            local, obj = src / short, (lib / short).with_suffix(".olean")
            local.parent.mkdir(parents=True, exist_ok=True)
            obj.parent.mkdir(parents=True, exist_ok=True)
            local.write_bytes(data)
            run([args.lean, "-R", ".", "-o", obj, short], cwd=src, env=env)
            compiled[key] = {"source_sha256": sha(data), "olean_sha256": sha(obj.read_bytes()),
                             "imports": [p.relative_to(ROOT).as_posix() for p in dependencies]}

        for data in [p.read_bytes() for p in sources] + [submitted]:
            for dep in imports(data):
                build(dep)
        for p in promoted:
            build(p)
        for p in dict.fromkeys(canonical.values()):
            build(p)
        # SourceAudit also imports two standalone archived, core-only modules.
        archive_root = ROOT / "atlas/archive/004_cognitive_warfare_and_limits_of_knowing/120_institutions_shared_warrant_and_suppression_of_correction"
        for p in [archive_root / "lean/InstitutionalCorrection.lean",
                  archive_root / "editions/0.2/lean4/SuppressionEdition.lean"]:
            run([args.lean, "-R", p.parent, "-o", lib / (p.stem + ".olean"), p], env=env)
            compiled[p.relative_to(ROOT).as_posix()] = {"source_sha256": sha(p.read_bytes())}
        submitted_path = base / "SubmittedInstitutionalCorrectionModel.lean"
        submitted_path.write_bytes(submitted)
        for p in sources + [submitted_path]:
            output = run([args.lean, p], env=env)
            key = f"{archive.relative_to(ROOT)}!{member}" if p == submitted_path else p.relative_to(ROOT).as_posix()
            records.append({"source": key, "source_sha256": sha(p.read_bytes()), "exit_code": 0,
                            "axioms": axioms(output), "stdout": output})
        local = sources[0]
        run([args.lean, "-R", local.parent, "-o", lib / "PartialSender.olean", local], env=env)
        controls = json.loads((IK / "receipts/formal_new.json").read_text())["boundary_control_run"]["lean_stdin"]
        run([args.lean, "--stdin"], env=env, source=controls)
        census = "\n".join("import CognitiveWarfare." + p.stem for p in promoted) + "\n"
        for p in promoted:
            for name in re.findall(r"^theorem\s+(\w+)", p.read_text(), re.M):
                census += f"#print axioms CognitiveWarfare.{p.stem}.{name}\n"
        deps = axioms(run([args.lean, "--stdin"], env=env, source=census))
        inspection = "\n".join("import " + ".".join(p.relative_to(ROOT / "lean4").with_suffix("").parts)
                               for p in dict.fromkeys(canonical.values())) + "\n"
        for name in canonical:
            inspection += f"#check {name}\n#print axioms {name}\n"
        signatures = run([args.lean, "--stdin"], env=env, source=inspection)
        canonical_deps = axioms(signatures)
        if set(canonical_deps) != set(canonical):
            raise ValueError("Canonical declaration census incomplete")
    print(json.dumps({"revision": run(["git", "rev-parse", "HEAD"]).strip(), "lean_version": version,
                      "driver_sha256": sha(Path(__file__).read_bytes()), "compiled_sources": compiled,
                      "fixtures": records, "promoted_axioms": deps,
                      "canonical_axioms": canonical_deps, "canonical_kernel_signatures": signatures,
                      "boundary_controls": {"count": 6, "exit_code": 0, "stdin_sha256": sha(controls.encode())},
                      "scope": "Current source closure and named submitted machine; no full historical package rebuild or implementation refinement."}, indent=2))


if __name__ == "__main__":
    main()
