"""Replay the two published TM0 projection tables on their specified inputs."""
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]


def checked_source(repo, binding):
    raw = (repo / binding["path"]).read_bytes()
    if hashlib.sha256(raw).hexdigest() != binding["sha256"]:
        raise ValueError(f"Changed projection implementation: {binding['path']}")
    return raw


def main():
    graph = json.loads((ROOT / "computation_dag.json").read_bytes())
    repo = Path(graph["source_root"])
    record = json.loads((ROOT / graph["tape_class_evidence"]).read_bytes())
    control = record["projection_control"]
    pieces = []
    for binding in control["lean_fragments"]:
        lines = checked_source(repo, binding).decode("utf-8-sig").splitlines()
        for lo, hi in binding["lines"]:
            pieces.append("\n".join(lines[lo - 1:hi]))
    pieces.append((ROOT / control["lean_cases"]).read_text(encoding="utf-8"))
    subprocess.run(["lean", "--stdin"], input="\n".join(pieces),
                   cwd=ROOT.parents[1], encoding="utf-8", check=True)
    with tempfile.TemporaryDirectory() as directory:
        temp = Path(directory)
        (temp / "projection.rs").write_bytes(checked_source(ROOT.parents[1], control["rust_module"]))
        (temp / "cases.rs").write_bytes((ROOT / control["rust_cases"]).read_bytes())
        exe = temp / "cases.exe"
        subprocess.run(["rustc", "--edition=2021", "--test", "cases.rs", "-o", str(exe)],
                       cwd=temp, check=True)
        subprocess.run([str(exe)], check=True)


if __name__ == "__main__":
    main()
