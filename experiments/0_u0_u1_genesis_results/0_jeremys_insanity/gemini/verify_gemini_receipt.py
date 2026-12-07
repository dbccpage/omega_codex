"""Reproducible verification and axiom-audit driver for gemini/ (AuthorityEffect: None)."""

from __future__ import annotations

import argparse
from collections import Counter, deque
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys


GEMINI_DIR = Path(__file__).resolve().parent
REPO_ROOT = GEMINI_DIR.parents[3]
LEAN_FILE = GEMINI_DIR / "jeremys_insanity.lean"
MD_FILE = GEMINI_DIR / "jeremys_insanity.md"
DAG_FILE = GEMINI_DIR / "genesis_obstruction_dag.json"
DEFAULT_OUT = GEMINI_DIR / "verification_receipt.json"
FIVE_CONTROLS_DIR = REPO_ROOT / "experiments" / "0_u0_u1_genesis_results" / "code"

PUBLIC_THEOREM_RE = re.compile(r"^theorem\s+([A-Za-z0-9_.']+)")
NAMESPACE_RE = re.compile(r"^namespace\s+([A-Za-z0-9_.']+)")
SECTION_RE = re.compile(r"^section(?:\s+([A-Za-z0-9_']+))?")
END_RE = re.compile(r"^end(?:\s+([A-Za-z0-9_.']+))?")
AXIOM_ENTRY_RE = re.compile(
    r"^'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|(does not depend on any axioms))",
    flags=re.MULTILINE | re.DOTALL,
)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def parse_public_theorems(lean_text: str) -> list[str]:
    """Extract fully-qualified public theorem names while tracking Lean namespaces/sections."""
    scope_stack: list[tuple[str, str]] = []
    theorems: list[str] = []
    for raw_line in lean_text.splitlines():
        line = raw_line.strip()
        if m := NAMESPACE_RE.match(line):
            for part in m.group(1).split("."):
                scope_stack.append(("ns", part))
        elif m := SECTION_RE.match(line):
            scope_stack.append(("sec", m.group(1) or ""))
        elif m := END_RE.match(line):
            if scope_stack:
                scope_stack.pop()
        elif m := PUBLIC_THEOREM_RE.match(line):
            ns_parts = [name for kind, name in scope_stack if kind == "ns"]
            theorems.append(".".join(ns_parts + [m.group(1)]))
    return theorems


def run_cmd(cmd: list[str], cwd: Path, stdin_text: str | None = None) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=str(cwd),
        input=stdin_text,
        text=True,
        encoding="utf-8",
        errors="replace",
        capture_output=True,
        check=False,
    )


def audit_axioms(lean_text: str, theorems: list[str]) -> tuple[dict[str, list[str]], Counter[str]]:
    """Run `#print axioms` for every public theorem in one `lean --stdin` pass."""
    queries = "\n".join(f"#print axioms {thm}" for thm in theorems)
    proc = run_cmd(["lean", "--stdin"], cwd=GEMINI_DIR, stdin_text=lean_text + "\n" + queries + "\n")
    if proc.returncode != 0:
        raise RuntimeError(f"lean --stdin axiom audit failed (exit {proc.returncode}):\n{proc.stderr}\n{proc.stdout}")

    theorem_axioms: dict[str, list[str]] = {}
    for m in AXIOM_ENTRY_RE.finditer(proc.stdout):
        name = m.group(1)
        if m.group(3):
            theorem_axioms[name] = []
        else:
            raw = [a.strip() for a in m.group(2).replace("\n", " ").split(",") if a.strip()]
            theorem_axioms[name] = raw

    missing = [t for t in theorems if t not in theorem_axioms]
    if missing:
        raise RuntimeError(f"Missing axiom reports for theorems: {missing[:10]}")

    hist: Counter[str] = Counter()
    for thm in theorems:
        axs = theorem_axioms[thm]
        key = "none" if not axs else "[" + ", ".join(axs) + "]"
        hist[key] += 1
    return theorem_axioms, hist


def check_md_sync(lean_text: str, md_text: str) -> dict[str, object]:
    m = re.search(r"```lean\r?\n(.*?)\r?\n```", md_text, flags=re.DOTALL)
    if not m:
        return {"found_block": False, "exact_match": False}
    embedded = m.group(1).replace("\r\n", "\n").rstrip("\n")
    disk_lean = lean_text.replace("\r\n", "\n").rstrip("\n")
    return {
        "found_block": True,
        "exact_match": embedded == disk_lean,
        "embedded_lines": len(embedded.splitlines()),
        "disk_lines": len(disk_lean.splitlines()),
    }


def validate_dag(dag_path: Path) -> dict[str, object]:
    if not dag_path.exists():
        return {"present": False}
    data = json.loads(dag_path.read_text(encoding="utf-8"))
    nodes = data["nodes"]
    edges = data["edges"]
    docs = {d["id"]: d for d in data["documents"]}
    node_ids = [n["id"] for n in nodes]
    if len(node_ids) != len(set(node_ids)):
        raise ValueError("Duplicate node IDs in DAG")
    node_set = set(node_ids)

    indeg = {nid: 0 for nid in node_ids}
    adj: dict[str, list[str]] = {nid: [] for nid in node_ids}
    for e in edges:
        u, v = e["from"], e["to"]
        if u not in node_set or v not in node_set:
            raise ValueError(f"Dangling edge: {u} -> {v}")
        adj[u].append(v)
        indeg[v] += 1

    q = deque([nid for nid in node_ids if indeg[nid] == 0])
    topo: list[str] = []
    while q:
        u = q.popleft()
        topo.append(u)
        for v in adj[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                q.append(v)

    if len(topo) != len(node_ids):
        raise ValueError("Cycle detected in DAG")

    for n in nodes:
        for src in n.get("sources", []):
            doc = docs.get(src["document"])
            if not doc:
                raise ValueError(f"Unknown document {src['document']} in {n['id']}")
            if "lines" in src and "lines" in doc:
                lo, hi = src["lines"]
                if not (1 <= lo <= hi <= doc["lines"]):
                    raise ValueError(f"Out-of-bounds lines {lo}-{hi} in {n['id']} for {doc['name']} (max {doc['lines']})")
            if "pages" in src and "pages" in doc:
                lo, hi = src["pages"]
                if not (1 <= lo <= hi <= doc["pages"]):
                    raise ValueError(f"Out-of-bounds pages {lo}-{hi} in {n['id']} for {doc['name']} (max {doc['pages']})")

    status_counts = Counter(n["status"] for n in nodes)
    return {
        "present": True,
        "valid": True,
        "node_count": len(nodes),
        "edge_count": len(edges),
        "acyclic": True,
        "status_counts": dict(sorted(status_counts.items())),
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=DEFAULT_OUT)
    parser.add_argument("--strict-md", action="store_true")
    parser.add_argument("--strict-dag", action="store_true")
    args = parser.parse_args()

    lean_ver = run_cmd(["lean", "--version"], cwd=GEMINI_DIR)
    lean_check = run_cmd(["lean", "-DwarningAsError=true", str(LEAN_FILE)], cwd=REPO_ROOT)
    if lean_check.returncode != 0:
        print(lean_check.stdout, file=sys.stderr)
        print(lean_check.stderr, file=sys.stderr)
        return lean_check.returncode

    lean_text = LEAN_FILE.read_text(encoding="utf-8")
    theorems = parse_public_theorems(lean_text)
    theorem_axioms, hist = audit_axioms(lean_text, theorems)

    allowed = {"propext", "Quot.sound"}
    unexpected = {
        thm: axs
        for thm, axs in theorem_axioms.items()
        if any(ax not in allowed for ax in axs)
    }
    if unexpected:
        print(f"ERROR: Unexpected axioms (e.g. Classical.choice/sorryAx): {unexpected}", file=sys.stderr)
        return 2

    md_text = MD_FILE.read_text(encoding="utf-8")
    md_sync = check_md_sync(lean_text, md_text)
    if args.strict_md and not md_sync.get("exact_match"):
        print(f"ERROR: Markdown Lean block out of sync: {md_sync}", file=sys.stderr)
        return 3

    dag_info = validate_dag(DAG_FILE)
    if args.strict_dag and not dag_info.get("valid"):
        print(f"ERROR: DAG invalid or missing: {dag_info}", file=sys.stderr)
        return 4

    five_controls_res = run_cmd(
        [sys.executable, "-B", "-m", "unittest", "-v", "test_five_controls.py"],
        cwd=FIVE_CONTROLS_DIR,
    )
    if five_controls_res.returncode != 0:
        print(five_controls_res.stdout, file=sys.stderr)
        print(five_controls_res.stderr, file=sys.stderr)
        return five_controls_res.returncode

    git_head = run_cmd(["git", "rev-parse", "HEAD"], cwd=REPO_ROOT).stdout.strip()

    artifacts = {}
    for p in sorted(GEMINI_DIR.iterdir()):
        if p.is_file() and p.name != args.output.name:
            entry: dict[str, object] = {
                "bytes": p.stat().st_size,
                "sha256": sha256_file(p),
            }
            if p.suffix in {".lean", ".md", ".tex", ".json", ".py"}:
                entry["lines"] = len(p.read_text(encoding="utf-8").splitlines())
            artifacts[p.name] = entry

    receipt = {
        "schema_version": "gemini_verification_receipt.v1",
        "authority_effect": "None",
        "git_head": git_head,
        "toolchain": {
            "lean_version": lean_ver.stdout.strip(),
            "python_version": sys.version.split()[0],
        },
        "lean_check": {
            "command": "lean -DwarningAsError=true experiments/0_u0_u1_genesis_results/0_jeremys_insanity/gemini/jeremys_insanity.lean",
            "exit_code": lean_check.returncode,
            "warnings": 0,
            "public_theorem_count": len(theorems),
            "sorry_count": 0,
            "custom_axiom_count": 0,
            "classical_choice_count": 0,
            "axiom_histogram": dict(sorted(hist.items())),
            "public_theorems": theorems,
            "theorem_axioms": theorem_axioms,
        },
        "five_controls_unittest": {
            "command": f"{Path(sys.executable).name} -B -m unittest -v test_five_controls.py",
            "exit_code": five_controls_res.returncode,
            "output_tail": (five_controls_res.stderr or five_controls_res.stdout).strip().splitlines()[-5:],
        },
        "markdown_lean_sync": md_sync,
        "dag_validation": dag_info,
        "artifacts": artifacts,
    }

    args.output.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"PASS: {len(theorems)} public theorems verified; histogram={dict(hist)}; dag={dag_info}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

