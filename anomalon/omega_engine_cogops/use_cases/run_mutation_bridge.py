"""WP7 runner: mutants of frozen files, suites read as institutions, deterministic JSON.

    python -m omega_engine_cognitive_operations.use_cases.run_mutation_bridge --freeze
    python -m omega_engine_cognitive_operations.use_cases.run_mutation_bridge --run

No model call, no network. `--freeze` writes the manifest of chosen files with SHA-256
digests; `--run` refuses when any digest differs. The report carries no timestamp, no
path outside the repository and no duration, so a rerun on the same tree repeats it
byte for byte unless a run hits the timeout (flagged in the report).
AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

from omega_engine_cognitive_operations.domain.mutation_bridge import (
    MAX_MUTANT_CAP,
    OPERATOR_SET_ID,
    OPERATORS,
    BridgeRefusal,
    Mutant,
    analyse_suite,
    build_mutants,
    probe_agreement,
)
from omega_engine_cognitive_operations.infrastructure.wdp_mutation_suite_adapter import NativeSuiteKernel

REPO_ROOT = Path(__file__).resolve().parents[2]
DOC_DIR = Path("omega_engine_cognitive_operations/documentation/mutation_bridge")
MANIFEST_PATH = DOC_DIR / "frozen_files_manifest.json"
REPORT_PATH = DOC_DIR / "mutation_bridge_report.json"
SCHEMA_MANIFEST = "mutation-bridge-manifest/v1"
SCHEMA_REPORT = "mutation-bridge-report/v1"
SELECTION_ROOT = "omega_engine_governance"
FILE_COUNT = 20
MIN_LINES, MAX_LINES = 80, 250
DEFAULT_CAP = 12
DEFAULT_TIMEOUT = 240
MARK = "@@MUTATION_WORKER_JSON@@"
SKIP_DIRS = {"__pycache__", ".git", "node_modules", "target", "venv", ".venv"}


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _walk_py(root: Path) -> list[Path]:
    found: list[Path] = []
    for base, dirs, files in os.walk(root):
        dirs[:] = sorted(d for d in dirs if d not in SKIP_DIRS)
        found.extend(Path(base) / f for f in sorted(files) if f.endswith(".py"))
    return found


def select_files(repo: Path) -> list[dict[str, Any]]:
    """Frozen-file rule. Source files under SELECTION_ROOT (outside any `tests` directory,
    not `__init__.py`) of 80..250 lines for which exactly one `test_<stem>.py` exists in
    the whole repository; first FILE_COUNT in ascending posix path order."""
    tests: dict[str, list[str]] = {}
    for p in _walk_py(repo):
        if p.name.startswith("test_"):
            tests.setdefault(p.stem[len("test_"):], []).append(p.relative_to(repo).as_posix())
    chosen: list[dict[str, Any]] = []
    cands = sorted(
        p.relative_to(repo).as_posix()
        for p in _walk_py(repo / SELECTION_ROOT)
        if "tests" not in p.relative_to(repo).parts
        and not p.name.startswith("test_")
        and p.name != "__init__.py"
    )
    for rel in cands:
        path = repo / rel
        lines = len(path.read_text(encoding="utf-8").splitlines())
        stem = Path(rel).stem
        if not (MIN_LINES <= lines <= MAX_LINES) or len(tests.get(stem, [])) != 1:
            continue
        test_rel = tests[stem][0]
        chosen.append(
            {
                "path": rel,
                "module": rel[: -len(".py")].replace("/", "."),
                "lines": lines,
                "sha256": sha256_file(path),
                "test_path": test_rel,
                "test_sha256": sha256_file(repo / test_rel),
            }
        )
        if len(chosen) == FILE_COUNT:
            break
    return chosen


def freeze(repo: Path) -> dict[str, Any]:
    files = select_files(repo)
    if len(files) != FILE_COUNT:
        raise BridgeRefusal("SELECTION_SHORT", f"{len(files)} files found, {FILE_COUNT} required")
    return {
        "schema": SCHEMA_MANIFEST,
        "authority_effect": "None",
        "chosen_by": (
            "Not frozen elsewhere when WP7 ran: plan section 5 names 10 Rust and 10 Python "
            "files by a path rule but records no list. These 20 Python files were chosen by "
            "the rule below, by the WP7 worker, and are frozen here by digest."
        ),
        "selection_rule": (
            f"Python sources under {SELECTION_ROOT}/, outside any tests directory, not "
            f"__init__.py, {MIN_LINES}..{MAX_LINES} lines, with exactly one test_<stem>.py in "
            f"the repository; first {FILE_COUNT} in ascending posix path order."
        ),
        "operator_set": {"id": OPERATOR_SET_ID, "operators": list(OPERATORS)},
        "mutant_cap_per_file": DEFAULT_CAP,
        "mutant_selection": "all sites sorted by (line, col, operator, ordinal); if more than the cap, indices i*N//cap for i in 0..cap-1",
        "test_price": 1,
        "files": files,
    }


def write_json(path: Path, data: object) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    text = json.dumps(data, indent=2, sort_keys=True, ensure_ascii=True) + "\n"
    path.write_bytes(text.encode("ascii"))


def verify_manifest(repo: Path, manifest: dict[str, Any]) -> None:
    if manifest.get("schema") != SCHEMA_MANIFEST:
        raise BridgeRefusal("MANIFEST_SCHEMA", str(manifest.get("schema")))
    for entry in manifest["files"]:
        for key, digest in (("path", "sha256"), ("test_path", "test_sha256")):
            actual = sha256_file(repo / entry[key])
            if actual != entry[digest]:
                raise BridgeRefusal("DIGEST_MISMATCH", f"{entry[key]} differs from the frozen digest")


def run_worker(
    repo: Path, entry: dict[str, Any], mutant_source: Path | None, timeout: int
) -> dict[str, Any]:
    cmd = [
        sys.executable, "-m", "omega_engine_cognitive_operations.use_cases.mutation_test_worker",
        "--module", entry["module"], "--origin", str(repo / entry["path"]),
    ]
    if mutant_source is not None:
        cmd += ["--mutant-source", str(mutant_source)]
    cmd.append(entry["test_path"])
    env = dict(
        os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONHASHSEED="0", PYTHONPATH=os.pathsep.join([str(repo), str(REPO_ROOT)])
    )
    try:
        done = subprocess.run(
            cmd, cwd=repo, env=env, capture_output=True, text=True, timeout=timeout, check=False
        )
    except subprocess.TimeoutExpired:
        return {"status": "timeout", "outcomes": {}, "collection_errors": []}
    if MARK not in done.stdout:
        return {"status": "no_report", "outcomes": {}, "collection_errors": [], "returncode": done.returncode}
    payload = json.loads(done.stdout.split(MARK, 1)[1].strip().splitlines()[0])
    status = "collection_error" if payload["collection_errors"] else "ran"
    return {"status": status, "outcomes": payload["outcomes"], "collection_errors": payload["collection_errors"]}


def analyse_file(
    repo: Path, entry: dict[str, Any], cap: int, price: int, timeout: int, pool: ThreadPoolExecutor,
    scratch: Path,
) -> dict[str, Any]:
    source = (repo / entry["path"]).read_text(encoding="utf-8")
    mutants, n_sites, n_dropped = build_mutants(source, cap)
    base = run_worker(repo, entry, None, timeout)
    record: dict[str, Any] = {
        "path": entry["path"], "sha256": entry["sha256"], "test_path": entry["test_path"],
        "lines": entry["lines"], "operator_sites": n_sites, "mutants_dropped_duplicate_or_uncompilable": n_dropped,
        "baseline_status": base["status"],
    }
    if base["status"] != "ran":
        record["refusal"] = f"BASELINE_{base['status'].upper()}"
        return record
    suite = [t for t, o in base["outcomes"].items() if o == "passed"]
    record["baseline_excluded"] = {t: o for t, o in sorted(base["outcomes"].items()) if o != "passed"}
    files: list[Path] = []
    for m in mutants:
        f = scratch / f"{Path(entry['path']).stem}__m{m.index}.py"
        f.write_text(m.source, encoding="utf-8")
        files.append(f)
    control = scratch / f"{Path(entry['path']).stem}__control.py"
    control.write_text(ast.unparse(ast.parse(source)) + "\n", encoding="utf-8")
    both = list(pool.map(lambda f: run_worker(repo, entry, f, timeout), [control, *files]))
    control_result, results = both[0], both[1:]
    control_ok = control_result["status"] == "ran" and all(
        control_result["outcomes"].get(t) == "passed" for t in suite
    )
    if not control_ok:
        record["refusal"] = "UNPARSE_CONTROL_FAILS"
        return record
    columns = tuple(
        tuple([0] + [0 if r["outcomes"].get(t) == "passed" else 1 for r in results]) for t in suite
    )
    analysis = analyse_suite(
        tuple(suite), columns, tuple(price for _ in suite), len(mutants) + 1, kernel=NativeSuiteKernel()
    )
    test_source = (repo / entry["test_path"]).read_text(encoding="utf-8")
    ast.parse(test_source)
    agreement = probe_agreement(analysis, test_source)
    flags = {i + 1: results[i]["status"] for i in range(len(mutants)) if results[i]["status"] != "ran"}
    record.update(
        {
            "status": "VERIFIED_FINITE",
            "scope": f"exactly the {len(mutants)} listed mutants plus the original; no claim about other mutants",
            "carrier": ["P0"] + [f"M{m.index}" for m in mutants],
            "mutants": [mutant_row(m) for m in mutants],
            "tests": list(suite),
            "kill_matrix": {t: "".join(str(v) for v in col[1:]) for t, col in zip(suite, columns)},
            "class_count": analysis.class_count,
            "killed": [f"M{i}" for i in analysis.killed],
            "redundancy_per_killed_mutant": {f"M{i}": analysis.redundancy_by_mutant[i - 1] for i in analysis.killed},
            "surviving": [mutant_row(mutants[i - 1]) for i in analysis.surviving],
            "mutation_score": str(analysis.mutation_score()),
            "test_ease": {
                "min_cover_cost": analysis.ease_cost,
                "witness_tests": [suite[i] for i in analysis.ease_witness],
                "suite_price": price * len(suite),
                "ratio_cover_over_suite": str(analysis.ease_ratio()),
                "price_per_test": price,
            },
            "unparse_control_all_pass": control_ok,
            "mutant_run_flags": {f"M{i}": s for i, s in sorted(flags.items())},
            "class_count_without_member": {t: v for t, v in zip(suite, analysis.class_count_without)},
            "probe_agreement": agreement,
        }
    )
    return record


def mutant_row(m: Mutant) -> dict[str, Any]:
    return {
        "id": f"M{m.index}", "operator": m.site.operator, "line": m.site.line,
        "col": m.site.col, "change": m.site.detail,
    }


def summarise(records: list[dict[str, Any]]) -> dict[str, Any]:
    ok = [r for r in records if "status" in r]
    dis = [(r["path"], d) for r in ok for d in r["probe_agreement"]["disagreements"]]
    kinds: dict[str, int] = {}
    for _, d in dis:
        kinds[d["kind"]] = kinds.get(d["kind"], 0) + 1
    members = [m for r in ok for m in r["probe_agreement"]["members"]]
    pf = [m["probe_flag"] for m in members]
    cc = [m["constant_on_carrier"] for m in members]
    return {
        "probe_vs_constant_on_carrier": {
            "both": sum(1 for a, b in zip(pf, cc) if a and b),
            "probe_only": sum(1 for a, b in zip(pf, cc) if a and not b),
            "constant_only": sum(1 for a, b in zip(pf, cc) if b and not a),
            "neither": sum(1 for a, b in zip(pf, cc) if not a and not b),
        },
        "files_requested": len(records),
        "files_analysed": len(ok),
        "files_refused": [{"path": r["path"], "refusal": r["refusal"]} for r in records if "refusal" in r],
        "mutants_total": sum(len(r["mutants"]) for r in ok),
        "killed_total": sum(len(r["killed"]) for r in ok),
        "surviving_total": sum(len(r["surviving"]) for r in ok),
        "tests_total": sum(len(r["tests"]) for r in ok),
        "test_ease_cost_total": sum(r["test_ease"]["min_cover_cost"] for r in ok),
        "probe_agrees_on_files": sum(1 for r in ok if r["probe_agreement"]["agree"]),
        "probe_disagreement_members": len(dis),
        "probe_disagreement_kinds": dict(sorted(kinds.items())),
        "probe_flagged_members": sum(r["probe_agreement"]["probe_flagged"] for r in ok),
        "removal_neutral_members": sum(r["probe_agreement"]["removal_neutral"] for r in ok),
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--freeze", action="store_true", help="write the manifest")
    ap.add_argument("--run", action="store_true", help="write the report")
    ap.add_argument("--repo", default=str(REPO_ROOT))
    ap.add_argument("--manifest", default=str(MANIFEST_PATH))
    ap.add_argument("--report", default=str(REPORT_PATH))
    ap.add_argument("--cap", type=int, default=None)
    ap.add_argument("--workers", type=int, default=3)
    ap.add_argument("--timeout", type=int, default=DEFAULT_TIMEOUT)
    ap.add_argument("--only", action="append", default=[], help="restrict to these source paths (development)")
    args = ap.parse_args(argv)
    repo = Path(args.repo)
    manifest_path = Path(args.manifest) if Path(args.manifest).is_absolute() else repo / args.manifest
    report_path = Path(args.report) if Path(args.report).is_absolute() else repo / args.report
    try:
        if args.freeze:
            write_json(manifest_path, freeze(repo))
            return 0
        if not args.run:
            ap.error("choose --freeze or --run")
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        verify_manifest(repo, manifest)
        cap = args.cap if args.cap is not None else manifest["mutant_cap_per_file"]
        if not 1 <= cap <= MAX_MUTANT_CAP:
            raise BridgeRefusal("CAP_OUT_OF_BOUNDS", str(cap))
        entries = [e for e in manifest["files"] if not args.only or e["path"] in args.only]
        with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(max_workers=args.workers) as pool:
            records = [
                analyse_file(repo, e, cap, manifest["test_price"], args.timeout, pool, Path(tmp))
                for e in entries
            ]
    except BridgeRefusal as exc:
        sys.stderr.write(f"REFUSED {exc}\n")
        return 2
    report = {
        "schema": SCHEMA_REPORT,
        "authority_effect": "None",
        "manifest_sha256": hashlib.sha256(manifest_path.read_bytes()).hexdigest(),
        "operator_set": manifest["operator_set"],
        "mutant_cap_per_file": cap,
        "summary": summarise(records),
        "files": records,
    }
    write_json(report_path, report)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
