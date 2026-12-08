"""Local receipt for GAP-007. Not a gate pass of 19L57G1 (tag sealed-derivation-v1, 3100c4e).

AuthorityEffect: None.

A pass attests that, for the bytes in this directory: the required files are present; every source
identifier in the machine-readable ledger is covered by the consolidation ledger's source ranges;
every evidence name cited by claim_ledger.yaml resolves to a Lean declaration or Python name in this
package; the committed axiom report lists every CompositionalAssurance theorem and names no axiom
outside {propext, Quot.sound}; the package carries its AuthorityEffect and consolidation scope
fences; the pytest suite (including the 200-test adversarial suite under code/tests/adversarial)
passes with the coverage floor over comp_assurance, dashboard_blindness, the perimeter, canonical_json
and the governed_alpha bridge; and `lake build` succeeds without `sorry`.
It is not a proof audit, not publication sign-off, and not a verdict on any claim.

Successor of the PO-002 `verify_deposit.py` (moved here at the GAP-007 merge, custody commit
4435cbc0). The package-level SHA256SUMS and `.zenodo.json` checks were retired with those files:
the program-level `GAP/SHA256SUMS` covers this directory, and the Zenodo metadata is kept only as
provenance in `docs/provenance/PO-002/`.

This consolidation edition intentionally keeps the claim ledger at range granularity. The deferred
per-row expansion and claim_alias_map.yaml are therefore not certified here. Instead, the verifier
checks that each source claim in claim_ledger.yaml appears in an explicit source range in the
consolidation ledger. That check must be replaced by the stronger alias-map bijection only when the
in-place typing pass actually lands.

Usage (from this directory):  python verify.py [--no-lake] [--no-pytest] [--out PATH]
"""

from __future__ import annotations

import argparse
import ast
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
STEM = "fully_governed_and_auditable_agentic_ai_systems"
LEDGER_MD = f"{STEM}_claim_ledger.md"
ALLOWED_AXIOMS = {"propext", "Quot.sound"}
MIN_TESTS = 304

REQUIRED_FILES = [
    f"{STEM}.md",
    LEDGER_MD,
    f"{STEM}_change_log.md",
    "README.md",
    "pyproject.toml",
    "claim_ledger.yaml",
    "verify.py",
    "code/governed_swarm_engine.py",
    "code/canonical_json.py",
    "code/governed_alpha/__init__.py",
    "code/governed_alpha/_alpha.py",
    "code/governed_alpha/pipeline.py",
    "code/governed_alpha/tape.py",
    "code/dda_solver_tool.py",
    "code/async_swarm_runner.py",
    "code/solver_coupled_swarm_runner.py",
    "code/dashboard_blindness.py",
    "code/generate_compositional_assurance_artifacts.py",
    "code/comp_assurance/__init__.py",
    "code/comp_assurance/agent_dojo_ext.py",
    "code/comp_assurance/audit_probes.py",
    "code/comp_assurance/carrier_collision.py",
    "code/comp_assurance/path_kernel.py",
    "code/comp_assurance/uq_bounds.py",
    "code/tests/conftest.py",
    "code/tests/test_governed_swarm_engine.py",
    "code/tests/test_async_swarm_integration.py",
    "code/tests/test_solver_coupling.py",
    "code/tests/test_agent_dojo_ext.py",
    "code/tests/test_audit_probes.py",
    "code/tests/test_carrier_collision.py",
    "code/tests/test_comprehensive_e2e.py",
    "code/tests/test_dashboard_blindness.py",
    "code/tests/test_path_kernel.py",
    "code/tests/test_uq_bounds.py",
    "code/tests/test_governed_alpha_bridge.py",
    "code/tests/test_pr349_review_repairs.py",
    "code/tests/test_promotion_scope.py",
    "code/tests/adversarial/adv_support.py",
    "code/tests/adversarial/test_adv_a_llm_json.py",
    "code/tests/adversarial/test_adv_b_intake_decl.py",
    "code/tests/adversarial/test_adv_c_budget.py",
    "code/tests/adversarial/test_adv_d_tape.py",
    "code/tests/adversarial/test_adv_e_authz.py",
    "code/tests/adversarial/test_adv_f_alpha_engine.py",
    "code/tests/adversarial/test_adv_g_comp_assurance.py",
    "code/tests/adversarial/test_adv_h_solver_e2e.py",
    "docs/adversarial_review/ADVERSARIAL_REVIEW.md",
    "docs/adversarial_review/PAPER_UPDATE_SUGGESTIONS.md",
    "lean4/lakefile.lean",
    "lean4/lean-toolchain",
    "lean4/lake-manifest.json",
    "lean4/GovernedSwarm.lean",
    "lean4/GovernedSwarm/Basic.lean",
    "lean4/CompositionalAssurance/Basic.lean",
    "lean4/CompositionalAssurance/EvaluatedPathKernel.lean",
    "lean4/CompositionalAssurance/CarrierCollision.lean",
    "lean4/CompositionalAssurance/MasterSoundness.lean",
    "lean4/CompositionalAssurance/AgentComposition.lean",
    "lean4/AXIOM_REPORT_CompositionalAssurance.txt",
    "lean4/PROVENANCE_CompositionalAssurance.md",
    "lean4/MANIFEST.md",
    "docs/provenance/PO-002/po002_zenodo_metadata.json",
]

SOURCE_RANGE = re.compile(r"\b([A-Z]+\d*[-A-Z]*?)(\d{2})…(\d{2})\b")
SOURCE_ID = re.compile(r"\b(?:PO\d{3}|G-[A-F]|C|L)\d*(?:-\d+)?\b")


def _read(path: Path) -> str:
    return path.read_text(encoding="utf-8", errors="replace")


def check_required_files(paper_dir) -> bool:
    print("[files] required files")
    base = Path(paper_dir)
    missing = [rel for rel in REQUIRED_FILES if not (base / rel).is_file()]
    for rel in missing:
        print(f"  missing: {rel}")
    print(
        f"  {'PASSED' if not missing else 'FAILED'}: {len(REQUIRED_FILES) - len(missing)}/{len(REQUIRED_FILES)} present"
    )
    return not missing


def _load_yaml(path: Path):
    import yaml  # PyYAML; declared in pyproject test extras

    class UniqueKeyLoader(yaml.SafeLoader):
        def construct_mapping(self, node, deep=False):
            self.flatten_mapping(node)
            result = {}
            for key_node, value_node in node.value:
                key = self.construct_object(key_node, deep=deep)
                if key in result:
                    raise yaml.constructor.ConstructorError(
                        "while constructing a mapping", node.start_mark,
                        f"duplicate key: {key}", key_node.start_mark,
                    )
                result[key] = self.construct_object(value_node, deep=deep)
            return result

    loader = UniqueKeyLoader(_read(path))
    try:
        return loader.get_single_data()
    finally:
        loader.dispose()


def gov_ids_missing_from_ledger(paper_text: str, claim_ids: list[str], required: tuple[str, ...]) -> list[str]:
    """Return missing required IDs; wider paper IDs are outside this check."""
    del paper_text
    return [claim_id for claim_id in required if claim_id not in claim_ids]


def duplicate_claim_ids(path: Path) -> list[str]:
    data = _load_yaml(path)
    if not isinstance(data, dict) or not isinstance(data.get("claims"), list):
        raise ValueError("claims must be a list")
    ids = [claim.get("claim_id") for claim in data["claims"] if isinstance(claim, dict)]
    if len(ids) != len(data["claims"]) or any(not isinstance(cid, str) or not cid for cid in ids):
        raise ValueError("each claim must have a nonempty claim_id")
    return sorted({cid for cid in ids if ids.count(cid) > 1})


def check_gov_rows(paper_dir) -> bool:
    import yaml

    base = Path(paper_dir)
    path = base / "claim_ledger.yaml"
    try:
        data = _load_yaml(path)
        duplicates = duplicate_claim_ids(path)
        claims = data["claims"]
        ids = [claim["claim_id"] for claim in claims]
    except (OSError, ValueError, TypeError, KeyError, yaml.YAMLError) as exc:
        print(f"  FAILED: cannot parse GOV ledger: {exc}")
        return False
    required = tuple(f"GOV-{n:02d}" for n in range(1, 9))
    missing = gov_ids_missing_from_ledger("", ids, required)
    empty = [claim["claim_id"] for claim in claims
             if claim["claim_id"] in required
             and (not isinstance(claim.get("evidence"), list) or not claim["evidence"])]
    if duplicates or missing or empty:
        print(f"  FAILED: duplicate IDs {duplicates}; missing GOV IDs {missing}; no evidence {empty}")
        return False
    print("  PASSED: GOV-01 through GOV-08 have unique rows and evidence")
    return True


def _source_ids_from_ledger(text: str) -> set[str]:
    ids = set(SOURCE_ID.findall(text))
    for prefix, first, last in SOURCE_RANGE.findall(text):
        start, stop = int(first), int(last)
        if stop < start:
            continue
        ids.update(f"{prefix}{value:02d}" for value in range(start, stop + 1))
    return ids


def check_source_id_coverage(paper_dir) -> bool:
    print("[source-ids] machine ledger ids covered by consolidation ranges")
    base = Path(paper_dir)
    ledger, machine = base / LEDGER_MD, base / "claim_ledger.yaml"
    if not ledger.is_file() or not machine.is_file():
        print("  FAILED: consolidation or machine-readable ledger is missing")
        return False
    try:
        claims = (_load_yaml(machine) or {}).get("claims") or []
    except Exception as exc:
        print(f"  FAILED: cannot parse claim_ledger.yaml: {exc}")
        return False
    covered = _source_ids_from_ledger(_read(ledger))
    claim_ids = [str(claim.get("claim_id", "")) for claim in claims]
    missing = sorted({claim_id for claim_id in claim_ids if claim_id not in covered})
    for claim_id in missing:
        print(f"  source id absent from consolidation ledger ranges: {claim_id}")
    ok = bool(claim_ids) and not missing
    print(f"  {'PASSED' if ok else 'FAILED'}: {len(claim_ids)} source ids")
    return ok


def _lean_declarations(base: Path) -> dict[str, set[str]]:
    modules: dict[str, set[str]] = {}
    lean = base / "lean4"
    for path in sorted(lean.rglob("*.lean")):
        if ".lake" in path.parts or path.name == "lakefile.lean":
            continue
        module = ".".join(path.relative_to(lean).with_suffix("").parts)
        names = modules.setdefault(module, set())
        for line in _read(path).splitlines():
            m = re.match(
                r"\s*(?:@\[[^\]]*\]\s*)?(?:theorem|lemma|def|structure|inductive|abbrev)\s+([^\s(:{\[]+)",
                line,
            )
            if m:
                names.add(m.group(1))
    return modules


def _python_names(base: Path) -> tuple[set[str], dict[str, dict[str, set[str]]]]:
    modules: set[str] = set()
    names: dict[str, dict[str, set[str]]] = {}
    code = base / "code"
    for path in sorted(code.rglob("*.py")):
        if "__pycache__" in path.parts or "tests" in path.relative_to(code).parts:
            continue
        parts = list(path.relative_to(code).with_suffix("").parts)
        if parts[-1] == "__init__":
            parts = parts[:-1]
        if not parts:
            continue
        module = ".".join(parts)
        if module in modules:
            raise ValueError(f"duplicate Python module: {module}")
        modules.add(module)
        found = {"functions": set(), "classes": set()}
        tree = ast.parse(_read(path), filename=str(path))

        def collect(nodes):
            for node in nodes:
                if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    found["functions"].add(node.name)
                elif isinstance(node, ast.ClassDef):
                    found["classes"].add(node.name)
                    collect(node.body)

        collect(tree.body)
        names[module] = found
    return modules, names


def check_claim_ledger_yaml(paper_dir) -> bool:
    print("[ledger-yaml] claim_ledger.yaml ids resolve; evidence names resolve")
    base = Path(paper_dir)
    path = base / "claim_ledger.yaml"
    if not path.is_file():
        print("  FAILED: claim_ledger.yaml missing")
        return False
    try:
        data = _load_yaml(path) or {}
    except Exception as exc:
        print(f"  FAILED: cannot parse claim_ledger.yaml: {exc}")
        return False
    known = _source_ids_from_ledger(_read(base / LEDGER_MD))
    try:
        lean_names = _lean_declarations(base)
        modules, py_names = _python_names(base)
    except (OSError, SyntaxError, UnicodeError, ValueError) as exc:
        print(f"  FAILED: cannot index evidence sources: {exc}")
        return False
    ok = True
    claims = data.get("claims") or []
    try:
        duplicates = duplicate_claim_ids(path)
    except (OSError, ValueError, TypeError) as exc:
        print(f"  FAILED: invalid claim IDs: {exc}")
        return False
    if duplicates:
        print(f"  FAILED: duplicate claim IDs: {duplicates}")
        return False
    if not claims:
        print("  FAILED: no claims")
        return False
    for claim in claims:
        cid = str(claim.get("claim_id"))
        if cid not in known:
            print(f"  claim_id {cid} is absent from the consolidation ledger's source ranges")
            ok = False
        evidence = claim.get("evidence") or []
        if not isinstance(evidence, list) or any(not isinstance(ev, dict) for ev in evidence):
            print(f"  {cid}: evidence must be a list of mappings")
            ok = False
            continue
        for ev in evidence:
            kind = ev.get("kind")
            if kind == "lean4":
                decl = str(ev.get("declaration_name", ""))
                mod = str(ev.get("module_path", ""))
                if decl.split(".")[-1] not in lean_names.get(mod, set()):
                    print(f"  {cid}: Lean declaration {decl} not found in module {mod}")
                    ok = False
            elif kind == "python":
                mod = str(ev.get("module_path", ""))
                fn, cls = ev.get("function_name"), ev.get("class_name")
                if mod not in modules:
                    print(f"  {cid}: Python module {mod} not found in code/")
                    ok = False
                kinds = py_names.get(mod, {"functions": set(), "classes": set()})
                if bool(fn) == bool(cls):
                    print(f"  {cid}: Python evidence needs exactly one function or class name")
                    ok = False
                elif fn and (not isinstance(fn, str) or fn not in kinds["functions"]):
                    print(f"  {cid}: Python function {fn} not found in module {mod}")
                    ok = False
                elif cls and (not isinstance(cls, str) or cls not in kinds["classes"]):
                    print(f"  {cid}: Python class {cls} not found in module {mod}")
                    ok = False
            else:
                print(f"  {cid}: unsupported evidence kind {kind}")
                ok = False
    print(f"  {'PASSED' if ok else 'FAILED'}: {len(claims)} claims")
    return ok


def check_axiom_report(paper_dir) -> bool:
    print("[axioms] committed census covers every CompositionalAssurance theorem")
    base = Path(paper_dir)
    report = base / "lean4" / "AXIOM_REPORT_CompositionalAssurance.txt"
    if not report.is_file():
        print("  FAILED: axiom report missing")
        return False
    text = _read(report)
    theorems = []
    ok = True
    sources = sorted((base / "lean4" / "CompositionalAssurance").glob("*.lean"))
    if not sources:
        print("  FAILED: Lean source files missing")
        return False
    for path in sources:
        src = _read(path)
        if re.search(r"\bsorry\b|\badmit\b|^\s*axiom\s", src, re.M):
            print(f"  {path.name}: contains sorry/admit/axiom")
            ok = False
        theorems += re.findall(r"^theorem\s+(\w+)", src, re.M)
    if not theorems:
        print("  FAILED: no theorem declarations found")
        ok = False
    listed = set(re.findall(r"CompositionalAssurance\.(\w+)\s*:", text))
    missing = sorted(set(theorems) - listed)
    if missing:
        print(f"  theorems absent from the report: {missing}")
        ok = False
    used = set()
    for group in re.findall(r"\[([^\]]*)\]", text):
        used.update(a.strip() for a in group.split(",") if a.strip())
    extra = sorted(used - ALLOWED_AXIOMS)
    if extra:
        print(f"  axioms outside {sorted(ALLOWED_AXIOMS)}: {extra}")
        ok = False
    print(
        f"  {'PASSED' if ok else 'FAILED'}: {len(theorems)} theorems, {len(listed & set(theorems))} listed"
    )
    return ok


def check_scope_fences(paper_dir) -> bool:
    print("[scope] AuthorityEffect and consolidation fences")
    base = Path(paper_dir)
    paper = base / f"{STEM}.md"
    if not paper.is_file():
        print("  FAILED: paper missing")
        return False
    required_markers = {
        paper: (
            "AuthorityEffect:** None",
            "Editorial status (consolidation edition",
            "transplant their sources verbatim",
        ),
        base / "README.md": ("AuthorityEffect:** None", "What this package will not do"),
        base / LEDGER_MD: ("AuthorityEffect: None", "range granularity", "Per-row expansion"),
        base / f"{STEM}_change_log.md": ("AuthorityEffect: None",),
    }
    ok = True
    for path, markers in required_markers.items():
        if not path.is_file():
            print(f"  missing: {path.relative_to(base).as_posix()}")
            ok = False
            continue
        text = _read(path)
        for marker in markers:
            if marker not in text:
                print(f"  {path.relative_to(base).as_posix()}: missing {marker!r}")
                ok = False
    print(f"  {'PASSED' if ok else 'FAILED'}")
    return ok


def check_pytest_suite(paper_dir) -> bool:
    print("[pytest] code/tests with coverage floor")
    with tempfile.TemporaryDirectory(prefix="gap007-verify-") as scratch:
        env = {
            **os.environ,
            "PYTHONDONTWRITEBYTECODE": "1",
            "COVERAGE_FILE": str(Path(scratch) / ".coverage"),
        }
        cmd = [
            sys.executable,
            "-m",
            "pytest",
            "-n",
            "8",
            "-q",
            "-p",
            "no:cacheprovider",
            "--basetemp=" + str(Path(scratch) / "pytest"),
            "code/tests",
            "--cov=comp_assurance",
            "--cov=dashboard_blindness",
            "--cov=governed_swarm_engine",
            "--cov=canonical_json",
            "--cov=governed_alpha",
            "--cov-report=term",
            "--cov-fail-under=95",
        ]
        result = subprocess.run(
            cmd,
            cwd=str(paper_dir),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
    out = (result.stdout or "") + (result.stderr or "")
    print(out[-3000:])
    passed = re.search(r"(\d+) passed", out)
    count = int(passed.group(1)) if passed else 0
    ok = result.returncode == 0 and count >= MIN_TESTS
    print(f"  {'PASSED' if ok else 'FAILED'}: {count} passed (floor {MIN_TESTS})")
    return ok


def check_lean_build(paper_dir) -> bool:
    print("[lean] lake build (GovernedSwarm + CompositionalAssurance)")
    try:
        result = subprocess.run(
            ["lake", "build"],
            cwd=str(Path(paper_dir) / "lean4"),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
    except OSError as exc:
        print(f"  FAILED: Lean unavailable: {exc}")
        return False
    out = (result.stdout or "") + (result.stderr or "")
    print(out[-2000:])
    ok = result.returncode == 0 and "sorryAx" not in out and "declaration uses 'sorry'" not in out
    print(f"  {'PASSED' if ok else 'FAILED'}")
    return ok


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="GAP-007 local receipt (AuthorityEffect: None)")
    parser.add_argument(
        "--no-lake", action="store_true", help="skip lake build (reported as not run)"
    )
    parser.add_argument(
        "--no-pytest", action="store_true", help="skip pytest (reported as not run)"
    )
    parser.add_argument("--out", help="write the JSON receipt to this path (default: stdout only)")
    args = parser.parse_args(argv)

    steps = [
        check_required_files,
        check_source_id_coverage,
        check_claim_ledger_yaml,
        check_gov_rows,
        check_axiom_report,
        check_scope_fences,
    ]
    if not args.no_pytest:
        steps.append(check_pytest_suite)
    if not args.no_lake:
        steps.append(check_lean_build)
    results = {step.__name__: step(ROOT) for step in steps}
    skipped = [
        n
        for n, flag in (("check_pytest_suite", args.no_pytest), ("check_lean_build", args.no_lake))
        if flag
    ]
    ok = all(results.values()) and not skipped
    receipt = {
        "authority_effect": "None",
        "package": "GAP-007",
        "interpreter": sys.version.split()[0],
        "results": results,
        "not_run": skipped,
        "ok": ok,
        "note": "local receipt for this directory; not a gate pass of 19L57G1 (tag sealed-derivation-v1, 3100c4e); not a proof audit",
    }
    text = json.dumps(receipt, indent=2, sort_keys=True) + "\n"
    print(text)
    if args.out:
        Path(args.out).write_text(text, encoding="utf-8")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    sys.stderr.reconfigure(encoding="utf-8", errors="replace")
    raise SystemExit(main())
