#!/usr/bin/env python3
"""Ratchet lints for challenge judge packets, provider calls, prompts and run custody.

AuthorityEffect: None. The lints report findings; they establish no standing.

Five static, deterministic checks (standard library only, no imports of the
code they inspect). Each compares its findings with the checked-in baseline of
the violations that existed when the lint was introduced
(``challenge_harness_lints_baseline.json``) and fails only on findings that are
new or more frequent than the baseline records. Finding keys carry no line
numbers, so unrelated edits do not churn the baseline. Burn the baseline down;
do not add to it.

  import_boundary       Nothing under a ``judge_packet/`` directory imports a
                        ``reference_solver`` module or calls ``ref_solve``, and
                        no checker module (``*checker.py``) imports another one.
                        Findings are keyed per imported name; dynamic loading
                        (``importlib.import_module``, ``__import__`` and similar)
                        and non-docstring string literals naming
                        ``reference_solver`` are findings too.
  provider_path         Outside ``omega_engine_woland/infrastructure/providers/`` no code names the
                        raw OpenRouter host, loads a dotenv file, or constructs
                        the OpenRouter backend directly.
  prompt_leak           Prompt builders (build_/format_/make_... *prompt*
                        functions, and assignments to prompt/message variables)
                        do not interpolate a case identifier, serialise a whole
                        case, or read expected*/note/type/answer fields; judge
                        case identifiers carry no verdict words; judge cases do
                        not duplicate participant examples.
  run_roots             Non-test code does not reach an ``_intelligence`` path
                        through ``parents[N]`` or ``.parent.parent`` arithmetic;
                        use ``resolve_intelligence_repo_root()`` instead.
  canonical_json_claim  No unrestricted RFC 8785/JCS conformance claim is admitted.
                        Python identifier tokens, literal module
                        exports and exact bound format labels are not prose
                        claims. Comments, docstrings and other strings retain
                        the existing line-based claim/negation scan; malformed
                        Python and non-Python sources retain the raw scan.

Usage:
    python anomalon/omega_engine/operations/use_cases/cicd/challenge_harness_lints.py \
        --lint import_boundary --repo-root .
    ... --lint all --report            # print every finding, fail on new ones
    ... --lint all --write-baseline    # maintainers only; never used by a gate

Exit status: 0 no new findings, 1 new findings, 2 usage or baseline error.
"""

from __future__ import annotations

import argparse
import json
import sys
import types
from collections import Counter
from collections.abc import Iterable, Mapping
from pathlib import Path

BASELINE_NAME = "challenge_harness_lints_baseline.json"
# Totals at introduction. A baseline may be burned down, never raised above these.
# import_boundary was re-derived once on 2026-09-29 when findings became keyed by
# imported name and dynamic loading became visible: the same tree gave 173
# statement-keyed and 291 name-keyed findings (no dynamic loaders, no string
# mentions). Pinned by test_challenge_harness_lints.py.
# Re-derived once on 2026-09-29 after merging origin/main (d995952f4): packages
# added on main after these lints were written (C060, W14-W17, moved demos)
# brought 6 import-boundary, 8 provider-path, 53 prompt-leak, 6 run-root and 11
# canonical-JSON findings. They are baselined, not fixed; nothing may rise above
# these totals.
INTRODUCTION_CEILINGS: Mapping[str, int] = {
    "import_boundary": 289,
    "provider_path": 65,
    "prompt_leak": 516,
    "run_roots": 9,
    "canonical_json_claim": 771,
}
BASELINE_SCHEMA = "omega.local_ci.challenge_harness_lints_baseline.v1"
DEFAULT_BASELINE = Path(__file__).resolve().with_name(BASELINE_NAME)

if __package__ in (None, ""):
    import challenge_harness_historical as _historical
    import challenge_harness_reviewed as _reviewed
    import challenge_harness_rules as _rules
    from challenge_harness_historical import HistoricalCustodyError, historical_source_paths
    from challenge_harness_reviewed import (
        ReviewedContextError,
        reviewed_context_counts,
        reviewed_quotation_counts,
    )
    from challenge_harness_rules import (
        DYNAMIC_LOADERS,
        LINT_NAMES,
        LINTS,
        VERDICT_TOKENS,
        Finding,
        finding_counts,
        lint_canonical_json_claim,
        lint_import_boundary,
        lint_prompt_leak,
        lint_provider_path,
        lint_run_roots,
        list_repo_files,
    )
else:
    from . import challenge_harness_historical as _historical
    from . import challenge_harness_reviewed as _reviewed
    from . import challenge_harness_rules as _rules
    from .challenge_harness_historical import HistoricalCustodyError, historical_source_paths
    from .challenge_harness_reviewed import (
        ReviewedContextError,
        reviewed_context_counts,
        reviewed_quotation_counts,
    )
    from .challenge_harness_rules import (
        DYNAMIC_LOADERS,
        LINT_NAMES,
        LINTS,
        VERDICT_TOKENS,
        Finding,
        finding_counts,
        lint_canonical_json_claim,
        lint_import_boundary,
        lint_prompt_leak,
        lint_provider_path,
        lint_run_roots,
        list_repo_files,
    )


def _absorb(module: types.ModuleType) -> None:
    """Define body functions on this module so monkeypatches see one namespace."""
    imported = {
        name: value
        for name, value in vars(module).items()
        if not name.startswith("__")
    }
    namespace = globals()
    namespace.update(imported)
    for name, value in imported.items():
        if isinstance(value, types.FunctionType) and value.__module__ == module.__name__:
            rebound = types.FunctionType(
                value.__code__,
                namespace,
                value.__name__,
                value.__defaults__,
                value.__closure__,
            )
            rebound.__kwdefaults__ = value.__kwdefaults__
            rebound.__annotations__ = dict(getattr(value, "__annotations__", {}))
            rebound.__module__ = __name__
            rebound.__qualname__ = value.__qualname__
            namespace[name] = rebound


_absorb(_historical)
_absorb(_reviewed)
_absorb(_rules)


# -------------------------------------------------------------------- baseline


class BaselineError(ValueError):
    """The baseline file is missing, malformed, or not for this lint set."""


def load_baseline(path: Path) -> dict[str, dict[str, int]]:
    try:
        raw = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError) as error:
        raise BaselineError(f"cannot read baseline {path}: {error}") from error
    if not isinstance(raw, dict) or raw.get("schema") != BASELINE_SCHEMA or not isinstance(raw.get("lints"), dict):
        raise BaselineError(f"baseline {path} does not have schema {BASELINE_SCHEMA}")
    lints: dict[str, dict[str, int]] = {}
    for name, table in raw["lints"].items():
        if name not in LINTS or not isinstance(table, dict):
            raise BaselineError(f"baseline {path} has an unknown or malformed lint table {name!r}")
        for key, count in table.items():
            if type(count) is not int or count <= 0:
                raise BaselineError(f"baseline count for {name}:{key} must be a positive int")
        lints[name] = dict(table)
    return lints


def new_findings(current: Mapping[str, int], allowed: Mapping[str, int]) -> dict[str, int]:
    """Findings beyond the baseline: new keys, or more occurrences than recorded."""
    return {key: n - allowed.get(key, 0) for key, n in current.items() if n > allowed.get(key, 0)}


def stale_entries(current: Mapping[str, int], allowed: Mapping[str, int]) -> dict[str, int]:
    """Baseline entries that no longer occur as often (candidates to burn down)."""
    return {key: n - current.get(key, 0) for key, n in allowed.items() if current.get(key, 0) < n}


def run_lints(repo_root: Path, names: Iterable[str]) -> dict[str, list[Finding]]:
    files = list_repo_files(repo_root)
    return {name: LINTS[name](repo_root, files) for name in names}


def write_baseline(path: Path, results: Mapping[str, list[Finding]], existing: Mapping[str, dict[str, int]]) -> None:
    lints = dict(existing)
    for name, findings in results.items():
        lints[name] = finding_counts(findings)
    payload = {
        "_note": (
            "Violations that existed when the challenge harness lints were introduced. "
            "The gates fail only on findings beyond these counts. Burn this list down; "
            "do not add to it."
        ),
        "lints": {name: lints[name] for name in LINT_NAMES if name in lints},
        "schema": BASELINE_SCHEMA,
    }
    path.write_text(json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")


def _lint_names(selected: list[str]) -> list[str]:
    if "all" in selected:
        return list(LINT_NAMES)
    return list(dict.fromkeys(selected))


def _write_requested_baseline(names: list[str], results: dict[str, list[Finding]], baseline_path: Path) -> int:
    over = {
        name: len(results[name])
        for name in names
        if len(results[name]) > INTRODUCTION_CEILINGS[name]
    }
    if over:
        for name, total in over.items():
            print(
                f"challenge_harness_lints: refusing to write a baseline: {name} has {total} findings, "
                f"above its introduction ceiling {INTRODUCTION_CEILINGS[name]}",
                file=sys.stderr,
            )
        return 2
    existing = load_baseline(baseline_path) if baseline_path.is_file() else {}
    write_baseline(baseline_path, results, existing)
    for name in names:
        print(f"{name}: baseline written with {len(results[name])} finding(s)")
    return 0


def _ceiling_block(names: list[str], baseline: Mapping[str, Mapping[str, int]]) -> int | None:
    for name in names:
        total = sum(baseline.get(name, {}).values())
        if total > INTRODUCTION_CEILINGS[name]:
            print(
                f"challenge_harness_lints: baseline for {name} totals {total}, above its introduction ceiling "
                f"{INTRODUCTION_CEILINGS[name]}; a baseline may only be burned down",
                file=sys.stderr,
            )
            return 2
    return None


def _report_one_lint(
    name: str,
    results: Mapping[str, list[Finding]],
    baseline: Mapping[str, Mapping[str, int]],
    report: bool,
    historical_paths: frozenset[str] = frozenset(),
    reviewed_contexts: Mapping[str, Counter] | None = None,
) -> bool:
    current = finding_counts(results[name])
    active = finding_counts(finding for finding in results[name] if finding.path not in historical_paths)
    contexts = (reviewed_contexts or {}).get(name, Counter())
    active = Counter(active) - contexts
    allowed = baseline.get(name, {})
    # Quoted counts cannot turn old baseline allowance into live-claim headroom.
    extra = new_findings(active, Counter(allowed) - contexts)
    historical_count = sum(finding.path in historical_paths for finding in results[name])
    # Keep raw stale counts: historical disposition is not a source repair or
    # a baseline burn-down. run_lints() and --report retain every raw finding.
    stale = stale_entries(current, allowed)
    status = "FAIL" if extra else "PASS"
    print(
        f"{name}: {status} findings={sum(current.values())} baseline={sum(allowed.values())} "
        f"new={sum(extra.values())} burned_down={sum(stale.values())} "
        f"historical_source_bytes_verified={historical_count} "
        f"reviewed_nonexecuting_context={sum(contexts.values())}"
    )
    for key, count in extra.items():
        print(f"  NEW {key} (+{count})")
    if report:
        for key, count in current.items():
            label = "HISTORICAL_SOURCE_BYTES_VERIFIED " if key.split("::", 1)[0] in historical_paths else ""
            if key in contexts:
                label = "REVIEWED_NONEXECUTING_CONTEXT "
                print(f"  {label}{key} x{contexts[key]}")
                if count > contexts[key]:
                    print(f"  ACTIVE_CONTEXT_REMAINDER {key} x{count - contexts[key]}")
            else:
                print(f"  {label}{key} x{count}")
    return bool(extra)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--repo-root", default=".", help="repository root to scan")
    parser.add_argument("--lint", action="append", choices=[*LINT_NAMES, "all"], required=True)
    parser.add_argument("--baseline", default=str(DEFAULT_BASELINE), help="baseline JSON path")
    parser.add_argument("--report", action="store_true", help="print every finding, not only new ones")
    parser.add_argument("--write-baseline", action="store_true", help="rewrite the baseline (maintainers only)")
    args = parser.parse_args(argv)

    names = _lint_names(args.lint)
    repo_root = Path(args.repo_root).resolve()
    if not repo_root.is_dir():
        print(f"challenge_harness_lints: repository root not found: {repo_root}", file=sys.stderr)
        return 2
    baseline_path = Path(args.baseline)
    try:
        historical_paths = historical_source_paths(Path(args.repo_root))
        reviewed_contexts = reviewed_context_counts(Path(args.repo_root), names)
        quote_counts, quote_snapshots = reviewed_quotation_counts(Path(args.repo_root), names)
        results = run_lints(repo_root, names)
        if reviewed_context_counts(Path(args.repo_root), names, results) != reviewed_contexts:
            raise ReviewedContextError("reviewed context set changed during scanning")
        if reviewed_quotation_counts(Path(args.repo_root), names, results) != (quote_counts, quote_snapshots):
            raise ReviewedContextError("quotation document changed during scanning")
        for lint, counts in quote_counts.items():
            overlap = reviewed_contexts.get(lint, Counter()).keys() & counts.keys()
            if overlap:
                raise ReviewedContextError("quotation cannot also receive whole-file context handling")
            reviewed_contexts.setdefault(lint, Counter()).update(counts)
        if any(key.split("::", 1)[0] in historical_paths
               for counts in reviewed_contexts.values() for key in counts):
            raise ReviewedContextError("context cannot also receive historical disposition")
        if historical_source_paths(Path(args.repo_root)) != historical_paths:
            raise HistoricalCustodyError("historical source set changed during scanning")
    except HistoricalCustodyError as error:
        print(f"challenge_harness_lints: HISTORICAL_CUSTODY_REFUSED: {error}", file=sys.stderr)
        return 2
    except ReviewedContextError as error:
        print(f"challenge_harness_lints: REVIEWED_CONTEXT_REFUSED: {error}", file=sys.stderr)
        return 2
    if historical_paths:
        print(
            f"historical_source_bytes: verified_files={len(historical_paths)} "
            "disposition=HISTORICAL_ONLY fresh_execution=NOT_CLAIMED"
        )
    if args.write_baseline:
        return _write_requested_baseline(names, results, baseline_path)
    try:
        baseline = load_baseline(baseline_path)
    except BaselineError as error:
        print(f"challenge_harness_lints: {error}", file=sys.stderr)
        return 2
    blocked = _ceiling_block(names, baseline)
    if blocked is not None:
        return blocked
    failed = False
    for name in names:
        failed = _report_one_lint(name, results, baseline, args.report, historical_paths, reviewed_contexts) or failed
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())


__all__ = [
    "BASELINE_SCHEMA",
    "BaselineError",
    "DYNAMIC_LOADERS",
    "INTRODUCTION_CEILINGS",
    "Finding",
    "LINTS",
    "LINT_NAMES",
    "VERDICT_TOKENS",
    "finding_counts",
    "lint_canonical_json_claim",
    "lint_import_boundary",
    "lint_prompt_leak",
    "lint_provider_path",
    "lint_run_roots",
    "list_repo_files",
    "load_baseline",
    "main",
    "new_findings",
    "run_lints",
    "stale_entries",
]
