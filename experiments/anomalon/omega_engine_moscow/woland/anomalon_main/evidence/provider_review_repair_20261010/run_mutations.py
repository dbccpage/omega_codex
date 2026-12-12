"""Provider review mutation replay driver. Run separately from other tests. Restore original source bytes after every probe."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[3]
prefix = "omega_engine_providers/"
test = prefix + "tests/test_completion_contracts.py::"
mutations = [
    ("remove_allowlist", "use_cases/completion.py", "        self.allowlist.check(provider, model)\n", "        pass\n", "test_allowlist_refuses_even_priced_deployment_before_http"),
    ("estimate_as_liability", "use_cases/completion.py", "            raise BudgetEnforcementUnavailable()", "            liability = quote.cost_microusd", "test_live_unbounded_liability_never_reaches_http"),
    ("unknown_cost_to_zero", "infrastructure/generation_reconciler.py", "            return None\n        try:", "            return 0\n        try:", "test_invalid_cost_is_unresolved_and_never_debited"),
    ("remove_generation_check", "infrastructure/generation_reconciler.py", "(expected_generation_id is None or gen_id == expected_generation_id) and", "True and", "test_zero_cost_is_known_and_wrong_generation_is_unresolved"),
    ("charge_generation_twice", "domain/budget.py", "            if previous is not None:", "            if False and previous is not None:", "test_duplicate_generation_settlement_never_debits_twice"),
    ("coerce_policy_boolean", "domain/model_registry.py", 'open_weights=row["open_weights"],', 'open_weights=bool(row["open_weights"]),', "test_registry_loader_does_not_coerce_policy_boolean"),
    ("retry_terminal_failure", "llm_gateway.py", '        if isinstance(result, Err):\n            raise result.error.cause', '        if isinstance(result, Err):\n            result = self._gateway.complete_result(candidate_req, model=self.cascade_models[1])\n        if isinstance(result, Err):\n            raise result.error.cause', "test_central_facade_never_retries_terminal_programming_or_cancellation"),
]
results = []
for name, relative, before, after, node in mutations:
    path = root / prefix / relative
    original = path.read_bytes()
    source = original.decode("utf-8").replace("\r\n", "\n")
    if source.count(before) != 1:
        raise RuntimeError(f"mutation anchor must match once: {name}")
    try:
        path.write_text(source.replace(before, after), encoding="utf-8", newline="\n")
        with tempfile.TemporaryDirectory(prefix="provider-mutation-") as temp:
            run = subprocess.run([sys.executable, "-B", "-m", "pytest", "-q", "-o", "addopts=", "--import-mode=importlib", "--basetemp", temp, test + node],
                cwd=root, capture_output=True, text=True, timeout=90, env={**os.environ, "PYTHONDONTWRITEBYTECODE": "1"})
        # A collection/import error is not a killed invariant mutation.
        killed = run.returncode == 1 and "FAILED " in run.stdout and "ERROR collecting" not in run.stdout
        results.append({"mutation": name, "test": test + node, "killed": killed,
                        "source_sha256": hashlib.sha256(original).hexdigest(), "exit_code": run.returncode})
        (root / (".provider-mutation-" + name + ".log")).write_text(run.stdout + run.stderr, encoding="utf-8")
        print(name, "KILLED" if killed else "NOT_KILLED", flush=True)
    finally:
        path.write_bytes(original)
    if path.read_bytes() != original:
        raise RuntimeError(f"mutation restore failed: {name}")
(root / ".provider-mutation-results.json").write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
sys.exit(0 if all(row["killed"] for row in results) else 1)
