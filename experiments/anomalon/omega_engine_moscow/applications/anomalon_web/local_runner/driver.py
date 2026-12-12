"""Local two-phase WF3 runner with an explicit solver output budget."""
from __future__ import annotations

import json
import os
import sys
from pathlib import Path


def write(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, sort_keys=True), encoding="utf-8")


def main():
    root, pfp_root, env_file = map(Path, sys.argv[1:4])
    sys.path.insert(0, str(pfp_root))
    os.environ["CORE_CREDENTIAL_DISCOVERY"] = "off"
    os.environ["PFP_REASONING"] = "off"
    from pfp.workflows.wf0003 import runner as wf3
    from pfp.infrastructure.workflow_accounting import create_accounted_openrouter_gateway
    from pfp.infrastructure.adapters.pfp_campaign import canonical, digest

    task = json.loads((root / "task.json").read_text(encoding="utf-8"))
    model = "deepseek/deepseek-v4.1-flash"
    budget = 4999
    # The upstream runner uses this constant in its plan, gateway and dispatch.
    # Keep the original schema and host checker; only increase the local bound
    # to the estimated gateway's supported maximum. The plan records the bound.
    wf3.SOLVER_TOKENS = 3000

    def wf3_gateway(run_root, selected_model, tokens):
        spec = wf3.read_json(run_root / "task.json")
        plan = wf3.read_json(run_root / "plan.json")
        return create_accounted_openrouter_gateway(
            selected_model, tokens, env_file=env_file,
            max_estimated_cost_microusd=budget,
            max_calls=plan["maximum_new_provider_calls"],
            accounting_path=run_root / "accounting.sqlite3",
            run_id="wf0003:" + run_root.name, objective_sha256=digest(canonical(spec)), timeout=120,
        )

    wf3_root = root / "wf3"
    result = wf3.run(task, wf3_root, model, gateway_factory=wf3_gateway, budget_microusd=budget)
    write(root / "wf3-result.json", result)


if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        # No exception text: it could contain a credential or a provider response.
        write(Path(sys.argv[1]) / "driver-error.json", {"status": "INFRASTRUCTURE_ERROR", "failure_class": type(exc).__name__})
        sys.exit(1)
