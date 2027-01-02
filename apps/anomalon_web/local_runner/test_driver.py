"""Offline checks for the local WF3 adapter; no provider is contacted."""
import importlib.util
import json
import sys
import tempfile
import types
import unittest
from pathlib import Path
from unittest.mock import patch

_REPO_ROOT = Path(__file__).resolve().parents[3]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from omega_engine_pfp.infrastructure.adapters import pfp_campaign as _canonical_pfp_campaign  # noqa: E402

PFP = Path.home() / "source/repos/proposal_fidelity_protocol_pfp"
if PFP.is_dir() and str(PFP) not in sys.path:
    sys.path.insert(0, str(PFP))


def _ensure_pfp_modules() -> None:
    try:
        from pfp.workflows.wf0003 import runner as _wf3  # noqa: F401
        from pfp.infrastructure import workflow_accounting as _wa  # noqa: F401
        from pfp.infrastructure.adapters import pfp_campaign as _pc  # noqa: F401
        return
    except ModuleNotFoundError:
        pass

    pfp_mod = sys.modules.setdefault("pfp", types.ModuleType("pfp"))
    workflows_mod = sys.modules.setdefault("pfp.workflows", types.ModuleType("pfp.workflows"))
    wf0003_mod = sys.modules.setdefault("pfp.workflows.wf0003", types.ModuleType("pfp.workflows.wf0003"))
    runner_mod = types.ModuleType("pfp.workflows.wf0003.runner")

    runner_mod.RUN_CAP = 4999  # type: ignore[attr-defined]
    runner_mod.MINER_TOKENS = 1000  # type: ignore[attr-defined]
    runner_mod.SOLVER_TOKENS = 1300  # type: ignore[attr-defined]

    def read_json(path):
        return json.loads(Path(path).read_text(encoding="utf-8"))

    def prepare_run(spec, root, budget_microusd=4999, mining_capture=None, remaining_repair_microusd=None):
        root_path = Path(root)
        root_path.mkdir(parents=True, exist_ok=False)
        _canonical_pfp_campaign.write_new(root_path / "task.json", spec)
        _canonical_pfp_campaign.write_new(
            root_path / "plan.json",
            dict(
                workflow_id="WF3",
                version="1.0.0",
                mining_calls=1,
                solver_agents=1,
                main_stages=1,
                maximum_provider_calls=2,
                maximum_new_provider_calls=1 if mining_capture else 2,
                remaining_repair_microusd=remaining_repair_microusd,
                retries=0,
                estimated_run_cap_microusd=budget_microusd,
                miner_max_output_tokens=runner_mod.MINER_TOKENS,  # type: ignore[attr-defined]
                solver_max_output_tokens=runner_mod.SOLVER_TOKENS,  # type: ignore[attr-defined]
                shared_accounting=True,
                authority_effect="None",
            ),
        )

    def run(*_args, **_kwargs):
        raise RuntimeError("offline test stub must be patched")

    runner_mod.read_json = read_json  # type: ignore[attr-defined]
    runner_mod.prepare_run = prepare_run  # type: ignore[attr-defined]
    runner_mod.run = run  # type: ignore[attr-defined]

    infra_mod = sys.modules.setdefault("pfp.infrastructure", types.ModuleType("pfp.infrastructure"))
    adapters_mod = sys.modules.setdefault("pfp.infrastructure.adapters", types.ModuleType("pfp.infrastructure.adapters"))
    accounting_mod = types.ModuleType("pfp.infrastructure.workflow_accounting")

    def create_accounted_openrouter_gateway(*_args, **_kwargs):
        raise RuntimeError("offline test stub must be patched")

    accounting_mod.create_accounted_openrouter_gateway = create_accounted_openrouter_gateway  # type: ignore[attr-defined]

    pfp_mod.workflows = workflows_mod  # type: ignore[attr-defined]
    workflows_mod.wf0003 = wf0003_mod  # type: ignore[attr-defined]
    wf0003_mod.runner = runner_mod  # type: ignore[attr-defined]
    pfp_mod.infrastructure = infra_mod  # type: ignore[attr-defined]
    infra_mod.workflow_accounting = accounting_mod  # type: ignore[attr-defined]
    infra_mod.adapters = adapters_mod  # type: ignore[attr-defined]
    adapters_mod.pfp_campaign = _canonical_pfp_campaign  # type: ignore[attr-defined]

    sys.modules["pfp.workflows.wf0003.runner"] = runner_mod
    sys.modules["pfp.infrastructure.workflow_accounting"] = accounting_mod
    sys.modules["pfp.infrastructure.adapters.pfp_campaign"] = _canonical_pfp_campaign


_ensure_pfp_modules()
from pfp.workflows.wf0003 import runner as wf3  # noqa: E402
from pfp.infrastructure import workflow_accounting  # noqa: E402

driver_spec = importlib.util.spec_from_file_location("local_driver", Path(__file__).with_name("driver.py"))
driver = importlib.util.module_from_spec(driver_spec)
driver_spec.loader.exec_module(driver)


class RunnerTests(unittest.TestCase):
    def test_bound_is_in_plan_and_dispatch_without_fallback(self):
        seed = {"task_id": "bounded-test", "seed_prompt": "Explain probability", "input": {}, "answer_schema": {"type": "object", "properties": {"answer": {"type": "string"}}, "required": ["answer"], "additionalProperties": False}, "checker": "schema_only"}
        calls = []
        test_root = Path(__file__).resolve().parent.parent / "local_data"
        test_root.mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(dir=test_root) as temp:
            root = Path(temp)
            (root / "task.json").write_text(json.dumps(seed), encoding="utf8")
            old = wf3.SOLVER_TOKENS
            def gateway(model, tokens, **options):
                calls.append((model, tokens, options))
                return object()
            def run(task, run_root, model, gateway_factory, budget_microusd):
                wf3.prepare_run(task, run_root, budget_microusd)
                plan = json.loads((run_root / "plan.json").read_text(encoding="utf8"))
                self.assertEqual(plan["solver_max_output_tokens"], 3000)
                self.assertEqual(plan["maximum_new_provider_calls"], 2)
                gateway_factory(run_root, model, wf3.SOLVER_TOKENS)
                return {"status": "PROVIDER_COMPLETED", "failure_class": "TASK_ENVELOPE"}
            try:
                with patch.object(sys, "argv", ["driver", str(root), str(PFP), str(root / "key.env")]), patch.object(wf3, "run", side_effect=run), patch.object(workflow_accounting, "create_accounted_openrouter_gateway", side_effect=gateway):
                    driver.main()
            finally:
                wf3.SOLVER_TOKENS = old
            self.assertEqual(len(calls), 1)
            self.assertEqual(calls[0][1], 3000)
            self.assertEqual(calls[0][2]["max_calls"], 2)
            self.assertEqual(calls[0][2]["max_estimated_cost_microusd"], 4999)
            self.assertEqual(json.loads((root / "wf3-result.json").read_text())["failure_class"], "TASK_ENVELOPE")
            self.assertFalse((root / "wf1").exists())


if __name__ == "__main__":
    unittest.main()
