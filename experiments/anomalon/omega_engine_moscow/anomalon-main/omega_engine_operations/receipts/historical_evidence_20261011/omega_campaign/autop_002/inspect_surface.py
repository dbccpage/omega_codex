"""Read-only AutoP observations; not skill admission or runtime verification."""

from __future__ import annotations

from collections import Counter
import json
from pathlib import Path
import re
import runpy
import sys

from omega_engine_operations.use_cases.packaging.agent_skill_manifest_audit import (
    parse_frontmatter,
)


def main() -> None:
    root, canary = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
    names = {
        "truth-bounded-as-unrestricted",
        "truth-model-self-certification",
        "truth-proposal-authority-collapse",
    }
    receipt_paths = list(canary.glob("*.evaluation-receipt.json"))
    assert {p.name.removesuffix(".evaluation-receipt.json") for p in receipt_paths} == names
    cases = []
    for path in sorted(receipt_paths):
        receipt = json.loads(path.read_text(encoding="utf-8"))
        assert receipt["authority_effect"] == "None"
        assert receipt["outcome"] == "COMPUTED_PASS"
        rows = receipt["case_results"]
        assert len(rows) == 2
        assert sorted(row["negative_control"] for row in rows) == [False, True]
        for row in rows:
            assert row["observed_hit"] is (not row["negative_control"])
            assert row["expected_hit"] is row["observed_hit"]
            assert row["passed"] is True
            cases.append(row["case_id"])
    assert len(cases) == len(set(cases)) == 6
    request = json.loads((canary / "admission-request.json").read_text(encoding="utf-8"))
    assert request["human_decision_status"] == "MISSING_HUMAN_DECISION"
    assert request["verified_registry_status"] == "EMPTY"
    family = runpy.run_path(str(root / ".agents/skills/_shared/regen_family_registry.py"))
    families, orphans = family["harvest"]()
    registry = (root / ".agents/skills/_shared/family_registry.md").read_text(encoding="utf-8")
    marker = family["MARKER"]
    generated = registry.split(marker, 1)[0] + marker + "\n"
    assert generated == family["render"](families, orphans)
    live = {p.parent.name for p in (root / ".agents/skills").glob("*/SKILL.md")}
    curated = registry.split(marker, 1)[1]
    curated_not_live = sorted(set(re.findall(r"^- ([a-z0-9-]+)$", curated, re.M)) - live)
    agents = []
    for path in sorted((root / ".agents/agents").glob("*.md")):
        header, _ = parse_frontmatter(path.read_text(encoding="utf-8"))
        agents.append({"path": path.relative_to(root).as_posix(),
                       "name": header["name"], "model": header["model"],
                       "authority_effect": header["authority_effect"],
                       "standalone": header["standalone"]})
    roots = (".agents/agents", ".claude/agents", ".codex/agents",
             ".grok/agents", "omega_engine/agents")
    result = {
        "schema": "omega.autop.surface-observation.v1", "authority_effect": "None",
        "canary": {"positive": 3, "negative": 3, "case_ids": sorted(cases),
                   "human_decision": "MISSING_HUMAN_DECISION"},
        "family_registry": {"generated_matches": True, "families": len(families),
                            "orphans": len(orphans), "curated_not_live": curated_not_live},
        "agent_roots": {name: {"exists": (root / name).is_dir(),
                              "definitions": len(list((root / name).glob("*.md")))}
                        for name in roots},
        "models": dict(sorted(Counter(agent["model"] for agent in agents).items())),
        "agents": agents,
        "nonclaims": ["agent usefulness", "model performance", "runtime licensing",
                      "new admission", "formal theorem", "native execution"],
    }
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
