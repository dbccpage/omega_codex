from __future__ import annotations

import importlib.util
import json
import sys
import tempfile
import unittest
from pathlib import Path

MODULE_PATH = (
    Path(__file__).resolve().parents[2]
    / "use_cases/packaging/agent_skill_manifest_audit.py"
)
SPEC = importlib.util.spec_from_file_location("agent_skill_manifest_audit_test", MODULE_PATH)
if SPEC is None or SPEC.loader is None:
    raise RuntimeError(f"cannot load {MODULE_PATH}")
AUDIT = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = AUDIT
SPEC.loader.exec_module(AUDIT)
audit_agents = AUDIT.audit_agents
audit_skills = AUDIT.audit_skills
parse_frontmatter = AUDIT.parse_frontmatter
count_errors = AUDIT.errors
REPO_ROOT = Path(__file__).resolve().parents[3]


def _base(tmp_path: Path) -> Path:
    (tmp_path / ".agents/skills").mkdir(parents=True)
    (tmp_path / ".agents/agents").mkdir(parents=True)
    (tmp_path / "anomalon/omega_engine/operads/skill_operad/json").mkdir(parents=True)
    (tmp_path / "anomalon/omega_engine/operads/skill_operad/json/operad_signature.json").write_text(
        json.dumps(
            {
                "colours": {"Code": "", "Audit": ""},
                "operations": [
                    {
                        "skill_id": "review",
                        "source_colours": ["Code"],
                        "target_colour": "Audit",
                    }
                ],
            }
        ),
        encoding="utf-8",
    )
    return tmp_path


class ManifestAuditTests(unittest.TestCase):
    def _role_root(self, root: Path) -> Path:
        root = _base(root)
        registry = root / "anomalon/omega_engine/operads/registry"
        registry.mkdir()
        (registry / "roles.yaml").write_text(
            "schema: omega.registry.roles.v1\nauthority_effect: None\nagents:\n"
            "  reviewer:\n    licence:\n    - Audit\n    - Code\n", encoding="utf-8",
        )
        skill = root / "anomalon/omega_engine/operads/skills/review"
        skill.mkdir(parents=True)
        (skill / "SKILL.md").write_text("---\nname: review\n---\n", encoding="utf-8")
        (root / "anomalon/omega_engine/operads/skill_operad/json/agent_capability_slices.json").write_text(
            json.dumps({"agents": {"reviewer": {
                "sub_operad": ["Audit", "Code"], "licensed_skills": ["review"],
            }}}), encoding="utf-8",
        )
        return root

    def test_role_registry_owns_inventory_without_standalone_agent_files(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            findings, counts = audit_agents(self._role_root(Path(td)))
            self.assertEqual(count_errors(findings), 0)
            self.assertEqual(counts["inventory"], 1)
            self.assertEqual(counts["licensed_edges"], 1)

    def test_role_registry_refuses_missing_extra_and_unlicensed_slices(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = self._role_root(Path(td))
            target = root / "anomalon/omega_engine/operads/skill_operad/json/agent_capability_slices.json"
            for slices, code in [
                ({}, "MISSING_CAPABILITY_SLICE"),
                ({"ghost": {}}, "ORPHAN_SLICE"),
                ({"reviewer": {"sub_operad": ["Audit", "Code"], "licensed_skills": []}},
                 "CAPABILITY_PROJECTION_DRIFT"),
            ]:
                with self.subTest(code=code):
                    target.write_text(json.dumps({"agents": slices}), encoding="utf-8")
                    findings, _ = audit_agents(root)
                    self.assertIn(code, {finding.code for finding in findings})

    def test_role_registry_honours_skill_scope(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = self._role_root(Path(td))
            (root / "anomalon/omega_engine/operads/skills/review/SKILL.md").write_text(
                '---\nname: review\nagent_scope: ["other"]\n---\n', encoding="utf-8",
            )
            findings, _ = audit_agents(root)
            self.assertIn("CAPABILITY_PROJECTION_DRIFT", {finding.code for finding in findings})

    def test_role_registry_refuses_duplicate_roles_and_unknown_colours(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = self._role_root(Path(td))
            registry = root / "anomalon/omega_engine/operads/registry/roles.yaml"
            original = registry.read_text(encoding="utf-8")
            for suffix, code in [
                ("  reviewer:\n    licence:\n    - Code\n", "INVALID_ROLE_REGISTRY"),
                ("    - Unknown\n", "UNKNOWN_COLOUR"),
            ]:
                with self.subTest(code=code):
                    registry.write_text(original + suffix, encoding="utf-8")
                    findings, _ = audit_agents(root)
                    self.assertIn(code, {finding.code for finding in findings})

    def test_canonical_operad_wins_over_host_projection_and_refuses_bad_source(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = _base(Path(td))
            host = root / ".agents/skill_operads"
            host.mkdir(parents=True)
            (host / "operad_signature.json").write_text('{"colours": {"Host": ""}}', encoding="utf-8")
            self.assertEqual(AUDIT.load_operad(root)[0], {"Code", "Audit"})
            (host / "agent_capability_slices.json").write_text('{"agents": {}}', encoding="utf-8")
            self.assertEqual(
                AUDIT._capability_slice_path(root),
                root / "anomalon/omega_engine/operads/skill_operad/json/agent_capability_slices.json",
            )
            canonical = root / "anomalon/omega_engine/operads/skill_operad/json/operad_signature.json"
            canonical.write_text("not json", encoding="utf-8")
            with self.assertRaises(json.JSONDecodeError):
                AUDIT.load_operad(root)

    def test_live_agent_manifest_has_no_errors(self) -> None:
        findings, _counts = audit_agents(REPO_ROOT)
        self.assertEqual(
            count_errors(findings),
            0,
            "\n".join(finding.render() for finding in findings),
        )

    def test_frontmatter_requires_closing_delimiter(self) -> None:
        with self.assertRaisesRegex(ValueError, "closing"):
            parse_frontmatter("---\nname: x\n")

    def test_skill_audit_detects_arity_and_registry_drift(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = _base(Path(td))
            skill = root / ".agents/skills/review"
            skill.mkdir()
            skill.joinpath("SKILL.md").write_text(
                "---\nname: review\ndescription: real review\n"
                "operad_source_colours: []\noperad_target_colour: Code\n"
                "operad_arity: 1\noperad_residual: unknown\n---\n\n## Run\n",
                encoding="utf-8",
            )
            findings, _counts = audit_skills(root)
            codes = {finding.code for finding in findings}
            self.assertIn("ARITY_MISMATCH", codes)
            self.assertIn("REGISTRY_SIGNATURE_DRIFT", codes)

    def test_agent_audit_detects_capability_escape(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = _base(Path(td))
            (root / "anomalon/omega_engine/operads/skill_operad/json/agent_capability_slices.json").write_text(
                json.dumps(
                    {
                        "agents": {
                            "reviewer": {
                                "sub_operad": ["Code"],
                                "licensed_skills": ["review"],
                            }
                        }
                    }
                ),
                encoding="utf-8",
            )
            (root / ".agents/agents/reviewer.md").write_text(
                "---\nname: reviewer\ndescription: reviews code\nmodel: sonnet\n"
                "authority_effect: none\ntools: []\nstandalone: false\n"
                "licensed_skills: [review]\nlicensed_colours: [Code]\n---\n",
                encoding="utf-8",
            )
            findings, _counts = audit_agents(root)
            self.assertTrue(any(finding.code == "CAPABILITY_ESCAPE" for finding in findings))

    def test_agent_audit_ignores_body_license_as_authority(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = _base(Path(td))
            (root / "anomalon/omega_engine/operads/skill_operad/json/agent_capability_slices.json").write_text(
                json.dumps(
                    {
                        "agents": {
                            "reviewer": {
                                "sub_operad": ["Audit", "Code"],
                                "licensed_skills": ["review"],
                            }
                        }
                    }
                ),
                encoding="utf-8",
            )
            (root / ".agents/agents/reviewer.md").write_text(
                "---\nname: reviewer\ndescription: reviews code\nmodel: sonnet\n"
                "authority_effect: none\ntools: []\nstandalone: false\n"
                "licensed_skills: [review]\n"
                "licensed_colours: [Audit, Code]\n---\n\n"
                "licensed_skills = ['ghost']\n",
                encoding="utf-8",
            )

            findings, _counts = audit_agents(root)

            self.assertEqual(count_errors(findings), 0)
            self.assertTrue(
                any(
                    finding.code == "IGNORED_BODY_LICENSE_DECLARATION"
                    for finding in findings
                )
            )
            self.assertFalse(
                any(
                    finding.code == "UNREGISTERED_SKILL"
                    and finding.detail == "ghost"
                    for finding in findings
                )
            )


if __name__ == "__main__":
    unittest.main()
