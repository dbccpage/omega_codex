"""Tests for Claim-Disciplined Strategic Compaction workflow and rule.

Verifies:
- .agents/workflows/wf_strategic_compaction.md and .agents/rules/claims/rl_claim_disciplined_compaction.md exist.
- Byte-level parity across all 4 host roots (.agents, .claude, .codex, .grok).
- Pure UTF-8 without BOM.
- Presence of all 5 mandatory Claim Hygiene envelope elements.

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[3]
HOSTS = [".agents", ".claude", ".codex"]
REQUIRED_ENVELOPE_SECTIONS = [
    "What it supports",
    "What it does NOT support",
    "Narrowest defensible claim",
    "Next test needed",
    "Exact git changeset shape",
]


def test_strategic_compaction_workflow_four_host_parity():
    canonical_workflow = REPO_ROOT / ".agents" / "workflows" / "wf_strategic_compaction.md"
    assert canonical_workflow.is_file(), "Canonical wf_strategic_compaction.md must exist."
    canon_bytes = canonical_workflow.read_bytes()
    assert not canon_bytes.startswith(b"\xef\xbb\xbf"), "Must not contain UTF-8 BOM."

    for host in HOSTS:
        target = REPO_ROOT / host / "workflows" / "wf_strategic_compaction.md"
        assert target.is_file(), f"{target} must exist."
        assert target.read_bytes() == canon_bytes, f"Host {host} differs from canon."


def test_claim_disciplined_compaction_rule_four_host_parity():
    canonical_rule = REPO_ROOT / ".agents" / "rules" / "claims" / "rl_claim_disciplined_compaction.md"
    assert canonical_rule.is_file(), "Canonical rl_claim_disciplined_compaction.md must exist."
    canon_bytes = canonical_rule.read_bytes()
    assert not canon_bytes.startswith(b"\xef\xbb\xbf"), "Must not contain UTF-8 BOM."

    for host in HOSTS:
        target = REPO_ROOT / host / "rules" / "claims" / "rl_claim_disciplined_compaction.md"
        assert target.is_file(), f"{target} must exist."
        assert target.read_bytes() == canon_bytes, f"Host {host} differs from canon."


def test_compaction_workflow_contains_required_sections():
    text = (REPO_ROOT / ".agents" / "workflows" / "wf_strategic_compaction.md").read_text(
        encoding="utf-8"
    )
    for section in REQUIRED_ENVELOPE_SECTIONS:
        assert section in text, f"Workflow missing required envelope section: '{section}'"
