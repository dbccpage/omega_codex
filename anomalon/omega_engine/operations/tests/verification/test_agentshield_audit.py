"""Tests for AgentShield credential and secret defense auditor.

Verifies:
- Detection of raw API keys in MCP configs.
- Permitting env var references in MCP configs.
- Detection of banned load_dotenv() in provider adapters.
- Zero credential boundary violations in omega_engine_providers/adapters/.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
from pathlib import Path

from anomalon.omega_engine.operations.use_cases.verification.agentshield_audit import (
    audit_mcp_config,
    audit_provider_adapter,
    run_agentshield_audit,
)

REPO_ROOT = Path(__file__).resolve().parents[3]


def test_mcp_config_detects_raw_secret(tmp_path: Path):
    config = {
        "mcpServers": {
            "test_server": {
                "command": "node",
                "args": ["server.js"],
                "env": {"API_KEY": "sk-ant-api03-abcdef1234567890abcdef1234567890"},
            }
        }
    }
    p = tmp_path / "mcp_config.json"
    p.write_text(json.dumps(config), encoding="utf-8")
    findings = audit_mcp_config(p)
    assert len(findings) == 1
    assert findings[0].rule_id == "AGSH-MCP-001"
    assert "Anthropic" in findings[0].message


def test_mcp_config_permits_env_variable_references(tmp_path: Path):
    config = {
        "mcpServers": {
            "test_server": {
                "command": "node",
                "args": ["server.js"],
                "env": {"API_KEY": "${ANTHROPIC_API_KEY}"},
            }
        }
    }
    p = tmp_path / "mcp_config.json"
    p.write_text(json.dumps(config), encoding="utf-8")
    findings = audit_mcp_config(p)
    assert len(findings) == 0


def test_provider_adapter_detects_banned_dotenv(tmp_path: Path):
    code = "import os\nfrom dotenv import load_dotenv\nload_dotenv()\nkey = os.environ.get('KEY')\n"
    p = tmp_path / "adapter.py"
    p.write_text(code, encoding="utf-8")
    findings = audit_provider_adapter(p)
    assert any(f.rule_id == "AGSH-ADP-001" for f in findings)


def test_provider_adapter_detects_hardcoded_token(tmp_path: Path):
    code = (
        "class MyAdapter:\n"
        "    def __init__(self):\n"
        "        self.token = 'ghp_1234567890abcdef1234567890abcdef1234'\n"
    )
    p = tmp_path / "adapter.py"
    p.write_text(code, encoding="utf-8")
    findings = audit_provider_adapter(p)
    assert any(f.rule_id == "AGSH-ADP-002" for f in findings)


def test_live_adapters_directory_is_clean():
    rc = run_agentshield_audit(REPO_ROOT)
    assert rc == 0, (
        "Live provider adapters and configs must be completely free of credential violations."
    )


def test_dotenv_finding_never_echoes_credentials(tmp_path, capsys):
    secret = "sk-ant-" + "x" * 35
    target = tmp_path / "adapter.py"
    target.write_text(f"load_dotenv(); token = '{secret}'\n", encoding="utf-8")
    assert run_agentshield_audit(tmp_path, ["adapter.py"], json_output=True) == 1
    assert secret not in capsys.readouterr().out


def test_uninspectable_targets_refuse(tmp_path):
    for data in (b"\xff", b"def broken(\n"):
        target = tmp_path / "broken.py"
        target.write_bytes(data)
        assert run_agentshield_audit(tmp_path, ["broken.py"]) == 1
    assert run_agentshield_audit(tmp_path, ["absent.py"]) == 1
