"""AgentShield: Scoped static credential-pattern and dotenv-call auditor.

Enforces the Worktree Configuration & Credential Boundary Invariant from AGENTS.md:
1. Worktrees use only environment values supplied by the launching process or explicit paths.
2. Runners and provider adapters must not search parent checkouts, load .env files implicitly,
   or copy credentials.
3. MCP configurations must never contain hardcoded plaintext API keys.

AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import ast
import json
import re
import sys
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Sequence

AUTHORITY_EFFECT_NONE = "None"

SECRET_PATTERNS = [
    (re.compile(r"\bsk-ant-[a-zA-Z0-9_-]{20,}\b"), "Anthropic API key token detected"),
    (re.compile(r"\bsk-(?!ant-)[a-zA-Z0-9_-]{30,}\b"), "OpenAI / LLM API key token detected"),
    (re.compile(r"\bghp_[a-zA-Z0-9]{36}\b"), "GitHub personal access token detected"),
    (re.compile(r"\bgho_[a-zA-Z0-9]{36}\b"), "GitHub OAuth access token detected"),
    (re.compile(r"\bAIza[0-9A-Za-z-_]{35}\b"), "Google API key token detected"),
    (
        re.compile(r"-----BEGIN (?:RSA |EC )?PRIVATE KEY-----"),
        "Raw private cryptographic key detected",
    ),
]

BANNED_ADAPTER_CALLS = [
    ("load_dotenv", "Own .env loading violates the Credential Boundary Invariant; call credential_source.resolve_credential"),
    ("find_dotenv", "Own .env search violates the Credential Boundary Invariant; call credential_source.resolve_credential"),
]


@dataclass(frozen=True)
class AgentShieldFinding:
    rule_id: str
    target_path: str
    line_number: int
    message: str
    snippet: str
    severity: str = "ERROR"
    authority_effect: str = AUTHORITY_EFFECT_NONE


def audit_mcp_config(config_path: Path) -> list[AgentShieldFinding]:
    """Audit MCP configuration JSON for hardcoded secrets."""
    findings: list[AgentShieldFinding] = []
    if not config_path.is_file():
        return findings

    try:
        content = config_path.read_text(encoding="utf-8")
    except Exception as exc:
        return [
            AgentShieldFinding(
                rule_id="AGSH-MCP-000",
                target_path=str(config_path),
                line_number=1,
                message=f"Could not read config file: {exc}",
                snippet="",
                severity="ERROR",
            )
        ]

    for line_idx, line in enumerate(content.splitlines(), start=1):
        for pattern, desc in SECRET_PATTERNS:
            match = pattern.search(line)
            if match:
                findings.append(
                    AgentShieldFinding(
                        rule_id="AGSH-MCP-001",
                        target_path=str(config_path),
                        line_number=line_idx,
                        message=f"{desc} in MCP configuration.",
                        snippet=f"***SECRET_MASKED*** (length {len(match.group(0))})",
                    )
                )

    return findings


class ProviderAdapterAstAuditor(ast.NodeVisitor):
    def __init__(self, file_path: str, lines: list[str]) -> None:
        self.file_path = file_path
        self.lines = lines
        self.findings: list[AgentShieldFinding] = []

    def visit_Call(self, node: ast.Call) -> None:
        func_name = ""
        if isinstance(node.func, ast.Name):
            func_name = node.func.id
        elif isinstance(node.func, ast.Attribute):
            func_name = node.func.attr

        for banned, desc in BANNED_ADAPTER_CALLS:
            if func_name == banned:
                self.findings.append(
                    AgentShieldFinding(
                        rule_id="AGSH-ADP-001",
                        target_path=self.file_path,
                        line_number=node.lineno,
                        message=desc,
                        snippet="[source omitted to protect credentials]",
                    )
                )

        self.generic_visit(node)


def audit_provider_adapter(path: Path) -> list[AgentShieldFinding]:
    """Audit provider adapter source files against credential discovery invariants."""
    findings: list[AgentShieldFinding] = []
    if not path.is_file() or path.suffix.lower() != ".py":
        return findings

    try:
        content = path.read_text(encoding="utf-8")
    except (OSError, UnicodeError):
        return [
            AgentShieldFinding(
                "AGSH-ADP-000", str(path), 1, "Source unreadable; audit incomplete", ""
            )
        ]

    lines = content.splitlines()

    for line_idx, line in enumerate(lines, start=1):
        for pattern, desc in SECRET_PATTERNS:
            match = pattern.search(line)
            if match:
                findings.append(
                    AgentShieldFinding(
                        rule_id="AGSH-ADP-002",
                        target_path=str(path),
                        line_number=line_idx,
                        message=f"Hardcoded credential in provider adapter: {desc}",
                        snippet=f"***SECRET_MASKED*** (length {len(match.group(0))})",
                    )
                )

    try:
        tree = ast.parse(content, filename=str(path))
        visitor = ProviderAdapterAstAuditor(str(path), lines)
        visitor.visit(tree)
        findings.extend(visitor.findings)
    except SyntaxError as exc:
        findings.append(
            AgentShieldFinding(
                "AGSH-ADP-003",
                str(path),
                exc.lineno or 1,
                "Source syntax invalid; audit incomplete",
                "",
            )
        )

    return findings


def _audit_explicit_targets(
    repo_root: Path,
    target_files: Sequence[str],
    findings: list[AgentShieldFinding],
) -> None:
    for target in target_files:
        path = (repo_root / target).resolve()
        if not path.is_file():
            findings.append(
                AgentShieldFinding(
                    "AGSH-INPUT-000", str(path), 1, "Explicit target unavailable", ""
                )
            )
            continue
        suffix = path.suffix.lower()
        if suffix in (".json", ".yaml", ".yml"):
            findings.extend(audit_mcp_config(path))
        elif suffix == ".py":
            findings.extend(audit_provider_adapter(path))


def _emit_agentshield_text(findings: list[AgentShieldFinding]) -> int:
    if not findings:
        print(
            "AgentShield: no configured patterns found in inspected files; not a security proof."
        )
        print(f"AuthorityEffect: {AUTHORITY_EFFECT_NONE}")
        return 0
    print(f"AgentShield Credential Defense: {len(findings)} violation(s) detected:")
    for finding in findings:
        print(
            f"[{finding.rule_id}] {finding.target_path}:{finding.line_number} [{finding.severity}]"
        )
        print(f"  {finding.message}")
        if finding.snippet:
            print(f"  Snippet: {finding.snippet}")
    print(f"\nAuthorityEffect: {AUTHORITY_EFFECT_NONE}")
    return 1 if any(finding.severity == "ERROR" for finding in findings) else 0


def run_agentshield_audit(
    repo_root: Path,
    target_files: Sequence[str] | None = None,
    json_output: bool = False,
) -> int:
    findings: list[AgentShieldFinding] = []

    mcp_candidates = [
        repo_root / "mcp_config.json",
        repo_root / ".gemini" / "config" / "mcp_config.json",
        repo_root / ".claude" / "mcp.json",
    ]
    for mcp_path in mcp_candidates:
        if mcp_path.exists():
            findings.extend(audit_mcp_config(mcp_path))

    adapters_dir = repo_root / "omega_engine_providers" / "adapters"
    if adapters_dir.is_dir():
        for py_file in adapters_dir.glob("*.py"):
            findings.extend(audit_provider_adapter(py_file))

    if target_files:
        _audit_explicit_targets(repo_root, target_files, findings)

    if json_output:
        report = {
            "authority_effect": AUTHORITY_EFFECT_NONE,
            "total_findings": len(findings),
            "findings": [asdict(f) for f in findings],
        }
        print(json.dumps(report, indent=2))
        return 1 if any(finding.severity == "ERROR" for finding in findings) else 0
    return _emit_agentshield_text(findings)


def main() -> int:
    parser = argparse.ArgumentParser(
        description="AgentShield: Scoped static credential-pattern and dotenv-call auditor."
    )
    parser.add_argument(
        "--root",
        default=".",
        help="Repository root directory (default: current directory).",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Output findings as JSON.",
    )
    parser.add_argument(
        "files",
        nargs="*",
        help="Optional explicit files to audit.",
    )
    args = parser.parse_args()
    return run_agentshield_audit(
        repo_root=Path(args.root).resolve(),
        target_files=args.files,
        json_output=args.json,
    )


if __name__ == "__main__":
    sys.exit(main())
