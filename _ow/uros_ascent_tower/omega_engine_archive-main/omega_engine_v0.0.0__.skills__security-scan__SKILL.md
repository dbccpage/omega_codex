---
name: security-scan
description: Scans code for security vulnerabilities. Use when checking for security issues, before deployment, or when asked about security. Triggers on "security scan", "check security", "vulnerabilities", "OWASP".
---

# Security Scan

Identify potential security vulnerabilities in code.

**Reference:** See [security_checklist.md](../_shared/checklists/security_checklist.md) for the complete OWASP-based checklist.

## Automated Scans

### Python (bandit)
```bash
bandit -r backend/ -f json -o security-report.json
bandit -r backend/ -ll  # Show only medium+ severity
```

### Dependencies (pip-audit)
```bash
pip-audit --fix --dry-run
```

### JavaScript (npm audit)
```bash
npm audit
npm audit fix --dry-run
```

## Manual Checks

### OWASP Top 10

1. **Injection** - Check SQL queries, command execution
2. **Broken Auth** - Session management, password handling
3. **Sensitive Data** - Encryption, logging, storage
4. **XXE** - XML parsing configuration
5. **Broken Access** - Authorization checks
6. **Misconfig** - Default credentials, debug mode
7. **XSS** - Output encoding, CSP headers
8. **Deserialization** - Untrusted data handling
9. **Components** - Known vulnerable dependencies
10. **Logging** - Insufficient logging, log injection

## Reporting

Categorize findings:
- **CRITICAL**: Immediate fix required, blocks deploy
- **HIGH**: Fix before next release
- **MEDIUM**: Fix in near term
- **LOW**: Track for future fix

Include:
- Location (file:line)
- Description of vulnerability
- Remediation steps
- CWE reference if applicable

## Related Skills

| Skill | Relationship |
|-------|--------------|
| lint | Both are pre-merge quality gates |
| code-review | Security issues block review approval |
| run-tests | Both must pass before merge |
| vulnerability-management | Escalate findings for tracking |
| incident-management | Critical findings may trigger incident |

**Family:** code-quality (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: SECURITY_FIRST, EVIDENCE_BASED
