--- yaml
title: security_checklist
file_name: security_checklist.md
file_location: ~/anomalon/anomalon_kernel/domain/skills/_shared/checklists/security_checklist.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# Security Checklist

Shared security checklist for code review and security scanning.

## Quick Security Check

- [ ] No hardcoded secrets or credentials
- [ ] Input validation on user data
- [ ] No SQL injection vulnerabilities
- [ ] No XSS vulnerabilities
- [ ] No command injection vulnerabilities
- [ ] Proper authentication and authorization checks

## OWASP Top 10 (2021)

| # | Category | What to Check |
|---|----------|---------------|
| A01 | **Broken Access Control** | Authorization checks, RBAC, CORS |
| A02 | **Cryptographic Failures** | Encryption, hashing, key management |
| A03 | **Injection** | SQL, NoSQL, OS command, LDAP |
| A04 | **Insecure Design** | Threat modeling, secure patterns |
| A05 | **Security Misconfiguration** | Default credentials, debug mode, headers |
| A06 | **Vulnerable Components** | Dependency audit, CVE checks |
| A07 | **Auth Failures** | Session management, password handling |
| A08 | **Data Integrity Failures** | Deserialization, CI/CD security |
| A09 | **Logging Failures** | Insufficient logging, log injection |
| A10 | **SSRF** | URL validation, network segmentation |

## Severity Classification

| Severity | Action | Timeline |
|----------|--------|----------|
| **CRITICAL** | Immediate fix required | Blocks deploy |
| **HIGH** | Must fix | Before next release |
| **MEDIUM** | Should fix | Near term |
| **LOW** | Track | Future fix |

## Reporting Format

When reporting security findings:

```markdown
## [SEVERITY] Finding Title

**Location**: `file.py:123`
**CWE**: CWE-XXX (if applicable)

**Description**: What the vulnerability is

**Impact**: What could happen if exploited

**Remediation**: How to fix it
```

## References

- [OWASP Top 10](https://owasp.org/www-project-top-ten/)
- [CWE Top 25](https://cwe.mitre.org/top25/)
- [OWASP Cheat Sheet Series](https://cheatsheetseries.owasp.org/)
