# Archived Specialized Agents

**Archived:** 2026-01-29
**Sprint:** 052-0 (execution of archival plan)
**Source:** Sprint 052 Retrospective Action #6

---

## Purpose

This directory contains specialized agents archived as part of the ecosystem consolidation. These agents represent niche use cases, duplicates, or functionality that has been superseded by Claude Code skills.

## Archive Contents

| Category | Folder | Count | Description |
|----------|--------|-------|-------------|
| Detection | `detection/` | 18 | Security and threat detection agents |
| Research | `research/` | 6 | Fact-checking and narrative analysis |
| Publishing | `publishing/` | 6 | Content publishing (Hugo, SEO, LaTeX) |
| Career | `career/` | 4 | Career development agents |
| **Total** | | **34** | |

### Detection Agents (18)

Security-focused agents for threat analysis and vulnerability assessment:
- sec-analyst, sec-auditor, sec-awareness, sec-compliance
- sec-consultant, sec-director, sec-engineer, sec-forensics
- sec-incident, sec-operations, sec-pentest, sec-policy
- threat-assessment, threat-intelligence, threat-modeling, threat-research
- vulnerability-audit, vulnerability-management

### Research Agents (6)

Fact-checking and narrative analysis agents:
- fact-check, fact-checking, fact-checking-team
- narrative-team, narrative-trace, democracy-team

### Publishing Agents (6)

Content creation and optimization agents:
- hugo-publish, hugo-publisher
- seo-optimize, seo-specialist
- latex-validate, latex-validator

### Career Agents (4)

Career development and job search agents:
- career-epistemics, career-team
- job-fit-analysis, job-search

## Policy

- **Do not invoke** archived agents in workflows
- **Do not maintain** archived agents (bug fixes, updates)
- **Reference only** for historical context or recovery
- **Migration path:** If functionality is needed, create a Claude Code skill

## Recovery

To recover an archived agent:
1. Copy from archive to `.anomalon/agents/`
2. Update any MCP handler references
3. Document reason for recovery
4. Consider if it should become a Claude Code skill instead

---

*Archived as part of Sprint 052 ecosystem consolidation.*
*— Blackrod*
