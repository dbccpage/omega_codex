# Sprint 132: Headless Tiered Migration Infrastructure

**Objective:** Migrate 'langwire' DDL from T-SQL to Postgres using Headless Execution and Tiered Inference (Minimizing Tier 3 cost).

---

## I. Updated Agent Frontmatter (Anthropic 2026 Standards)
All Anomalon agents should now use **Adaptive Thinking** instead of token budgets.

```yaml
model_config:
  model: "claude-3-opus-20260229"
  thinking:
    type: "adaptive"
    effort: "high"
  capabilities:
    agent_teaming: true