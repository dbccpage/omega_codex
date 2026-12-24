---
title:  prompt_sweeper_system
file_name:  prompt_sweeper_system.mdprompt_sweeper_system.md
file_location: ~/anomalon/anomalon_kernel/.prompts/
status: Goo
invariance_level: Tier 0
---

# Prompt Sweeper

## Prompt Sweeper Implementation

  New Invariants (Ω017-Ω022):
  ┌──────┬────────────────────┬──────────────────────────────────────────────┐
  │ Rule │        Name        │                   Purpose                    │
  ├──────┼────────────────────┼──────────────────────────────────────────────┤
  │ Ω017 │ Prompt Frontmatter │ Required fields: title, status, tier         │
  ├──────┼────────────────────┼──────────────────────────────────────────────┤
  │ Ω018 │ Prompt Naming      │ Lowercase, underscores, valid patterns       │
  ├──────┼────────────────────┼──────────────────────────────────────────────┤
  │ Ω019 │ Prompt Entropy     │ Flag high entropy (>0.7) for restructuring   │
  ├──────┼────────────────────┼──────────────────────────────────────────────┤
  │ Ω020 │ Prompt Status      │ Valid values: Goo, Liquid, Crystal, 666      │
  ├──────┼────────────────────┼──────────────────────────────────────────────┤
  │ Ω021 │ Prompt Length      │ 50-5000 words range                          │
  ├──────┼────────────────────┼──────────────────────────────────────────────┤
  │ Ω022 │ Prompt Morphism    │ Must have clear INPUT/OUTPUT or action verbs │
  └──────┴────────────────────┴──────────────────────────────────────────────┘
  CLI Commands:
  # View prompt status
  python -m anomalon_kernel.application.engines.omega_engine prompts

  # Auto-fix missing frontmatter
  python -m anomalon_kernel.application.engines.omega_engine prompts --fix

  # JSON output
  python -m anomalon_kernel.application.engines.omega_engine prompts --json