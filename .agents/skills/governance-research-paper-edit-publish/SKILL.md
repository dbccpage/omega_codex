---
name: governance-research-paper-edit-publish
description: "Create, rebuild, verify, or prepare a research paper for author sign-off in Omega Codex."
status: canonical
operad_source_colours: ["Paper"]
operad_target_colour: "Receipt"
operad_arity: 1
operad_residual: "unknown"
families: [coda-papers, research-governance, techne]
---

# Research paper authoring

Use the [research paper operations guide](../../../operations/omega_codex_research_papers/README.md) for setup. Choose a new or empty package directory for scaffold and an existing package for align. Work from the repository root.

```powershell
py -3.12 -m operations.omega_codex_research_papers edition scaffold --dest "paper directory" --slug example --title "Example"
py -3.12 -m operations.omega_codex_research_papers edition align --paper-path "paper directory"
py -3.12 -m operations.omega_codex_research_papers preflight --paper-path "paper directory"
```

The recovered template is in [paper_template](../../../omega_engine_applications/omega_codex_apps/codex_papers/kits/paper_template/README.md). Use [the layout reference](references/paper_template_layout.md) to review generated files. Align adds missing assets and preserves authored files.

After editing the manuscript, follow the [rebuild and review procedure](../../../omega_engine_applications/omega_codex_apps/codex_papers/README.md#rebuild-and-review). Use the `edition rebuild`, `edition verify`, and `edition republication-gate` commands for local checks. Use `edition publish` to prepare a local author-signoff receipt. The [Woland command](../../../omega_engine_applications/omega_codex_apps/codex_papers/README.md#woland-paper-review) uses a configured Anomalon runtime.
