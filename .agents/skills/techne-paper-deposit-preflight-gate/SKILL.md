---
name: techne-paper-deposit-preflight-gate
description: "Run local paper deposit preflight against the native Anomalon rules engine."
status: canonical
operad_source_colours: ["Paper", "Contract"]
operad_target_colour: "Receipt"
operad_arity: 2
operad_residual: "unknown"
families: [governance, gate, packaging, techne]
---

# Paper deposit preflight

Set `OMEGA_SYMBOL_GAME_HOST` to the absolute path of a trusted prebuilt Anomalon `omega_symbol_game` executable. Run from the Codex root.

```powershell
py -3.12 -m operations.omega_codex_research_papers preflight --paper-path "paper directory"
```

Read the receipt for verifier presence, PDF checks, exactness witness checks, path length, and directory findings. A blocked receipt exits nonzero, including when the engine is unavailable. The receipt records local envelope checks and carries `AuthorityEffect: None`. See [the research paper operations guide](../../../operations/omega_codex_research_papers/README.md) for the native dependency and available commands.
