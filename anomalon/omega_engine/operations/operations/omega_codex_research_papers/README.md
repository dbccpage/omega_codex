# Omega Codex research paper operations

Run from the Omega Codex repository root with Python 3.12.

```powershell
py -3.12 -m anomalon.omega_engine.operations.operations.omega_codex_research_papers edition scaffold --dest "paper directory" --slug example --title "Example"
py -3.12 -m anomalon.omega_engine.operations.operations.omega_codex_research_papers edition align --paper-path "paper directory"
py -3.12 -m anomalon.omega_engine.operations.operations.omega_codex_research_papers preflight --paper-path "paper directory"
```

The operations entry point runs the [existing paper CLI](../../../../../apps/codex_papers/README.md).
The [paper template](../../../../../apps/codex_papers/kits/paper_template/README.md) and
[obstruction kit](../../../../../apps/codex_papers/kits/obstruction_paper_kit/readme.md)
live under `apps/codex_papers/kits`. The preflight command uses the native
engine described in the CLI guide.

The [import manifest](../../../../../apps/codex_papers/ANOMALON_IMPORT.tsv) records
the earlier source import and the recovery of Anomalon's
`omega_engine_atlas/_kits` at commit `2c018380dd75d6e904c8c0f2654b5039ff12cd11`.
The CLI loads its implementation from `apps/codex_papers`.
