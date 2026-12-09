# Majorana Lean 4 Canonical Home

**AuthorityEffect:** None.

All Core Lean 4 (`v4.33.0`, zero Mathlib) and Mathlib (`v4.36.0`) Majorana modules have been consolidated into [fm/lean/Sciences/Physics/Quantum/Majorana/](../../../../fm/lean/Sciences/Physics/Quantum/Majorana/):

- **Lake library (`MajoranaQuantum`, `srcDir = "Sciences/Physics/Quantum"` in `fm/lean/lakefile.toml`):**
  - `Majorana.Core` ([Core.lean](../../../../fm/lean/Sciences/Physics/Quantum/Majorana/Core.lean))
  - `Majorana.GinAndKitaev` ([GinAndKitaev.lean](../../../../fm/lean/Sciences/Physics/Quantum/Majorana/GinAndKitaev.lean))
  - `Majorana.ReadoutControls` ([ReadoutControls.lean](../../../../fm/lean/Sciences/Physics/Quantum/Majorana/ReadoutControls.lean))
  - `Majorana.ReadoutObstructions` ([ReadoutObstructions.lean](../../../../fm/lean/Sciences/Physics/Quantum/Majorana/ReadoutObstructions.lean))
  - `Majorana.TorusDistance` ([TorusDistance.lean](../../../../fm/lean/Sciences/Physics/Quantum/Majorana/TorusDistance.lean))
  - `Majorana.ExactWitnesses` ([ExactWitnesses.lean](../../../../fm/lean/Sciences/Physics/Quantum/Majorana/ExactWitnesses.lean))
- **Mathlib v4.36.0 companion modules:**
  - [EvaluatorControls.lean](../../../../fm/lean/Sciences/Physics/Quantum/Majorana/EvaluatorControls.lean)
  - [TetronHomology.lean](../../../../fm/lean/Sciences/Physics/Quantum/Majorana/TetronHomology.lean)

Verify the Core library from `fm/lean` with:

```powershell
lake build MajoranaQuantum
```

