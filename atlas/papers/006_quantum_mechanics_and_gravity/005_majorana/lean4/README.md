# Majorana Lean 4 Canonical Home

**AuthorityEffect:** None.

The estate library to edit is [fm/lean/Sciences/Physics/Quantum/Majorana/](../../../../../fm/lean/Sciences/Physics/Quantum/Majorana/) (`MajoranaQuantum`, Lean `v4.33.0`, zero Mathlib in `fm/lean/lakefile.toml`). This directory keeps byte copies of those modules as flat filenames. `MajoranaReadoutObstructions.lean` is the copy of the estate `ReadoutObstructions.lean`. The Mathlib companions `EvaluatorControls.lean`, `TetronHomology.lean`, and `MajoranaCliffordParity.lean` sit here too. Their Lake package remains `mathlib/` on Lean v4.36.0, with `srcDir = ".."`. Edit the estate library, then refresh the copies. From this directory:

```powershell
lake build MajoranaPaper
```

The estate modules are:

- **Lake library (`MajoranaQuantum`, `srcDir = "Sciences/Physics/Quantum"` in `fm/lean/lakefile.toml`):**
  - `Majorana.Core` ([Core.lean](../../../../../fm/lean/Sciences/Physics/Quantum/Majorana/Core.lean))
  - `Majorana.GinAndKitaev` ([GinAndKitaev.lean](../../../../../fm/lean/Sciences/Physics/Quantum/Majorana/GinAndKitaev.lean))
  - `Majorana.ReadoutControls` ([ReadoutControls.lean](../../../../../fm/lean/Sciences/Physics/Quantum/Majorana/ReadoutControls.lean))
  - `Majorana.ReadoutObstructions` ([ReadoutObstructions.lean](../../../../../fm/lean/Sciences/Physics/Quantum/Majorana/ReadoutObstructions.lean))
  - `Majorana.TorusDistance` ([TorusDistance.lean](../../../../../fm/lean/Sciences/Physics/Quantum/Majorana/TorusDistance.lean))
  - `Majorana.ExactWitnesses` ([ExactWitnesses.lean](../../../../../fm/lean/Sciences/Physics/Quantum/Majorana/ExactWitnesses.lean))
- **Mathlib v4.36.0 companion modules:**
  - [EvaluatorControls.lean](../../../../../fm/lean/Sciences/Physics/Quantum/Majorana/EvaluatorControls.lean)
  - [TetronHomology.lean](../../../../../fm/lean/Sciences/Physics/Quantum/Majorana/TetronHomology.lean)

Verify the Core library from `fm/lean` with:

```powershell
lake build MajoranaQuantum
```

The upstream Gaussian library is a third package, [FermionicLean](FermionicLean/README.md). It is Lean `v4.35.0-rc3` with Mathlib `c55e6e786f49471c72fbddbec5415808896aec1e`. It is not a `MajoranaPaper` root, and `MajoranaPaper` does not import it. From `FermionicLean/`:

```powershell
lake build FermionicLean
```

