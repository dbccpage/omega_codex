# Cubical Agda Fixed-Target Comparison (`OWE-350` / Stage 3)

Status: **nothing landed** on the Cubical Agda side. Zero `.agda` files were added, and no external Agda, GHC, or Cabal toolchain was downloaded or installed.

## 1. Fixed comparison target

Per `dag/derivations/08_finite_to_continuum/cubical_agda_track.md` and `OWE-350` (`univalent_identity_host_terms`), the fixed comparison target across hosts is:

1. Restate `DiffObs`, `Bij`, and `PresIso` with the same fields as `lean4/WitnessedDifference/FamilyClosureNaturality.lean` (`DER-130`).
2. Establish the groupoid laws on `PresIso` (`DER-700`).
3. State and check untruncated presentation univalence: an explicit two-sided equivalence between identifications of two bundled presentations and `PresIso` records, retaining every automorphism rather than collapsing to `Nonempty (PresIso P Q)`.
4. Exhibit the two distinct self-identifications (`refl` and `negIso`) on the two-element `xor` presentation `xorObs`.

## 2. Local toolchain check

Following repository rules (native Windows workspace, offline verification, zero multi-gigabyte external installs without explicit instruction), `Get-Command agda -ErrorAction SilentlyContinue` was run on the workspace host on 2026-11-18:

- `agda` executable on `PATH`: **not installed** (command returned exit code `1`, no binary present).
- `agda/cubical` library: **not installed**.
- Outcome on Agda artifacts: **nothing landed** (zero `.agda` files in `experiments/cubical_agda/`, so no unchecked source sits in the tree).

## 3. Fixed-target comparison: Lean 4.33.0 core `WPath` vs Cubical Agda path types

| Fixed criterion | Lean 4.33.0 core witnessed identity (`WPath`) | Cubical Agda (`_≡_` with `agda/cubical`) |
|---|---|---|
| Local toolchain status | Installed and pinned (`leanprover/lean4:v4.33.0`, core only) | Not installed (`agda`, GHC, Cabal absent; multi-GB install not approved) |
| `DiffObs`, `Bij`, `PresIso`, groupoid laws | Checked in `FamilyClosureNaturality.lean`, `PresentationIdentity.lean`, and `WitnessedIdentityGroupoid.lean` (`DER-130`, `DER-700`, `DER-14300`) | Nothing landed (`0` checked lines) |
| Untruncated equivalence with `PresIso` | Checked for `WPath A B := PresIso A.obs B.obs` (`wpathUnivalenceBij` in `WitnessedUnivalencePrice.lean`, `DER-14302`) | Would hold for cubical `A ≡ B` via structure identity / `ua`, if a cubical kernel were added |
| Two distinct self-identifications at `xorObs` | Checked (`xorPres_wpath_two_elements`, `negIso_ne_refl`, `not_isSetPres_xorPres`) | Nothing landed locally |
| Host-equality (`Eq`) behavior | Lean `Eq` is proof-irrelevant (`UIP`), so `bundledOfEq : (A = B) -> WPath A B` is surjective at `A = A` iff `IsSetPres A` (`hostEqUnivalentAt_self_iff_isSetPres`, `DER-14302`) | Cubical path equality `_≡_` omits `UIP` and internalizes `ua` via interval `I` and `hcomp`/`Glue` |
| Trusted kernels and host terms needed | `1` kernel (`S0_lean_core_host`), **`0` extra host terms** for `WPath` univalence | `2` kernels (`S0_lean_core_host` + Cubical Agda), **`+1` host term** (`univalent_identity_host_terms`, `OWE-350`) |
| Build time on this workspace | Checked directly by `lake build` in seconds under `.lean_build.lock` | N/A (not installed; nothing landed) |

## 4. Ledger consequence (`OWE-350` / `DER-14302`)

1. Within `S0_lean_core_host` alone, taking witnessed 1-paths `WPath A B := PresIso A.obs B.obs` and 2-paths `WPath2 K L` (`DER-14300..14302`) provides untruncated groupoid identity, heterogeneous carrier-crossing readout transport, and two-sided `Bij (WPath A B) (PresIso A.obs B.obs)` with **zero additional host terms**.
2. By contrast, `DER-14302` (`WitnessedUnivalencePrice.lean`) shows in Lean 4.33.0 core that Lean's built-in propositional equality `A = B` on `Pres` can surject onto `WPath A A` only when `IsSetPres A` holds (`Aut(A) = {refl}`), failing on `xorObs` and `offImageObs`. Therefore, if a downstream statement specifically requires the host's built-in identity type rather than witnessed `WPath` to carry untruncated `PresIso` automorphisms, a non-UIP univalent host term (`univalent_identity_host_terms`, `OWE-350`) is genuinely **`NEEDED`**.
