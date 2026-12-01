# Cubical Agda

[`XorPresentation.agda`](XorPresentation.agda) checks a concrete part of
OWE-350. The Boolean XOR presentation fixes the readout to `Bool`, with
`false` as zero. Negating both carrier inputs leaves the readout unchanged.
Cubical univalence and `ua→2` extend this observation to a path from the
bundled presentation to itself. Transport of `false` along the carrier
projection of that path produces `true`. Transport along reflexivity
produces `false`. The module proves that the two paths are distinct.

[ObserverIdentity.agda](ObserverIdentity.agda) checks the full comparison for presentations with set-valued carrier and readout. Both types may vary. It proves path equivalence to structure-preserving isomorphisms, the groupoid laws, and distinct paths for the XOR automorphisms. The [derivation](../../dag/derivations/08_finite_to_continuum/cubical_agda_track.md) records the formal terms and the remaining R7 question.

## Check

Use [Agda 2.8.0.1](https://github.com/agda/agda/releases/tag/v2.8.0.1)
and [Cubical v0.9](https://github.com/agda/cubical/tree/b150186d2544e7efeddd31e5d14a8b9ecbb100f7).
The Windows check used the matching `zlib1.dll` from Git for Windows
alongside the portable Agda executable.
Register the pinned checkout's `cubical.agda-lib` in the Agda libraries
file and check both modules from the repository root.

```text
agda --no-default-libraries -l cubical-0.9 -i fm/agda fm/agda/XorPresentation.agda
agda --no-default-libraries -l cubical-0.9 -i fm/agda fm/agda/ObserverIdentity.agda
```

Both modules checked with Agda `2.8.0.1-001a4ed` and the pinned Cubical
library. The SHA-256 digests below identify the checked source files.

| Module | Source SHA-256 |
| --- | --- |
| `XorPresentation.agda` | `ac923535023583feabbf68df89a007b5da7786994bb3f748af675534776c601f` |
| `ObserverIdentity.agda` | `72ab1977f5518e4a6281a97c07aee438247ae96adf27ddd0d0e68889d13cc87d` |

The native Windows check of `XorPresentation.agda` used `--safe --cubical --guardedness`. The library supplies `ua`
through Cubical Glue, `uaβ` for transport, and `ua→2` for the dependent path
of the binary readout function.

## Earlier fixed-target comparison

The following record describes the comparison before the XOR proof above was added.

Status: **nothing landed** on the Cubical Agda side. Zero `.agda` files were added, and no external Agda, GHC, or Cabal toolchain was downloaded or installed.

### 1. Fixed comparison target

Per `dag/derivations/08_finite_to_continuum/cubical_agda_track.md` and `OWE-350` (`univalent_identity_host_terms`), the fixed comparison target across hosts is:

1. Restate `DiffObs`, `Bij`, and `PresIso` with the same fields as `lean4/WitnessedDifference/FamilyClosureNaturality.lean` (`DER-130`).
2. Establish the groupoid laws on `PresIso` (`DER-700`).
3. State and check untruncated presentation univalence: an explicit two-sided equivalence between identifications of two bundled presentations and `PresIso` records, retaining every automorphism rather than collapsing to `Nonempty (PresIso P Q)`.
4. Exhibit the two distinct self-identifications (`refl` and `negIso`) on the two-element `xor` presentation `xorObs`.

### 2. Local toolchain check

Following repository rules (native Windows workspace, offline verification, zero multi-gigabyte external installs without explicit instruction), `Get-Command agda -ErrorAction SilentlyContinue` was run on the workspace host on 2026-11-18:

- `agda` executable on `PATH`: **not installed** (command returned exit code `1`, no binary present).
- `agda/cubical` library: **not installed**.
- Outcome on Agda artifacts: **nothing landed** (zero `.agda` files in `experiments/cubical_agda/`, so no unchecked source sits in the tree).

### 3. Fixed-target comparison: Lean 4.33.0 core `WPath` vs Cubical Agda path types

| Fixed criterion | Lean 4.33.0 core witnessed identity (`WPath`) | Cubical Agda (`_≡_` with `agda/cubical`) |
|---|---|---|
| Local toolchain status | Installed and pinned (`leanprover/lean4:v4.33.0`, core only) | Not installed (`agda`, GHC, Cabal absent; multi-GB install not approved) |
| `DiffObs`, `Bij`, `PresIso`, groupoid laws | Checked in `FamilyClosureNaturality.lean`, `PresentationIdentity.lean`, and `WitnessedIdentityGroupoid.lean` (`DER-130`, `DER-700`, `DER-14300`) | Nothing landed (`0` checked lines) |
| Untruncated equivalence with `PresIso` | Checked for `WPath A B := PresIso A.obs B.obs` (`wpathUnivalenceBij` in `WitnessedUnivalencePrice.lean`, `DER-14302`) | Would hold for cubical `A ≡ B` via structure identity / `ua`, if a cubical kernel were added |
| Two distinct self-identifications at `xorObs` | Checked (`xorPres_wpath_two_elements`, `negIso_ne_refl`, `not_isSetPres_xorPres`) | Nothing landed locally |
| Host-equality (`Eq`) behavior | Lean `Eq` is proof-irrelevant (`UIP`), so `bundledOfEq : (A = B) -> WPath A B` is surjective at `A = A` iff `IsSetPres A` (`hostEqUnivalentAt_self_iff_isSetPres`, `DER-14302`) | Cubical path equality `_≡_` omits `UIP` and internalizes `ua` via interval `I` and `hcomp`/`Glue` |
| Trusted kernels and host terms needed | `1` kernel (`S0_lean_core_host`), **`0` extra host terms** for `WPath` univalence | `2` kernels (`S0_lean_core_host` + Cubical Agda), **`+1` host term** (`univalent_identity_host_terms`, `OWE-350`) |
| Build time on this workspace | Checked directly by `lake build` in seconds under `.lean_build.lock` | N/A (not installed; nothing landed) |

### 4. Ledger consequence (`OWE-350` / `DER-14302`)

1. Within `S0_lean_core_host` alone, taking witnessed 1-paths `WPath A B := PresIso A.obs B.obs` and 2-paths `WPath2 K L` (`DER-14300..14302`) provides untruncated groupoid identity, heterogeneous carrier-crossing readout transport, and two-sided `Bij (WPath A B) (PresIso A.obs B.obs)` with **zero additional host terms**.
2. By contrast, `DER-14302` (`WitnessedUnivalencePrice.lean`) shows in Lean 4.33.0 core that Lean's built-in propositional equality `A = B` on `Pres` can surject onto `WPath A A` only when `IsSetPres A` holds (`Aut(A) = {refl}`), failing on `xorObs` and `offImageObs`. Therefore, if a downstream statement specifically requires the host's built-in identity type rather than witnessed `WPath` to carry untruncated `PresIso` automorphisms, a non-UIP univalent host term (`univalent_identity_host_terms`, `OWE-350`) is genuinely **`NEEDED`**.
