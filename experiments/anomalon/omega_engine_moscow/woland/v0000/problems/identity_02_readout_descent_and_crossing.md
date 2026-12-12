FAMILY: identity
# Stage 3 Problem 2 (DER-14301 / OWE-29, DER-13002): Heterogeneous carrier-crossing readout transport, quotient descent, and finite orbit-report descent

Freeze this text as `claim_v1` for Stage 3 Problem 2 (`DER-14301`, retiring `heterogeneous_crossing_carrier_terms` on `OWE-29` as `DISCHARGED_BY DER-14301` and bridging `R6` paths to `DER-13002`). No file in `dag/` or `lean4/` is modified by a `swarm3` run.

## Setting and comparison classes

In `DER-130` and `DER-131`, flat families keep a single carrier `X` across objects, leaving heterogeneous crossing carriers (`OWE-29`) as a separate obligation. Meanwhile, `DER-13002` (`OmegaCodex.Reasoning.ReportDescent`) characterizes when an integer readout `a : Fin n -> Int` descends through a report `q : Fin n -> K` (`[DecidableEq K]`) via `Descends q a <-> FibreConstant q a`.

1. **Heterogeneous readout transport along `WPath A B` (`A, B : Pres` with possibly distinct types `A.X`, `B.X`, `A.R`, `B.R`):**
   - Carrier readout pushforward `transportCarrierReadout (K : WPath A B) (a : A.X -> Val) : B.X -> Val := fun y => a (K.car.bwd y)` (and pullback `pullbackCarrierReadout K b := fun x => b (K.car.fwd x)`).
   - Difference-symbol readout pushforward `transportResReadout (K : WPath A B) (f : A.R -> Val) : B.R -> Val := fun s => f (K.res.bwd s)`.
   - Admissible-pair readout pushforward `transportPairReadout (K : WPath A B) (g : NonZeroPair A.obs -> Val) : NonZeroPair B.obs -> Val := fun v => g (K.symm.mapPair v)`.
2. **Orbit reports on finite presentations:** For `P : DiffObs (Fin n) R` and `q : Fin n -> K` (`[DecidableEq K]`), say `IsOrbitReport P q` when `forall x y : Fin n, q x = q y <-> exists G : PresIso P P, G.car.fwd x = y`.

## Claim I2

Establish each part in Lean 4.33.0 core (`#print axioms` within `{propext, Quot.sound}`):
1. **Heterogeneous crossing functoriality and 2-path invariance (`OWE-29`):** Establish identity (`idPath`), composition (`compPath`), two-sided inverse round-trip (`invPath`), and `WPath2`-invariance laws for `transportCarrierReadout`, `transportResReadout`, and `transportPairReadout`, plus an explicit heterogeneous `Bool`-to-`Fin 2` crossing path `boolToFin2Path` transporting carrier readouts and `NonZeroPair` witnesses across distinct types without host type-equality casts.
2. **Presentation-level descent to `PresClass`:** Show that `F : Pres -> Val` factors uniquely through `PresClass` (`exists! Fbar : PresClass -> Val, forall A, Fbar (PresClass.mk A) = F A`) if and only if `F` is invariant along every witnessed 1-path (`forall A B (K : WPath A B), F A = F B`).
3. **Finite self-path invariance iff `ReportDescent.Descends` (`DER-13002` bridge):** For any `P : DiffObs (Fin n) R`, readout `a : Fin n -> Int`, and report `q : Fin n -> K` (`[DecidableEq K]`) satisfying `IsOrbitReport P q`, show that `a` is invariant along all self-paths of `P` (`forall (G : PresIso P P) (x : Fin n), a (G.car.fwd x) = a x`) if and only if `Descends q a` (via `descends_iff_fibre_constant`). Exhibit concrete finite `Fin 2` `xor` witnesses: a constant carrier readout that is `Aut`-invariant and descends through the single-orbit report, and an asymmetric readout (`0` vs `1`) that fails `Aut`-invariance under `negIso` and fails `Descends`.

## Finite census (`checked_*` Rust test)

In the standalone integer-only Rust test file (`checked_*` and `try_from` only, zero floats), enumerate all lawful `DiffObs` presentations on `1 <= n <= 2, 1 <= m <= 2` (`26` presentations including `xor_obs`) and all binary carrier readouts `a : Fin n -> {0, 1}`, compute exact `Aut(P)`-orbit reports, verify 100% agreement between `Aut(P)`-invariance and `FibreConstant` (`DER-13002`), and replay heterogeneous `Bool`-to-`Fin 2` crossing transport.

## Deliverable

One exact finite/core statement and its terms; standalone integer-only `checked_*` Rust test file; standalone core-only Lean 4.33.0 file naming all selected declarations in `lean_theorems`; explicit `OWE-29` discharge note; a `statement500` summary; and one required JSON record block.
