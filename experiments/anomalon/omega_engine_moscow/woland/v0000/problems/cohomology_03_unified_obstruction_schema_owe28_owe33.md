FAMILY: cohomology
# Stage 5 Problem 3 (DER-14502 / OWE-33, OWE-28): Unified LocalGlobalSystem obstruction schema, closure obstruction equivalence (OWE-33), and exact WLEM price of unrouted holonomy gluing (OWE-28)

Freeze this text as `claim_v1` for Stage 5 Problem 3 (`DER-14502` on `R6`, retiring `obstruction_witness_under_closure_terms` on `OWE-33` as `DISCHARGED_BY DER-14502` and `holonomy_root_choice_terms` on `OWE-28` as `PRICED` by `WLEM` / `DER-14502`). No file in `dag/` or `lean4/` is modified by a `swarm3` run.

## Setting and comparison classes

Across `DER-13004` (`ReportClosure`), `DER-116` / `DER-14501` (`CechContextCohomology`), and `DER-361` (`ComponentHolonomy`), local sections exist at every index while a global section fails precisely when a typed obstruction witness is inhabited. At the same time, Rung `R6` holds two open holonomy/obstruction terms with distinct constructive status: `OWE-33` (`obstruction_witness_under_closure_terms`) asks whether loop-obstruction witness data is invariant under `freeClosure` and sound `relatedClosure`, whereas `OWE-28` (`holonomy_root_choice_terms`) asks whether `LocalLoopPairs D` yields a global natural section without supplied component representatives and routes.

1. **Unified `LocalGlobalSystem` structure:**
   - `Idx : Type`, `LocalSec : Idx -> Type`, `GlobalSec : Type`, `restrict : forall i : Idx, GlobalSec -> LocalSec i`, `ObstructionWitness : Type`, `sound_obstruction : ObstructionWitness -> GlobalExists -> False` (where `LocalFine := forall i, Nonempty (LocalSec i)` and `GlobalExists := Nonempty GlobalSec`), together with constructive completeness packaging `CompleteLocalGlobalSystem` carrying `(ObstructionWitness -> Empty) -> GlobalExists`.
2. **Comparison between routed closure invariance (`OWE-33`) and unrouted gluing (`OWE-28`):**
   - For `D : HFamily` and `E : Equations D` satisfying `RespectsEquations E`, compare loop-obstruction witnesses across `D`, `freeClosure D`, and `relatedClosure D E sound` (`OWE-33`), and compare routed component gluing against unrouted `LocalLoopPairs` gluing on the two-object proposition-indexed family `SignPropFamily p` (`OWE-28`).

## Claim CH3

Establish each part in Lean 4.33.0 core (`#print axioms` within `{propext, Quot.sound}`):
1. **Unified schema and three domain instantiations:** Define `LocalGlobalSystem` and `CompleteLocalGlobalSystem`, derive `no_global_of_obstruction` and `global_iff_obstruction_empty`, and instantiate on all three domains with `LocalFine` and concrete obstructed + unobstructed witnesses:
   - `reasoningClosureInstance F a` (`DER-13004`): global decoders `g : (Fin f -> Fin r) -> Int` with `forall x, a x = g (fun j => F j x)` vs `Same`-identified residue pairs `{ p : Fin n x Fin n // Same F p.1 p.2 /\ a p.1 != a p.2 }`, instantiated on `r12` singletons vs `r12` joint report;
   - `contextualityInstance` (`DER-116`, `DER-14501`): local context-satisfying bit tuples vs global valuations `Fin numVars -> Bool` and coboundary-annihilating parity-functional witnesses (`merminPeresSystemInstance`, `ghzSystemInstance`, `speckerSystemInstance`);
   - `gaugeHolonomyInstance D` (`DER-361`): fiberwise `NonZeroPair (D.obs a)` assignments vs natural sections `{ s : HSec D // HIsNatural D s }` and loop-obstruction witnesses `{ a : D.Obj & { w : Walk D a a // ... } }` (or routed generator mismatch witnesses), instantiated on `xorParallelFamily` / `square2` vs `idFam` / `chain2`.
2. **Constructive discharge of `OWE-33` (`owe33_closure_obstruction_iff`):** Show in `S0_lean_core_host` that fixed-point-free loop witnesses, `LocalLoopPairs`, and global natural sections (`HIsNatural`) are constructively equivalent across `D`, `freeClosure D`, and `relatedClosure D E sound` for every `D : HFamily` and `sound : RespectsEquations E`, retiring `OWE-33` as `DISCHARGED_BY DER-14502`.
3. **Exact `WLEM` price of `OWE-28` (`unrestrictedGluing_on_signFamilies_iff_wlem`):** Define the public two-object family `SignPropFamily (p : Prop) : HFamily` on `Bool` (`boolEqObs` fibers, arrow `false -> true` indexed by `SignWitness p := p (+) not p` carrying `PresIso.refl boolEqObs` on `inl hp` and `negIso` on `inr hnp`), show `signPropFamily_localLoopPairs : forall p : Prop, LocalLoopPairs (SignPropFamily p)`, and establish both directions of:
   `(forall p : Prop, LocalLoopPairs (SignPropFamily p) -> exists s : HSec (SignPropFamily p), HIsNatural (SignPropFamily p) s) <-> (forall p : Prop, not p \/ not (not p))`
   alongside constructive gluing whenever explicit `ComponentRoutes D` are supplied, pricing `OWE-28` (`holonomy_root_choice_terms`) as `PRICED` (`WLEM` / `DER-14502`).

## Finite census (`checked_*` Rust test)

In the standalone integer-only Rust test file (`checked_*` and `try_from` only, zero floats), run one shared finite `LocalGlobalCheck` trait/harness across all three instances (report closure residue pairs on bounded report tables, `Z/2` contextuality covers, and `HFamily` component-routed holonomy vs unrouted 3-valued Heyting truth-table countermodels where `WLEM` fails on the 3-chain `{0 < M < 1}` or 4-element truth lattice while constructive routed gluing holds).

## Deliverable

One exact finite/core statement and its terms; standalone integer-only `checked_*` Rust test file; standalone core-only Lean 4.33.0 file naming all selected declarations in `lean_theorems`; explicit retirement confirmation for `OWE-33` (`DISCHARGED_BY`) and `OWE-28` (`PRICED` at `WLEM`); a `statement500` summary; and one required JSON record block.