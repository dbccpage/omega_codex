# DER-16201: Initial declaration under finite run-prefix inclusion

- **Statement** At both plain genesis readings the E1/HALT declaration is initial in the run-prefix preorder on all 144 declarations for each supplied stake and responder host. The Rust census finds `minEngineE1` among those 144, with continuation neither growth nor switch, and for both separated bits demand at genesis mode false fails, so the only prefix is the empty trace and reflexivity is the identity on those 144; that census does not list every host's event traces and does not check `simulation_trans` on every triple.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** OWE-24 is the historical obligation discharged on its stated terms by the Lean module. This note records the finite census. It does not replace `simulation_refl`, `simulation_trans`, `e1_quiet`, or `initial_prefix`.
- **Counterexamples / Excluded Scope** countermodel: a continuation of growth, switch, or growth-and-switch. obstructs: reading the empty prefix as the only prefix of every one of the 144. countermodel: genesis mode true with the pair held, on either separated bit. obstructs: `e1_quiet` at a flip other than false. countermodel: any host event other than the empty list, and any triple of declarations. obstructs: reading this census as a list of every host's traces, and as a check of `simulation_trans` on every triple. countermodel: index 144. obstructs: a declaration outside the product enumerated by `stake_menu_transport`.
- **Lean / Rust / Receipt Pointers** [Lean](../../../lean4/WitnessedDifference/EnginePrefixSimulation.lean) · [Rust census](../../../code/rust/math/information_theory/succession/engine_prefix_simulation.rs) · [test target](../../../code/rust/tests/spine/succession.rs) · [receipt](obligation_derivations/evidence/EnginePrefixSimulation.json)

## Census

The declarations are the product already enumerated by `stake_menu_transport`,

\[
9 \times 2 \times 2 \times 4 = 144,
\]

one stake rule, one measure, one validity flag, and one of halt, growth, switch, and growth-and-switch. This note does not build a second list. `minEngineE1` is rule E1, measure false, validity false, and halt. The shared order places it at index \(0\). The scan compares each of the 144 declarations with that record and finds one hit. Index \(144\) is not a declaration.

The E1 label on a pair is Apart when the separated bit is true and Same when it is false. It is never Free. Demand at a mode `flip` also requires the pair to be held, and then asks the separated bit to equal `flip` on Apart and to differ from `flip` on Same. At genesis mode false the two bits give

\[
\begin{align*}
\mathrm{separated}=\bot &\Rightarrow \mathrm{Same},\ \bot \ne \bot \text{ fails},\\
\mathrm{separated}=\top &\Rightarrow \mathrm{Apart},\ \top = \bot \text{ fails}.
\end{align*}
\]

The failure does not use the held-pair bit, so both values of that bit fail as well. That is four demand reads, all unsuccessful.

A growth step requires continuation growth or growth-and-switch. A switch step requires continuation switch or growth-and-switch. Halt meets neither disjunction. A response step requires demand. With demand refused and halt in neither continuation class, no step starts from mode false.

A trace is either the empty list or a first step followed by a trace. No first step is available, so the only prefix is the empty trace. The two plain genesis roots are the two bits passed to the host root. The guards do not read that bit. Pairing each root with each separated bit is four rows, and each row refuses a nonempty start. No event of any host is listed: the three step guards are the whole check, and the empty constructor is the one constructor that does not need a step.

Reflexivity on this carrier is the identity record of each declaration. The census compares each of the 144 with that copy. It does not replay a trace, so these rows are not `simulation_refl` for an arbitrary host. Transitivity would compose two inclusions. The number of triples scanned is zero, so these rows are not `simulation_trans`.

The four continuation rows, not traces, are halt neither, growth only growth, switch only switch, and growth-and-switch both. They locate halt. They do not run the other 143 declarations.

Mode true is outside `e1_quiet`. With the pair held, E1 demand holds for both separated bits; with the pair not held, it still fails. Those four reads are a fence, not a row of the empty-prefix count.

The receipt `EnginePrefixSimulation.json` records Lean 4.33.0 and allows `propext` and `Quot.sound`. It lists `propext` on `simulation_refl`, `simulation_trans`, `e1_quiet`, and `initial_prefix`. This note does not add a theorem. Initiality for every supplied host remains the Lean proof.

## Atlas summary

Source: [der_16201_engine_prefix_simulation.md](atlas_summaries/der_16201_engine_prefix_simulation.md).

The Lean module `WitnessedDifference.EnginePrefixSimulation` is unchanged. `simulation_refl` is the identity on finite event traces at each plain genesis reading. `simulation_trans` composes two such inclusions. `e1_quiet` says E1 demand of `minEngineE1` fails at mode false. `initial_prefix` says that declaration lies in the 144 and simulates into every member, because its only trace from either plain genesis root at mode false is the empty list. The Rust census does not list host event traces, and it does not scan triples, so it does not show those two statements as host-wide theorems.

The Rust census is `code/rust/math/information_theory/succession/engine_prefix_simulation.rs`, compiled by the existing test target `code/rust/tests/spine/succession.rs`. It reads the 144 declarations from `stake_menu_transport` and does not build a second engine list.

- Task: place `minEngineE1` in that product and classify its continuation. Comparison class: the 144 declarations and the four continuation modes. Cost: 144 membership comparisons and four continuation rows. The declaration occurs once, at index 0 of that order: rule E1, measure false, validity false, halt. Halt is neither a growth continuation nor a switch continuation. Index 144 is not a row.
- Task: decide E1 demand at genesis mode false. Comparison class: both separated bits, both held-pair bits, and both plain genesis roots. Cost: four demand reads and four root-bit pairings. The label is Same on the false bit and Apart on the true bit, and neither agrees with mode false, so demand fails whether or not the pair is held. No response, growth, or switch step starts. The only prefix on those four pairings is the empty trace. The guards do not read the root.
- Task: read reflexivity as identity on the same 144. Comparison class: those declarations. Cost: 144 identity comparisons. Zero triples are scanned, and zero host traces are listed. Mode true, with the pair held, is not a row: demand holds on both separated bits there.

The dossier is `dag/derivations/08_spine/der_16201_engine_prefix_simulation.md`. The Lean receipt is `dag/derivations/08_spine/obligation_derivations/evidence/EnginePrefixSimulation.json`. Initiality for every supplied host, and transitivity on every triple, remain the Lean proofs.
