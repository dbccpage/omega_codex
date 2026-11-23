# DER-16201: Initial declaration under finite run-prefix inclusion

- **Statement** At both plain genesis readings the E1/HALT declaration is initial in the run-prefix preorder on all 144 declarations for each supplied stake and responder host. The Rust census finds `minEngineE1` among those 144, with continuation neither growth nor switch, and for both separated bits demand at genesis mode false fails, so the only prefix is the empty trace and reflexivity is the identity on those 144; that census does not list every host's event traces and does not check `simulation_trans` on every triple.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** OWE-24 is the historical obligation discharged on its stated terms by the Lean module. This note records the finite census. It does not replace `simulation_refl`, `simulation_trans`, `e1_quiet`, or `initial_prefix`.
- **Counterexamples / Excluded Scope** countermodel: a continuation of growth, switch, or growth-and-switch. obstructs: reading the empty prefix as the only prefix of every one of the 144. countermodel: genesis mode true with the pair held, on either separated bit. obstructs: `e1_quiet` at a flip other than false. countermodel: any host event other than the empty list, and any triple of declarations. obstructs: reading this census as a list of every host's traces, and as a check of `simulation_trans` on every triple. countermodel: index 144. obstructs: a declaration outside the product enumerated by `stake_menu_transport`.
- **Lean / Rust / Receipt Pointers** [Lean](../../../lean4/WitnessedDifference/EnginePrefixSimulation.lean) · [Rust census](../../../code/rust/src/spine/succession/engine_prefix_simulation.rs) · [test target](../../../code/rust/tests/spine/succession.rs) · [receipt](obligation_derivations/evidence/EnginePrefixSimulation.json)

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
