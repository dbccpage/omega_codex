# DER-16118: A deterministic update commuting with all site permutations fixes each anonymous site

- **Statement** On an equality carrier with a third site for each distinct pair, commuting with transpositions forces every deterministic unary update to be the identity. All later observations are constant. Every two-site orbit repeats by the second update.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** DER-56 supplies the OWE-07 reduction priced here. This node records fixedness under the third-site hypothesis, the constant observation, and the `Bool` repetition. It does not discharge OWE-07.
- **Counterexamples / Excluded Scope** countermodel: on a carrier of two sites the transposition commutes with every transposition and sends each site to the other, so the observation that separates them changes at the next step. obstructs: `fixed_of_third_site` and `no_new_observation` without the third-site hypothesis. countermodel: the constant `false` endomap of `Bool` has second iterate equal to the first iterate and is not a transposition-commuting step on two sites. obstructs: reading `bool_escape_ends` as a claim that every `Bool` step commutes with renaming. A supplied allocator, order, or active update stays a term on OWE-07. The census is not a host-wide theorem.
- **Lean / Rust / Receipt Pointers** [Lean](../../../lean4/WitnessedDifference/AnonymousWitnessStep.lean) · [Rust census](../../../code/rust/src/spine/succession/anonymous_witness_step.rs) · [test target](../../../code/rust/tests/spine/succession.rs) · [receipt](evidence/lean_receipts/der_16118.json)

## Census

Let the carrier be `V = {0, …, n − 1}`. For sites `a`, `b`, and `x`,

`swap(a, b, x) = b` when `x = a`, `a` when `x = b`, and `x` otherwise.

`swap_twice` states `swap(a, b, swap(a, b, x)) = x`. The census checks every triple on each carrier of size `0` through `5`. A site outside the carrier is refused. Size `6` and above are not scanned.

A step `s : V → V` commutes with every transposition when `s(swap(a, b, x)) = swap(a, b, s(x))` for every `a`, `b`, and `x`. The third-site hypothesis says that for every `x ≠ y` there is a `z` distinct from both. It holds for the census sizes other than `2`, and it is vacuous at sizes `0` and `1`.

`fixed_of_third_site` states that a commuting step then fixes every site. On each census carrier where the hypothesis holds, the census lists every total step. The identity commutes, and it is the only commuting step. On the two-site carrier the hypothesis fails. The transposition commutes and moves both sites, which is why the census does not claim fixedness there.

`run(s, x, 0) = x` and `run(s, x, k + 1) = s(run(s, x, k))`. `no_new_observation` states `obs(run(s, x, k)) = obs(x)` for every observation `obs`. On the same carriers, every commuting step is the identity, so the run stays at `x` for `k` from `0` through `8`. The census then checks every observation into `{0, 1}` on that run. It does not check an arbitrary codomain, and it does not check every natural length. At size `2` the separating observation of the transposition changes after one step, so the observation law is not claimed there either.

`bool_escape_ends` states that for every `s : Bool → Bool` and every `x : Bool`, `s(s(x)) = x` or `s(s(x)) = s(x)`. The census checks all four endomaps at both points. The negation returns to the start. The constant `false` endomap repeats at the first iterate. That alternative is the whole of the `Bool` result. It is not stated for another carrier.

The Lean file has those four theorems. The receipt `der_16118.json` records Lean 4.33.0, allows `propext` and `Quot.sound`, and lists `propext` on each of the four. This note does not add a theorem, and it does not mark OWE-07 discharged.
