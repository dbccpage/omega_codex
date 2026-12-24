# DER-16039: Stake readings, label-map cost and demand transport

- **Statement** The pinned E2, E5, E6, E7 and E9 verdict functions induce apart and same readings. Cardinalities of finite well-formed marked-context profiles, orbit membership and class count are preserved by regime isomorphisms, giving reading_carried for every rule on every in-range pair. Adding the verdict function to the observable list distinguishes E3/E4 and E2/E7. For declaring an engine among the 144 members of allEngines, the least refined capability count is seven, attained by minEngineE1. A stake constant on increasing pairs transports HasDemand in both directions under every regime isomorphism. Apart on increasing pairs and Free otherwise is a concrete nonuniform stake satisfying that transport.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** OWE-23, OWE-25 and OWE-39 are the historical obligations discharged on their stated terms by the Lean module. DER-135, DER-14851 and DER-74 supply the isomorphism, demand, and engine-product imports. This note records the finite census below. It does not replace the seven results that quantify over every context list or every regime isomorphism.
- **Counterexamples / Excluded Scope** countermodel: for E4 and the apart label on the empty cell, the false orbit bit disagrees with treating the pair as one orbit. obstructs: `readsLabel_agrees` without `b = true ↔ OneOrbit`. countermodel: any observation other than `⟨true, 0, 0, true, 1, false⟩` and its orbit flip. obstructs: reading the verdict table as every observation, and `reading_carried` for every in-range pair. countermodel: index 144 is not a declaration of the product. obstructs: a refined floor for an engine outside the 144. countermodel: the pair `(0, 0)`, and any index above 1. obstructs: uniformity of `directionalStake` on every pair of naturals, and `transport_increasing` for every isomorphism. countermodel: a context list and a regime isomorphism are not rows of this census. obstructs: `unique_spec`, `mem_profile`, `profile_le`, `profile_card_iso`, and `observe_iso` as host-wide statements.
- **Lean / Rust / Receipt Pointers** [Lean](../../../lean4/WitnessedDifference/StakeMenuTransport.lean) · [Rust census](../../../code/rust/math/information_theory/succession/stake_menu_transport.rs) · [test target](../../../code/rust/tests/spine/succession.rs) · [receipt](evidence/lean_receipts/stake_menu_transport_verification.json)

## Census

Let the empty observation be the cell named in `label_maps_separate`,

\[
\langle \mathrm{equalProfiles}=\top,\ \mathrm{leftSize}=0,\ \mathrm{rightSize}=0,\ \mathrm{oneOrbit}=\top,\ \mathrm{classes}=1,\ \mathrm{requirement}=\bot\rangle.
\]

The second row of the census is the same cell with `oneOrbit` false. No other numeric size or class count is read. The cost is two verdict reads.

The verdict match on those two rows returns, in order E1 through E9,

\[
\begin{align*}
\mathrm{orbit}\ \top &: \mathrm{Same},\mathrm{Same},\mathrm{Same},\mathrm{Apart},\mathrm{Same},\mathrm{Same},\mathrm{Free},\mathrm{Free},\mathrm{Same},\\
\mathrm{orbit}\ \bot &: \mathrm{Same},\mathrm{Same},\mathrm{Apart},\mathrm{Same},\mathrm{Same},\mathrm{Free},\mathrm{Free},\mathrm{Free},\mathrm{Same}.
\end{align*}
\]

For a rule and a label, the reading on this cell is `Both` when both rows return the label, `OnlyTrue` when only the true orbit does, `OnlyFalse` when only the false orbit does, and `Neither` otherwise. That is the case split of `readsLabel`. It agrees with the verdict at orbit bit \(b\) when \(b\) is the bit used as orbit membership. There are \(9 \times 3 \times 2 = 54\) such agreements. The E4 apart reading is `OnlyTrue`. Taking the pair to be one orbit while reading the false orbit makes the two sides disagree, so the orbit hypothesis is not dropped.

E3 and E4 both read pair-orbit membership. E2 and E7 both read profile emptiness. On the empty cell the first pair returns Same and Apart, and the second returns Same and Free. The appended label maps therefore differ. The cost is one comparison per pair. E1 and E5 are not a pair in this separation: their observable lists already differ.

The engine product is the declarations

\[
9 \times 2 \times 2 \times 4 = 144,
\]

one rule, one measure, one validity flag, and one of halt, growth, switch, and growth-and-switch. The refined count is

\[
3 + (|\mathrm{observables}| + 1) + 1 + \mathrm{validityClauses} + \mathrm{contCaps},
\]

which is the old capability count plus the one label-map entry. Every rule reads at least one observable, validity contributes at least one clause, and halt contributes zero continuation capabilities, so the old count is at least \(6\) and the refined count is at least \(7\). The scan reads one count per declaration. `minEngineE1` is E1, measure `mu1`, validity `V1`, and halt, and its refined count is \(7\). Index \(144\) is not scanned. This is not a bound for a declaration outside the product.

`directionalStake` is read only at \((0,1)\) and \((1,0)\). The first label is Apart and the second is Free, so no single label sits on both distinct ordered pairs. The only increasing pair among them is \((0,1)\), and it is Apart. The cost is two reads. The diagonal and every index above \(1\) are not read. The census does not carry `HasDemand` along an isomorphism.

The receipt `stake_menu_transport_verification.json` records Lean 4.33.0 and allows `propext` and `Quot.sound`. It lists both on ten theorems and `propext` alone on `label_maps_separate`. This note does not add a theorem. Profile cardinality and demand transport for every regime isomorphism stay with the Lean proofs.

## Atlas summary

Source: [der_16039_stake_menu_transport.md](atlas_summaries/der_16039_stake_menu_transport.md).

The Lean module `WitnessedDifference.StakeMenuTransport` states eleven results and no others. The Lean file is unchanged.

`unique_spec` says the deduplicating pass on a list of contexts is duplicate-free and has the same members. `mem_profile` says profile membership is well-formedness plus derivability. `profile_le` and `profile_card_iso` compare profile lengths under a regime isomorphism for each datum below the source data bound. `observe_iso` equates the six observation fields on an in-range pair. `reading_carried` carries the apart and same readings of every menu rule along every isomorphism. `transport_increasing` carries demand both ways for a stake that is constant on every increasing pair. The Rust census does not list context lists, profiles, or isomorphisms, so it does not show those seven results.

`readsLabel_agrees` says that, once the orbit bit matches orbit membership, the reading agrees with the verdict at that bit. `label_maps_separate` says E3 and E4 read the same observables and still differ as label maps, and likewise E2 and E7. `refined_minimum` says the declared engine product has 144 members, `minEngineE1` is one of them, its refined count is 7, and no member is below 7. `uniform_not_necessary` says the stake that is Apart on increasing pairs and Free otherwise is constant on increasing pairs, transports demand, and is not uniform. The census checks the finite decisions inside those four results and does not take the transport quantifier.

The Rust census is `code/rust/math/information_theory/succession/stake_menu_transport.rs`, compiled by the existing test target `code/rust/tests/spine/succession.rs`.

- Task: decide whether the two orbit readings of one rule agree with a target label. Comparison class: the nine menu rules, the three labels, both orbit bits, and the empty observation `⟨true, 0, 0, true, 1, false⟩`. Cost: two verdict reads. On that cell the orbit-true labels are Same, Same, Same, Apart, Same, Same, Free, Free, Same for E1 through E9, and the orbit-false labels are Same, Same, Apart, Same, Same, Free, Free, Free, Same. Agreement holds when the orbit bit supplied to the verdict is the same bit used as orbit membership. For E4 and the apart label, reading the false orbit while treating the pair as one orbit makes the two sides disagree. No other observation is scanned. The Lean agreement statement on an arbitrary regime stays with Lean.
- Task: decide whether equal observable lists still differ once the verdict function is appended. Comparison class: the pairs (E3, E4) and (E2, E7), on the empty observation. Cost: one verdict comparison per pair. E3 and E4 both read pair-orbit membership. E2 and E7 both read profile emptiness. At the empty cell E3 returns Same and E4 returns Apart, and E2 returns Same and E7 returns Free, so the appended maps differ. No other pair of rules is separated here.
- Task: find the least refined capability count on the declared engine product. Comparison class: nine rules, two measures, two validity flags, and four continuation modes. Cost: one refined count on each of the 144 declarations. The refined count is the old capability count plus one label-map entry. The old count is at least 6 on this product, so the refined count is at least 7. `minEngineE1` is rule E1, measure `mu1`, validity `V1`, and halt, and its refined count is 7. Index 144 is not a declaration. The census does not bound an engine outside the product.
- Task: decide whether one label sits on both ordered pairs named in the uniformity contradiction. Comparison class: (0, 1) and (1, 0). Cost: two label reads. The first pair is Apart and the second is Free, so the stake is not uniform on those pairs. The increasing pair among them is (0, 1), and it is Apart. The pair (0, 0) and every index above 1 are not read. Demand transport for every regime isomorphism stays with `transport_increasing`.

The dossier is `dag/derivations/06_wdp/der_16039_stake_menu_transport.md`. The Lean receipt is `dag/derivations/06_wdp/evidence/lean_receipts/stake_menu_transport_verification.json`. The binary `code/rust/checks/checks_g07/bin/check_obligation_models.rs` does not state these theorems and is not this census.
