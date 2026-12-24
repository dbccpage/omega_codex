# DER-12801. Entropy versus minimal cut on one finite HaPPY patch

Milestone 8, sub-derivation 8.3 of [the milestone plan](../08_spine/milestones/top_ten_milestones.md).
One explicit 20-qubit patch. Nothing here is a statement about the continuum RT formula or
about AdS/CFT.

## §1. Terms

All supplied, none derived here:

- the patch: one central pentagon joined along its 5 edges to five outer pentagons, each a
  copy of the five-qubit code (cyclic shifts of `XZZXI`), every bulk leg fixed in `|0_L⟩`
  (so `ZZZZZ` is also a stabilizer); 20 dangling legs, numbered `4k + j`;
- entropy of a boundary interval `A` of the stabilizer state, in bits, as
  `rank(G|_A) − |A|` over `GF(2)`. This formula for stabilizer states is taken from the
  stabilizer literature, not derived;
- min cut: the least number of bonds cut by a surface that separates `A` from its complement in
  the six-node star graph.

Source: TFQM `lean4/FrontierHappyMincut.lean` at `theory_of_finite_quantum_mechanics@d289fd1`
(node `ADS-HAPPY-ENTROPY-MINCUT-TARGET`). Definitions and theorem statements are moved
unchanged; only the namespace is new.

## §2. Statement

`fm/lean/Sciences/Physics/Relativity/HappyMincut.lean` (core only, no imports, axioms: propext only; both by
`decide`, about 50 s):

| Theorem | Content |
| --- | --- |
| `boundary_stabilizer_commutes_and_full_rank_20` | the 20 boundary generators commute pairwise and have `GF(2)` rank 20 |
| `happy_patch_380_intervals_entropy_vs_mincut` | of the 380 contiguous intervals (start 0..19, length 1..19), 340 have entropy = min cut, 40 have entropy + 1 = min cut, all have entropy ≤ min cut |

The 40 deficits are kept as controls. Entropy equals min cut on most intervals of this patch,
not on all of them.

## §3. Rust

`code/rust/math/information_theory/information/happy_mincut.rs` rebuilds the patch from Pauli words over
`{I, X, Z, Y}`, a representation independent of the Lean bit masks.
`code/rust/checks/checks_g07/tests/test_happy_mincut.rs`:

- the 32-element stabilizer group of one pentagon is generated from the five-qubit code and
  `ZZZZZ`; every local and pushed operator the Lean file names lies in it, the pushes carry
  `X` and `Z` on the internal leg, and the local block spans exactly the 8 elements with `I`
  on the internal leg;
- the 20 boundary generators commute and have rank 20;
- for all 380 intervals: entropy from `A` equals entropy from its complement (as it must for a
  pure stabilizer state); the min cut found by search over all 64 side assignments of the six
  tensors (not the Lean closed formula) gives 340 equalities, 40 deficits of one, none above;
- the 40 deficits all have length 8..12, are carried to themselves by the 5-fold rotation, and
  fall 8 per outer block.

`code/rust/checks/checks_g09/tests/test_happy_mincut_mutations.rs`: five statement mutations
fail to compile (counts 341 and 0, strict bound, rank 19, central logical `X` for `Z`).

## §4. Where it stops

The continuum RT formula stays imported (TFQM `ADS-RT-2006-SOURCE`), and the bridge from this
toy to a duality stays open (TFQM `ADS-HAPPY-TOY-NOT-DUALITY-GAP`). Whether the deficits vanish
for larger patches is not checked.
