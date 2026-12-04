# Report: exact census of the Barbour-Smolin graph model in Rust

AuthorityEffect: None.

Status: AI-drafted, awaiting human review.

## What was built

The crate `tfqm_variety_graph` (`code/rust/src/variety_graph/lib.rs`) enumerates every labelled graph on N points for 2 <= N <= 7 and computes, with integers and exact fractions only, the quantities of Barbour and Smolin, arXiv:hep-th/9203041v1 (1992), Sec. 4: the marked m-th neighbourhood of a point, the relative indifference K_ij, R_i = max over j != i of K_ij, and the variety V' = sum_i 1/R_i. It also counts automorphisms and computes a canonical form, so that labelled graphs are grouped into unlabelled classes.

## Results

| N | labelled | connected | connected Leibnizian | unlabelled Leibnizian | largest V' |
|---|---|---|---|---|---|
| 6 | 32,768 | not printed | 5,760 | 8 | 6 |
| 7 | 2,097,152 | 1,866,256 | 725,760 | 144 | 7 |

- For N = 2 to 5 there is no connected Leibnizian graph. The N <= 6 report prints only the Leibnizian counts, so the N = 6 connected count is not recorded here.
- For every connected graph enumerated, Leibnizian holds exactly when the automorphism group is trivial.
- N = 7, V' over the 144 unlabelled graphs: 19/6 once, 11/3 twice, 4 four times, 9/2 seven times, 5 twenty-nine times, 11/2 fourteen times, 6 sixty-two times, 7 twenty-five times.
- The output for N <= 6 is byte-identical to the output of `checks/independent/var-graph-leibniz-iff-asymmetric.py` (checked by the coder and again by the reviewer with a fresh run of the Python script).
- The count 144 agrees with the published count of asymmetric connected graphs on seven points (OEIS A124059). That agreement is Supplied, not derived here.

## Files

| File | What it is |
|---|---|
| `admissions.json` | The one step this package takes (B-N7: the exact N = 7 enumeration), layer null because it stays finite, mark PAID. |
| `n6_output.txt` | The N <= 6 report, equal to the Python script's output. |
| `n7_output.txt` | The N = 7 census report. |
| `mutation_receipt.json` | The recorded 12-mutant campaign (12 killed); a test compares it byte for byte. |

## Rerun

```
cd code/rust
cargo test -p tfqm_variety_graph
cargo test --release -p tfqm_variety_graph --lib -- --ignored seven_points_pinned   # N = 7, about 20 to 50 seconds on four cores
```

## Review

An independent adversarial review ran twice. The final round accepted the package at grade L4D:

- It reran the tests (26 pass, 1 ignored) and the ignored N = 7 test.
- It compared the N <= 6 output with the Python script.
- It probed every public entry point with bad inputs: each gets a typed error and none panics.
- It wrote its own mutants: 17 of 19 killed. The two survivors change no result: removing the thread cap only changes resource use, and the other weakens a report check that the N = 6 census test already pins.

## Limits

- Exact enumeration for N <= 7 only. Nothing is said about N = 8 or about large N.
- The counts are computed, not proved in Lean. The Lean file `fm/lean/Math/Combinatorics/VarietyGraph.lean` proves the Leibnizian-iff-asymmetric equivalence for every N and decides N = 2, 3, 4.
- At N = 6 the maximum V' = 6 is attained by one unlabelled graph. At N = 7 the maximum V' = 7, the trivial bound N, is attained by 25 unlabelled graphs, so at N = 7 maximal variety does not pick out one graph. Whether a unique maximizer recurs for larger N is not decided.
- When the tests run with `WRITE_EVIDENCE` set, they regenerate `n6_output.txt` from the Rust output. The equality with the Python output therefore rests on the comparisons recorded above, and should be rechecked after any regeneration.

## Unique maximizer at six points (regression test)

`code/rust/src/variety_graph/lib.rs::six_points_variety_distribution_has_a_unique_maximizer` runs `census(6, 4)` and asserts, with exact rationals, that V' over the unlabelled connected Leibnizian graphs has the multiset {4: 1, 5: 6, 6: 1}, that there are 8 classes in total (also equal to `canonical_count`), and that the maximum 6 is attained by exactly one class. It says nothing about N = 7 (25 classes attain the maximum there) or larger N.

Mutants, each applied alone to `lib.rs` and run with `cargo test --offline --release -p tfqm_variety_graph --lib six_points_variety` (all 5 killed by this test):

| Mutant | Outcome |
|---|---|
| `variety` sums 1/(r+1) in place of 1/r | killed |
| maximum tracks the minimum (`v < *b`) | killed |
| every class gets the same canonical form (classes merge) | killed |
| `variety` skips the last point | killed |
| expected count of the value 5 changed from 6 to 5 in the test | killed |
