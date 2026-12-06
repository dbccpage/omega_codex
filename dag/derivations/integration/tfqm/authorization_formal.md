# TFQM authorization proofs

<!-- markdownlint-configure-file { "MD013": false } -->

For every fixed natural-number input `n`, there is no total computable Boolean function that decides, for every Mathlib program code `c`, whether `Code.eval c n` halts. TFQM derives this from Mathlib's halting theorem. It also proves closure of computable Boolean decisions under precomposition with a computable reduction, transports the absence of a decider along such a reduction, and checks the identity reduction on halting. Applying the result to a different validity predicate requires its own computable reduction and both directions of predicate preservation. [Concrete Mathlib proofs](../../../../fm/lean/U1/19L57G1/MathlibBridge.lean)

## Source and builds

All 14 Lean files and 27 companions in this slice have the same Git blobs as TFQM revision `be848a5c3858ec1babe9201464bfc3cb66a2413a`. This includes the eleven modules imported by the authorization root, the separate Mathlib bridge, the authorization root itself and its `Core` quotient dependency. At migration time, the standalone `TfqmAuth` Lake wrapper built both the root and the Mathlib bridge by default on Lean 4.35.0 using the nine package revisions from the source lock (prior to `#1012` relocating the modules into `fm/lean/U1/19L57G1` alongside `fm/lean/Authorization/AuthIncompleteness/Core.lean`). [Pinned TFQM Lake configuration](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/lean4/TfqmAuth/lakefile.toml) · [Pinned dependency lock](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/lean4/TfqmAuth/lake-manifest.json)

Run these commands from the Omega repository root. The first project uses the locked Mathlib packages. The second uses Omega's Lean core package. Each command selects its compiler explicitly.

```text
elan run leanprover/lean4:v4.35.0 lake -d lean4/TfqmAuth build
elan run leanprover/lean4:v4.33.0 lake -d lean4/TfqmAuth/Omega build
```

## Statements and axioms

Lean checked the signatures and printed the axioms of all 84 explicit theorems in the twelve authorization modules and the quotient theorem in `Core`. The receipt includes each full signature. Lake reported two source warnings on 4.35.0, covering the deprecated `if_neg` spelling in the replay module and the older module syntax of the Mathlib bridge. [Declaration and file receipt](authorization_formal_verification.json)

| Axioms reported by Lean 4.35 | Theorems |
| --- | ---: |
| None | 55 |
| `propext` | 21 |
| `propext`, `Quot.sound` | 5 |
| `propext`, `Classical.choice`, `Quot.sound` | 4 |

The four theorems in the last row are exactly the four Mathlib bridge theorems. Omega's existing diagonal result quantifies over a supplied program system and decision class. Its transport result takes closure under precomposition as a term. The migrated Mathlib proof instantiates the program code and obtains closure from computability of the map. [Omega diagonal and transport results](../../../../fm/lean/Math/Computation/DiagonalHalting.lean)

## Comparison on Omega's toolchain

The receipt locates 80 related Omega declarations and records their signatures and axioms separately. These references include restatements. For example, Omega's marked-cell decider theorem explicitly applies the full configuration report to its input. The TFQM statement applies the decision directly to the configuration.

Ten comparison theorems on Lean 4.33.0 establish the following on the recovered source types. [Comparison proofs](../../../../fm/lean/U1/19L57G1/AuthorizationComparison.lean)

- Report factorization and adequacy have definitionally identical predicates. A validity split in a source report fiber rules out an Omega authorizer on that report.
- Copying the five fields between the source primitive-difference structure and Omega's kernel round-trips in both directions. Projection gives the same quotient class. The source quotient theorem establishes Omega's equivalence between equality of classes and the zero relation.
- The two class-relative no-decider predicates agree. Omega's pullback constructs a witness for TFQM's existential statement. TFQM's transport theorem accepts Omega's hypotheses after reversing the predicate-preservation iff.

Nine comparison theorems use no axioms. The transported quotient-equality theorem uses `propext` and `Quot.sound`.

## Historical companion discrepancy

All fourteen contract records bind the current source hashes. Twelve of thirteen documentation companions also match. The remaining companion describes the earlier ten-import root and binds its exact bytes at `01033518fe26f83c8298be8b1d4b353186d600c3`. The recovered root now imports eleven modules, including `PDBridge`. The receipt records the historical and current SHA-256 values and the eleven actual imports. [Original companion](../../../../governance/lean4/AuthIncompleteness.lean.doc.yaml) · [Current root](../../../../fm/lean/U1/19L57G1/AuthIncompleteness.lean)

The [Stage 29 authorization records](computation_authorization.md) connect these proof results to their TFQM claim ledger, route inputs and six open obligations.
