# PR #1285 review and repair

AuthorityEffect: None.

- **Source:** `9743babd59398c57455b43dd72a8780b813dd0ec`, compared with `main` at `04e0fb3fa6249d2f861c50b6d3af394a10fd1978`.
- **Terms:** Lean 4.35.0/core; explicit structure fields and theorem hypotheses. Review preserves the mathematical declarations and historical evidence.
- **Result:** public compatibility imports restored; the report and source comments now describe the strength of the actual interfaces.
- **Checks:** source/import audit and 26,649 bounded exact controls passed. Source hashes and counts are in `REVIEW_1285_RECEIPT.json`.
- **Limits:** no fresh Lean compilation. Hosted `pr-fast` failed before any job steps executed; its cause was not established. This is not an all-green CI receipt.

## Findings resolved

1. **P1 — all-functions FreeLift was described as a proper free construction.**
   Arbitrary function extension forces the unit to be bijective. From
   `existsUnique_forget`, take `f` with `f (η b) = b`. The endomorphism
   `g u := η (f u)` fixes every `η b`, so `endo_eq_id` gives `g u = u`.
   Hence both inverse laws hold. The comment claiming that surjectivity
   could fail was incorrect. The name and valid declarations remain;
   comments and report restrict them to this all-functions interface.
   The arithmetic/ring-hom universal properties remain separate results.
   A finite check over all 60 unit maps on carrier sizes 0–3 confirms
   that unique extension into Bool holds exactly for bijections there.

2. **P1 — public imports and verification coverage were removed.**
   The submitted root omitted `LiftForget`, `Scalars`, and `RoundTrip`,
   even though their files remain in the repository. Restoring all three
   preserves their public declarations and keeps the existing typed
   composition and exact Sigma-fiber recovery theorems in the default
   import graph. No legacy file was deleted or rewritten.

3. **P2 — the report overstated integration and constructive force.**
   The six registry rows do not include Arithmetic/EulerCore; those
   integrations remain explicitly open. The injective arithmetic maps
   have empty residuals. Neither a residual nor the registry determines
   the next invariant or proves a unique/minimal repair. The report now
   distinguishes these interfaces and the actual registered instances.

4. **P2 — Euler transport crossed carriers only in prose.**
   `EulerTerm.euler_transport` conjoins Euler facts in `e.R` with the
   independent rational scalar-line identity in an arbitrary algebra.
   It supplies no map between these carriers. Its comment/report now
   state that limit. The QGauss fourth-root remark also does not prove
   that completeness is necessary for every possible extension.

5. **P2 — theorem and audit totals were inflated.**
   Comment-aware counting finds 285 core theorem declarations, rather
   than 289. The 90 axiom-free transcript rows represent 45 distinct
   declarations printed twice. The selected audit has 204 distinct
   commands. Restoring the 29 compatibility theorems gives 314 reachable
   theorem declarations, with 12 additional audit commands in RoundTrip.

## Verification performed

All 20 retrieved source/configuration/report files matched their GitHub
blob hashes. Comparing module text after removing comments and whitespace
confirmed that no theorem statement, proof body, structure field, or
module import changed; only the root's three compatibility imports were
restored. The resulting local import graph resolves and is acyclic. The
comment-stripped sources contain no sorry/admit/native_decide/custom
axiom/unsafe declaration. The two reports agree byte for byte, and the
historical `BUILD_RECEIPT.txt` is unchanged.

Run the independent controls from this directory:

```sh
python review_controls.py
```

The result was **26,649 checks passed**. These exhaust finite function
spaces on carriers of sizes 0–3, check the toy algebra on the 27 rational
points `{-1,0,1}³`, compare its stored-coordinate product with a separate
zero-sum-plane presentation, check all six permutation maps, reproduce
the non-associativity witness, and test parity and trace examples. They
do not execute Lean or replace its universal proofs.

## Outstanding replay

The submitted build transcript reports a successful 13-job build and
audit, but has no embedded source hashes. It is historical evidence for
the submitted import graph, not a fresh verification of this repair.
No Lean compiler is installed in the review environment. On a host with
the package's pinned toolchain, run from this directory:

```sh
lake build AlephMonster
lake env lean AlephMonster/Audit.lean
lake env lean AlephMonster/RoundTrip.lean
```

The original GitHub Actions run `49095991725` has failures for Route and
Development CI with empty step arrays and no assigned runner. No passing
CI claim is made. The Vercel success status checks a deployment, not Lean.

The comparison against the inspected main revision had no overlapping
changed files, so it required no file-level merge-conflict resolution.
