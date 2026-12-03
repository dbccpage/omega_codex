# GRH sources and verification

## The finite experiment

Start with Sutherland's `schoenfeld_small`. For every real (x) from 73.2 through 30,000, it proves the strict inequality `|ψ(x) − x| < √x · (log x)² / (8π)`. The proof uses `ψ(n) = log(lcm(1,…,n))` at integers. The Python generator chooses intervals and emits a Lean list. The Lean checker evaluates integer inequalities on that list and proves that they imply the bound throughout the real interval. The finite theorem has no RH premise. [Generator](../code/python/schoenfeld/gen.py) · [Certificate](../lean4/schoenfeld-finite/SchoenfeldRH/Small/Data.lean) · [Checker and soundness](../lean4/schoenfeld-finite/SchoenfeldRH/Small/Check.lean) · [Finite theorem](../lean4/schoenfeld-finite/SchoenfeldRH/Small.lean)

Run these commands from `experiments/riemann_hypo`. The first checks the borrowed bytes and regenerates the 139 intervals. The second also downloads the two published checksum lists and seven small artifacts, including the source-hash list for the three borrowed Lean modules.

```sh
python code/python/verify_grh_sources.py --certificate
python code/python/verify_grh_sources.py --online
```

On Lean 4.35.0, `python code/python/verify_grh_sources.py --lean-walk` replays the integer definitions and the certificate using Lean core. It checks that all intervals pass and that dropping the first fails. The positive certificate check uses no axioms. This command can run without Mathlib.

For the finite theorem itself, run `lake build SchoenfeldRH` from `lean4/schoenfeld-finite` with its pinned Mathlib dependencies available. The Lake target is local. The three Lean modules, generator, toolchain, dependency lock and notices retain their upstream bytes. The generator's historical path is `scripts/small/gen.py`. [Upstream project](https://github.com/AndrewVSutherland/schoenfeld-rh-lean/tree/0e52d7b1a83fb548f6395546828a923a2e3d9627) · [License](../lean4/schoenfeld-finite/LICENSE) · [Attribution](../lean4/schoenfeld-finite/NOTICE)

## Which edition was checked?

| Source | Edition and use |
| --- | --- |
| [Community snapshot](https://github.com/leanprover-community/riemann-hypothesis/tree/911eecbf3d94d59345d2fbe809df5cd652c37239) | All 856 tracked files, including 807 Lean files. The 17 Python files live under `code/python/community/scripts`. For upstream commands that expect one tree, use `python code/python/verify_grh_sources.py --export-community NEW_DIR` with a fresh destination. The original manifest gives paths, Git modes and both digests. |
| [Later community revision](https://github.com/leanprover-community/riemann-hypothesis/blob/53c45ffb80b566e9fa21e585ffb685ee893d0d82/scripts/CompareDecls.lean) | The standalone Lean tool compares declarations from two trusted compiled modules with the same toolchain. It compares declaration types and definition bodies and ignores theorem proof bodies. Its own source and toolchain are under `lean4/community-tools`. |
| [MIT original verification](https://math.mit.edu/~drew/grh/) | Sutherland records checks of the 175,187-module edition on Lean 4.33.1. The local ledger pins the original axiom log. |
| [MIT shorter-proof verification](https://math.mit.edu/~drew/shortgrh/) | The readable and compact editions come from `lsernau/grh-lean` at `72fead10`, Lean 4.35.0 and Mathlib `56a00585`. The ledger pins each edition's axiom log. |
| [Schoenfeld verification](https://math.mit.edu/~drew/shortgrh/#schoenfeld) | The equivalence with RH and the end-to-end application to every real `x ≥ 73.2` have distinct comparator logs. The end-to-end project supplies RH from the compact edition. The local package contains the unconditional finite-range component. |

The machine-readable ledger gives Git revisions, upstream and local paths, byte lengths, Git blob IDs and SHA-256 digests for the selected sources. MIT links are recorded with the digests published for those artifacts. Their comparator verdicts describe the editions MIT ran. The local laboratory's separate claims and obligations are recorded in its own ledger. [Source ledger](grh-sources.json) · [Community import manifest](../lean4/riemann-hypothesis/genesis-import.json) · [Community notice](../lean4/riemann-hypothesis/NOTICE) · [Laboratory claim ledger](../code/python/rh_claim_ledger.md)
