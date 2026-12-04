# GRH sources and verification

## Alpöge’s original proof

Levent Alpöge’s 20 November 2026 note announces the proof he found with Claude and identifies the fourteen archive parts in its first footnote. The joined archive contains 239,275,554 bytes. Its SHA-256 is `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. The `as-published` mirror commit records the extracted tree. The source ledger identifies that commit, the note and part checksums, the two files declaring the results, and the original Lean and Mathlib versions. The archive was published without a license grant. The separately licensed Sernau rewrite carries Apache 2.0 terms, an Anthropic copyright notice and declaration-level Mathlib attributions. [Author’s note](https://alpo.ge/remark.pdf) · [Archive hashes](https://github.com/tamnd/riemann-lean/blob/54f24d40f22dda515b978dfacfb3164991d30317/SOURCE.md) · [Original reuse terms](https://github.com/homeowmorphism/riemann-hypothesis-original/blob/dfb571ff830b527224f1af09b00c7cccfc3b7ab3/README.md#license) · [Compact edition notice](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/NOTICE) · [Source ledger](grh-sources.json)

In the table, $s$ is complex, $N$ is a positive integer and $\chi$ is a complex Dirichlet character modulo $N$. The principal character is denoted by $1$. These are the five public declarations at the original commit. [Theorem names](https://github.com/homeowmorphism/riemann-hypothesis-original/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Main.lean) · [Definitions](https://github.com/homeowmorphism/riemann-hypothesis-original/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Statements.lean)

| Declaration | Conclusion and terms |
| --- | --- |
| `riemannHypothesis` | Mathlib’s `RiemannHypothesis`. |
| `riemannZeta_eq_zero_re` | A zeta zero distinct from 1 and from every negative even integer has real part $1/2$. |
| `LFunction_ne_zero_of_half_lt_re` | If $\Re(s)>1/2$ and either $\chi\ne 1$ or $s\ne 1$, then $L(s,\chi)\ne 0$. |
| `LFunction_eq_zero_re` | For every $\chi$, a zero in $0<\Re(s)<1$ has real part $1/2$. |
| `LFunction_eq_zero_re_of_isPrimitive` | The same critical-strip conclusion for primitive $\chi$. |

The joint Lean FRO and Mathlib statement certifies the classical RH theorem. Sutherland’s original verification compares all five declarations and reports exactly `propext`, `Classical.choice` and `Quot.sound`. The author described extended RH as a prospective extension. [Joint statement](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/) · [Original verification](https://math.mit.edu/~drew/grh/) · [Author’s note, p. 1](https://alpo.ge/remark.pdf#page=1)

The November 25 rewrite preserves the five theorem statements. Its Mathlib dependencies changed. Sutherland found that 10,750 shared declarations differ in the two challenge exports and leaves formal equivalence of those library versions open. A separate audit of the original proof found a geometry predicate reducing to `True` in the dependency closure. Whether that construction can be removed requires a new proof check. [Shorter-proof comparison](https://math.mit.edu/~drew/shortgrh/) · [Schiller’s dependency audit](https://arxiv.org/abs/2611.37492v1)

## The finite experiment

Start with Sutherland's `schoenfeld_small`. For every real $x$ from 73.2 through 30,000, it proves the strict inequality `|ψ(x) − x| < √x · (log x)² / (8π)`. The proof uses `ψ(n) = log(lcm(1,…,n))` at integers. The Python generator chooses intervals and emits a Lean list. The Lean checker evaluates integer inequalities on that list and proves that they imply the bound throughout the real interval. The finite theorem has no RH premise. [Generator](../code/python/schoenfeld/gen.py) · [Certificate](../lean4/schoenfeld-finite/SchoenfeldRH/Small/Data.lean) · [Checker and soundness](../lean4/schoenfeld-finite/SchoenfeldRH/Small/Check.lean) · [Finite theorem](../lean4/schoenfeld-finite/SchoenfeldRH/Small.lean)

Run these commands from `experiments/riemann_hypo`. The first checks the borrowed bytes and regenerates the 139 intervals. The second authenticates the author’s note and two public Lean source files, then downloads MIT’s two checksum lists and seven small artifacts, including the source hashes for the three borrowed Lean modules. The third command streams the 14 parts directly from Alpöge’s site in order. We reproduced the published SHA-256 for all 239,275,554 bytes of the joined archive.

```sh
python code/python/verify_grh_sources.py --certificate
python code/python/verify_grh_sources.py --online
python code/python/verify_grh_sources.py --original-archive
```

On Lean 4.35.0, `python code/python/verify_grh_sources.py --lean-walk` replays the integer definitions and the certificate using Lean core. It checks that all intervals pass and that dropping the first fails. The positive certificate check uses no axioms. This command can run without Mathlib.

For the finite theorem itself, run `lake build SchoenfeldRH` from `lean4/schoenfeld-finite` with its pinned Mathlib dependencies available. The Lake target is local. The three Lean modules, generator, toolchain, dependency lock and notices retain their upstream bytes. The generator's historical path is `scripts/small/gen.py`. [Upstream project](https://github.com/AndrewVSutherland/schoenfeld-rh-lean/tree/0e52d7b1a83fb548f6395546828a923a2e3d9627) · [License](../lean4/schoenfeld-finite/LICENSE) · [Attribution](../lean4/schoenfeld-finite/NOTICE)

## Which edition was checked?

| Source | Edition and use |
| --- | --- |
| [Community snapshot](https://github.com/leanprover-community/riemann-hypothesis/tree/911eecbf3d94d59345d2fbe809df5cd652c37239) | All 856 tracked files, including 807 Lean files. The 17 Python files live under `code/python/community/scripts`. For upstream commands that expect one tree, use `python code/python/verify_grh_sources.py --export-community NEW_DIR` with a fresh destination. The original manifest gives paths, Git modes and both digests. |
| [Later community revision](https://github.com/leanprover-community/riemann-hypothesis/blob/53c45ffb80b566e9fa21e585ffb685ee893d0d82/scripts/CompareDecls.lean) | The standalone Lean tool compares declarations from two trusted compiled modules with the same toolchain. It compares declaration types and definition bodies and ignores theorem proof bodies. Its own source and toolchain are under `lean4/community-tools`. |
| [MIT original verification](https://math.mit.edu/~drew/grh/) | Sutherland records checks of the 175,187-module edition on Lean 4.33.1. The local ledger pins the original axiom log. |
| [Accepted contest entry](https://github.com/user8485720/grh-golf-entry/tree/0640434bd0fee974c3846974437c690b1906588a) | The 816-file tree at `lean4/grh-compact` has Git tree ID `4130b097caaa51fd427fc6da4b04c0d5772a2780`. Compare with `git rev-parse HEAD:experiments/riemann_hypo/lean4/grh-compact`. The accepted entry and [local source audit](../code/python/measure_grh_source.py) agree at 49,372 points. |
| [MIT shorter-proof verification](https://math.mit.edu/~drew/shortgrh/) | The readable and compact editions come from `lsernau/grh-lean` at `72fead10`, Lean 4.35.0 and Mathlib `56a00585`. The ledger pins each edition's axiom log. |
| [Schoenfeld verification](https://math.mit.edu/~drew/shortgrh/#schoenfeld) | The equivalence with RH and the end-to-end application to every real `x ≥ 73.2` have distinct comparator logs. The end-to-end project supplies RH from the compact edition. The local package contains the unconditional finite-range component. |

The machine-readable ledger gives Git revisions, upstream and local paths, byte lengths, Git blob IDs and SHA-256 digests for the selected sources. MIT links are recorded with the digests published for those artifacts. Their comparator verdicts describe the editions MIT ran. The local laboratory's separate claims and obligations are recorded in its own ledger. [Source ledger](grh-sources.json) · [Community import manifest](../lean4/riemann-hypothesis/genesis-import.json) · [Community notice](../lean4/riemann-hypothesis/NOTICE) · [Laboratory claim ledger](../code/python/rh_claim_ledger.md)
