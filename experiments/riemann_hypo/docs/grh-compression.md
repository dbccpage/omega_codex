# Comparing the Lean proofs of RH and Dirichlet GRH

On 4 December 2026 the accepted Open Challenges record for **all five theorems** was **49,372** under its 100-column scoring rule. The entry rearranges Sernau’s compact source. A smaller score measures how the source fits on lines. It gives no lower bound on the length of a mathematical argument. [Pinned leaderboard](https://github.com/open-challenges/shortest-riemann-hypothesis-proof/blob/c656ca4f9822647a857d2c0da521c7db1cc58787/README.md) · [Accepted verification report](https://github.com/open-challenges/shortest-riemann-hypothesis-proof/pull/2#issuecomment-7270723260)

## Comparable source measurements

We ran the same pinned counter on all four source trees below. Starting at `Main`, it follows imports, excludes the trusted `Statements` and external packages, and blanks comments while preserving columns. For each remaining nonblank line it adds $\lceil w/100\rceil$, where $w$ counts Unicode characters after removing trailing spaces and tabs. The numbers in the last two columns answer different questions. [Counter](https://github.com/open-challenges/shortest-riemann-hypothesis-proof/blob/c656ca4f9822647a857d2c0da521c7db1cc58787/scripts/count_lines.py)

| Pinned edition | Charged modules | Nonblank code lines in those modules | 100-column score |
| --- | ---: | ---: | ---: |
| [Sernau compact](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact) | 793 | 76,137 | 76,194 |
| [Zhang, Astra revisions](https://github.com/EllaZhangCA/grh-lean-astra/tree/a57c37471c835968b1932a0f8347978b89ba7ab6/grh-compact) | 793 | 76,101 | 76,158 |
| [Watson, compact reconstruction](https://github.com/DevinWatson/rh-compact/tree/624ff0e46363b1156a4b9b6b7b885ad1974bcdd9) | 400 | 50,413 | 71,575 |
| [Accepted competition entry](https://github.com/user8485720/grh-golf-entry/tree/0640434bd0fee974c3846974437c690b1906588a) | 793 | 1,140 | 49,372 |

Sutherland’s whole-source counts include `Statements.lean`. He reports 175,187 modules and 17,374,215 physical lines for Alpöge’s original, 803 and 477,124 for Sernau’s readable edition, and 794 and 112,827 for Sernau’s compact edition. The latter two have 299,902 and 76,149 nonblank, noncomment code lines respectively. Their compiled proof exports reverse the source-size ordering at 4,485,867,644 and 5,172,274,528 bytes. Both shorter editions use Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The community maintains the readable lineage separately. [MIT verification and exports](https://math.mit.edu/~drew/shortgrh/) · [Community source, 4 December](https://github.com/leanprover-community/riemann-hypothesis/tree/6038eda35eb4b52a875470ea8071f5a4a3febc77)

The accepted entry keeps all 794 source filenames and the original bytes of `Statements.lean` (SHA-256 `79ef7ca776e42abe1f46caee13ea09bd19f1e2d0b1620d8d5d200258f33b47bf`). We ran the entrant’s character comparison over the other 793 files. After its documented allowances for whitespace, comments, delimiters, `fun` versus `λ` and inferred binder types, every file matched. It counted 5,512,979 code characters before relayout and 4,884,292 afterward. The entrant also compared kernel hashes before and after its last layout changes. Four generated `_auto_1` definitions changed the stored tactic syntax from `fun` to `λ`. That comparison covered an intermediate build of the entry. The competition independently built the entry and replayed 51,799 constants belonging to its modules over trusted Lean, Mathlib and statement declarations. It checked the five endpoint types and allowed only `propext`, `Classical.choice` and `Quot.sound`. Its workflow published the verdict. The downloadable solution export on MIT’s site belongs to Sernau’s compact revision. [Entrant’s comparison and checks](https://github.com/user8485720/grh-golf-entry/blob/0640434bd0fee974c3846974437c690b1906588a/README.md) · [Exporter](https://github.com/open-challenges/shortest-riemann-hypothesis-proof/blob/c656ca4f9822647a857d2c0da521c7db1cc58787/harness/ExportEntry.lean) · [Competition run](https://github.com/open-challenges/shortest-riemann-hypothesis-proof/actions/runs/46348256563)

There are also changes to the mathematics expressed in individual Lean proofs. Zhang’s tree changes six source files while preserving the 794-file path set. For example, a coefficient-by-coefficient proof changes to an application of `MvPolynomial.pderiv_comm`. Watson reports pruning unused declarations and modules, merging modules and folding lines. A weighted comparison charges 12,550 of Watson’s code lines for exceeding 100 columns. These two authors report their own build and axiom checks. [Zhang’s changes and verification](https://github.com/EllaZhangCA/grh-lean-astra/blob/a57c37471c835968b1932a0f8347978b89ba7ab6/README.md) · [Watson’s verification record](https://github.com/DevinWatson/rh-compact/blob/624ff0e46363b1156a4b9b6b7b885ad1974bcdd9/VERIFICATION.md)

## Reproduce the source comparisons

Use the revisions in the table and the counter revision `c656ca4f9822647a857d2c0da521c7db1cc58787`. With those checkouts named as below, run these commands from their common parent. They need Python 3 and read the source files directly.

```sh
for src in grh-lean/grh-compact/src grh-lean-astra/grh-compact/src rh-compact/src grh-golf-entry/src
do
    python3 shortest-riemann-hypothesis-proof/scripts/count_lines.py "$src" --json
done
python3 grh-golf-entry/tools/text_identity_check.py grh-lean/grh-compact/src grh-golf-entry/src --also-drop '{}·'
cmp grh-lean/grh-compact/src/Statements.lean grh-golf-entry/src/Statements.lean
```

The entrant distributes the code under Apache 2.0. Its notices credit Alpöge and Claude, Sernau and colleagues at Anthropic, and the Mathlib authors. Rubinstein’s outline identifies three results it takes from the formal proof. Liu’s December preprint presents a proposed written derivation for all Dirichlet characters. Those are sources for examining which mathematical steps can be combined. [License](https://github.com/user8485720/grh-golf-entry/blob/0640434bd0fee974c3846974437c690b1906588a/LICENSE) · [Notice](https://github.com/user8485720/grh-golf-entry/blob/0640434bd0fee974c3846974437c690b1906588a/NOTICE) · [Attribution](https://github.com/user8485720/grh-golf-entry/blob/0640434bd0fee974c3846974437c690b1906588a/ATTRIBUTION.md) · [Rubinstein’s outline](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/) · [Liu, version 2](https://arxiv.org/abs/2611.38136v2)

The maintained community edition was at `6038eda35eb4b52a875470ea8071f5a4a3febc77` on 4 December 2026. Its readable branch targets Lean 4.37.0-rc1 and uses both Mathlib and Tau Ceti. The contest fixes a different toolchain and dependency set. Reusing a lemma from the maintained branch requires checking its statement and its new dependencies under the intended comparison rules. [Community edition](https://github.com/leanprover-community/riemann-hypothesis/tree/6038eda35eb4b52a875470ea8071f5a4a3febc77) · [Dependency pins](https://github.com/leanprover-community/riemann-hypothesis/blob/6038eda35eb4b52a875470ea8071f5a4a3febc77/lakefile.toml)
