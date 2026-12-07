# ANA-001: S(n) — Reports, Counting, and Arithmetic Extensions

- **Level ID:** `ANA-001`
- **Status:** `DRAFT / SUITE DOCS & LEAN4 INTEGRATED` ([`lean4/`](lean4/lakefile.lean) houses the integrated 6-module `SnPresentation` Lake package built from former `education/lean4/` + `SnArithmetic.lean`; archived suite modules remain in [`docs/ANA-001_Sn_Suite.zip`](docs/ANA-001_Sn_Suite.zip) with `code/` unpacking still pending)
- **Depends On:** [`ANA-000-PREGEN`](../ANA-000-PREGEN/paper.md) (interface boundary currently supplied externally rather than derived from emptiness)
- **Holds On (Terms):** Lean `v4.33.0` dependent type theory (`Init`-only; `propext` and `Quot.sound` where noted), explicitly declared value/expression representations (`Tally`, `BalInt`, `SnGauss`, `SnGaussRat`), and explicitly declared task, capacity, and encoding policies
- **Source Suite Artifacts:** [`docs/ANA-001_Sn_Suite.zip`](docs/ANA-001_Sn_Suite.zip) · [`docs/ANA-001_Sn.md`](docs/ANA-001_Sn.md)
- **Education Strand:** [`education/`](education/README.md) *(relocated from `education/002_sn/`, `166` files)*
- **AuthorityEffect:** None.

---

## 1. Suite Scope & Summary

`ANA-000` remains Pre-Genesis. **`ANA-001` houses the `S(n)` development**, including the `MSS-N` capacity and minimum-extension framework packaged in [`docs/ANA-001_Sn_Suite.zip`](docs/ANA-001_Sn_Suite.zip) and documented in plain English in [`docs/ANA-001_Sn.md`](docs/ANA-001_Sn.md).

The packaged Lean suite spans **12 substantive modules and 2 aggregate imports** (`Anomalon.ANA001` for the core development and `Anomalon.ANA001.Optional` for optional packet/profile contracts):

| Part | Packaged Modules (`Anomalon/ANA001/`) | What It Contains |
| --- | --- | --- |
| **Shared interface** | `Prelude.lean` | Shared constructive apartness interface `IsApart`. |
| **First reports** | `FirstReports.lean` | The four reporting terms (`Report`, `Retain`, `Preserve & Distinguish`, `Renew`), `first_four_terms_force_second_distinct_report`, and repaired one-term omission controls (`cm_fa_drop_report_only_singleton`, `empty_expr_no_lawful_lift_to_unit`). |
| **Counting** | `Counting.lean` | Tallies (`empty`, `extend`), addition and multiplication, retained repertoires, consecutive self-counting (`repCount_tower`, `tower_mem_iff`, `not_mem_tower`), `{0, 1, 3}` counterexample, natural-number agreement, and tally encoders. |
| **MSS-N framework** | `Framework.lean` | Reporting tasks, collisions, stages (`glyphCount`, `Expr`, `rep`), `HasCapacity`, admissible `LawfulLift`s, finite pigeonhole lower bounds, and the attained cost-one minimum `ch03_counting_forces_minimal_lift`. |
| **Integers** | `Integers.lean` | Balance pair completion `BalInt`, opposition, multiplication, tally embedding, initial-map property (`bInt_sufficient` with explicit inverse data), `I_inv` distinction, and 2-glyph / 3-glyph encodings. |
| **Gaussian integers** | `GaussianIntegers.lean` | Pair ring `Z[i]` with chosen root `i^2 + 1 = 0`, conjugation, multiplicative norm, absence of `1/2`, and 2-glyph / 4-glyph encodings. |
| **Gaussian rational fractions** | `GaussianRationals.lean` | Fraction field `Frac(Z[i]) = Q(i)`, zero-divisor domain counterexample, nonzero division, denominator rationalization, canonical reduced representations, absence of `sqrt(2)` (`snGaussRat_no_sqrt_two`), `heron_step_residual`, and 2-glyph / 5-glyph encodings. |
| **Information & tower boundaries** | `ReportBoundary.lean`, `CarrierBoundary.lean`, `TowerPolicies.lean` | Six direct quotient/collision proofs, small-carrier swap-invariance controls, `CertifiedStage`, expression-retraction vs. forgetting separation, witness-carrying decoder clarification (`witness_carrying_image_has_decoder`), and explicitly scoped `SubsetSchedule` backlog controls. |
| **Optional examples** | `PacketContracts.lean`, `TowerProfiles.lean` | Separated packet/counter contracts (`LicensedLift`, 6-field string checks) and arithmetic tower profile wrappers (`zetaAt` as an arbitrary integer map, zero analytic/RH claims), imported only via `Anomalon.ANA001.Optional`. |

---

## 2. Core Principles & Separation of Commitments

### What `S(n)` and `MSS-N` Mean Here

`S(n)` names the problem of extending a symbol system across successive reporting demands under a declared policy, keeping three counts strictly separate:

1. **Number of distinct values/distinctions** required by the task.
2. **Number of distinct glyph types** in the permitted alphabet.
3. **Number of glyph occurrences** (word length) in an expression.

Because variable-length prefix coding allows unbounded natural numbers, integers, Gaussian integers, and canonical Gaussian rationals to be encoded injectively using only **2 glyph types**, extending a mathematical value carrier does not by itself force a larger alphabet. A positive fresh-glyph minimum holds only relative to a declared grammar, reader, capacity law (`cap(g) = g`), and comparison class of competing encodings.

### Three Visible Ledgers

1. **Host metatheory:** Lean `4.33.0` (`Init`-only; standard `propext` and `Quot.sound` only; `0 sorryAx`, `0 Classical.choice`, `0` custom axioms).
2. **Chosen representations:** `Tally`, `BalInt`, `SnGauss`, `SnGaussRat`, and declared encoders/decoders.
3. **Demands & comparison classes:** four-term first-report conditions, `HasCapacity cap`, `LawfulLift`, and structure-preserving maps.

### Key Substantive Boundaries Preserved

- **First admission needs its own transition rule:** Under `FirstReports`, all four terms constrain a supplied carrier to hold at least two distinct reports; `cm_fa_drop_report_only_singleton` isolates omission of the first reporting term in a one-element carrier while satisfying the other three terms. Separately, `empty_expr_no_lawful_lift_to_unit` shows that a total forgetting map cannot send an inhabited new expression space back to an empty old one at any glyph cost.
- **Consecutive construction vs. arbitrary repertoires:** `repCount_tower` and `not_mem_tower` depend on consecutive preserved admission; `{0, 1, 3}` already contains its own count (`3`), refuting any unrestricted self-counting growth claim.
- **Attained minimum vs. bridge scope:** `ch03_counting_forces_minimal_lift` attains cost `1` on the canonical `Fin (n+1) -> Fin (n+2)` stage under `cap(g) = g`, while bridging an arbitrary obstructed stage to that canonical repair remains explicitly open.
- **Algebraic sequence vs. analytic completion:** `N -> Z -> Z[i] -> Frac(Z[i]) = Q(i)` adds specific missing solutions (additive inverses, `i`, `1/2`), while `snGaussRat_no_sqrt_two` keeps `sqrt(2)` outside `Q(i)` and `heron_step_residual` establishes an exact algebraic identity (`(H(x))^2 - 2 = (x^2 - 2)^2 / (4 x^2)`) rather than convergence (witnessed by `x = 1/10 -> H(x) = 201/20`, where the residual grows from `199/100` to `39601/400`).

---

## 3. Cleanups & Substantive Corrections Recorded in Suite

1. **Removed clutter & broken stubs:** Excluded the duplicate legacy tower (`SnTower_legacy.lean`) and one-line unavailable import stub (`PrimitiveDifference(4).lean`), and replaced missing shadow-factorization dependencies with six direct self-contained proofs in `ReportBoundary.lean`.
2. **Repaired first-report omission witness:** Replaced the empty-carrier witness (which failed both reporting terms) with `cm_fa_drop_report_only_singleton`, failing only the initial report term.
3. **Replaced vacuous empty-stage premise:** Replaced the untenable starting-stage premise with `empty_expr_no_lawful_lift_to_unit`.
4. **Corrected three overbroad theorem names:** Renamed to `neg_one_not_in_tally_image`, `imaginary_unit_not_in_integer_image`, and `half_not_in_gaussian_integer_image` so names reflect carrier absence rather than general glyph impossibility.
5. **Clarified decoder & Heron explanations:** Marked input-carrying decoders explicitly (`witness_carrying_image_has_decoder`) vs. true quotient factorization (`ReportBoundary.lean`), and paired `heron_step_residual` with the `x = 1/10` residual-increase counterexample.

---

## 4. Verification Summary (Archive Receipt in `docs/ANA-001_Sn_Suite.zip`)

The packaged `verification/receipt.json` inside [`docs/ANA-001_Sn_Suite.zip`](docs/ANA-001_Sn_Suite.zip) records a `PASS` run under Lean `4.33.0` (`-DwarningAsError=true`):

| Check | Recorded Archive Result |
| --- | --- |
| Freshly compiled Lean modules | `14` passed (`12` substantive + `2` aggregates) |
| Explicit public source theorems audited | `416` (`201` empty axioms, `39` `propext`, `42` `Quot.sound`, `134` both) |
| Lean-generated non-private support constants audited | `492` (`908` audited total) |
| Private source theorems compiled | `35` |
| Custom module axioms / `sorryAx` / `Classical.choice` | `None found` |
| Exact finite Python check groups (`verify.py`) | `7` passed (including singleton omission & Heron `x = 1/10` counterexample) |

Note: [`lean4/`](lean4/lakefile.lean) now integrates the five `SnPresentation` modules formerly under `education/lean4/` (`SnSyntax.lean`, `SnCarrier.lean`, `SnTheorems.lean`, `SnOffImage.lean`, `MirrorWitnessTransport.lean`) together with [`SnArithmetic.lean`](lean4/SnArithmetic.lean) (relocated from `experiments/anomalon_cosmos/sn_arithmetic/`, which has been removed) and builds via `lake build` (`leanprover/lean4:v4.35.0`, `Init`-only, zero `sorryAx`, zero `Classical.choice`, zero custom axioms). [`code/`](code/.gitkeep) and [`code/test/`](code/test/.gitkeep) remain empty skeletons awaiting unpacked placement from [`docs/ANA-001_Sn_Suite.zip`](docs/ANA-001_Sn_Suite.zip).

---

## 5. Next Follow-Up Priorities (7 Open Questions)

Top three priorities highlighted for the next round (all 7 listed in [`docs/ANA-001_Sn.md`](docs/ANA-001_Sn.md) §11 and [`paper_claim_ledger.md`](paper_claim_ledger.md)):

1. **Define initial admission:** Construct a transition capable of admitting the first expression from an empty expression space and connect it to later refinement rules (without assuming an unchanged total forgetting map).
2. **Connect the counting obstruction to its actual repair:** Provide a transport theorem tying an arbitrary obstructed stage to the canonical repair stage, or reformulate the bridge cleanly for the canonical stage.
3. **Formalize competing grammar and reader policies:** Define rival encoders and readers explicitly so positive fresh-glyph lower bounds hold as theorems rather than representation examples.

---

## 6. Claim-Hygiene Summary

1. **What it supports:** Reorganization of the `ANA-001` `S(n)` suite into [`docs/ANA-001_Sn.md`](docs/ANA-001_Sn.md) and [`docs/ANA-001_Sn_Suite.zip`](docs/ANA-001_Sn_Suite.zip), relocation of the `S(n)` educational strand (`166` files) from `education/002_sn/` into [`education/`](education/README.md) alongside the folder scaffold here, recording five concrete mathematical/naming repairs and an archive verification receipt covering `14` Lean modules (`416` explicit public theorems, `0` custom/`sorryAx`/`Classical.choice`) and `7` finite Python check groups.
2. **What it does not support:** Derivation of `ANA-000` Pre-Genesis carriers from nothing, a general positive-glyph lower bound across unrestricted encodings, convergence of Heron iteration, analytic zeta claims, or unpacked execution inside [`code/`](code/.gitkeep) (not yet extracted from the zip).
3. **Narrowest defensible claim:** Under the declared host, carrier representations, and policy terms documented in [`docs/ANA-001_Sn.md`](docs/ANA-001_Sn.md), the packaged `ANA-001` archive preserves the repaired `S(n)` / `MSS-N` models, counterexamples, and arithmetic extension ladder with its scope boundaries intact inside [`docs/`](docs/ANA-001_Sn.md), [`lean4/`](lean4/lakefile.lean) builds the integrated 6-module `Init`-only Lake package (`SnSyntax`, `SnCarrier`, `SnTheorems`, `SnOffImage`, `MirrorWitnessTransport`, `SnArithmetic`), and [`education/`](education/README.md) houses the relocated educational `S(n)` corpus.
4. **Next test needed:** Extract/reconcile [`docs/ANA-001_Sn_Suite.zip`](docs/ANA-001_Sn_Suite.zip) into [`lean4/`](lean4/lakefile.lean), [`code/`](code/.gitkeep), and [`code/test/`](code/test/.gitkeep) (or link directly per project decision), run `verify.py --lean <lean>` locally, and tackle open Question 1 (initial admission transition).

## 7. A signed prime sum at modulus one

**Statement** The centered prime sum at modulus one is uniformly bounded for every real cutoff $u\ge0$. With $G(v)=e^{-v^2/4}/\sqrt{4\pi}$ the result is

$$
D(u)=\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}G(u-\log n)
-\int_1^\infty \frac{G(u-\log x)}{\sqrt x}\,dx,
\qquad \sup_{u\ge0}|D(u)|<\infty .
$$

**Holds On (Terms)** We use the zeta specialization of Alpöge’s proof of Dirichlet GRH, in Sernau’s compact edition (Lean `4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, endpoints `riemannHypothesis` and `riemannZeta_eq_zero_re` in `grh-compact/src/Main.lean`, standard axioms `propext`, `Classical.choice`, and `Quot.sound`). This classical analytic scope is separate from the archived §§1–6 `ANA-001` `S(n)` suite (`0 Classical.choice`). The imported conclusion places every nontrivial zeta zero on $\Re s=1/2$. The remaining analytic inputs are the Gaussian explicit formula and the classical zero count with multiplicity.

The arithmetic saving in the imported proof enters earlier. Two estimates of the same Gram covolume cancel a common height and give `star_inequality`, $m\,\mathrm{remainder}\le (\log b)^2\,\mathrm{budget}$. The choice of scale and an estimate on a window turn this into a one-sided bound $x^{-1/2+8\varepsilon}$ for the proof’s normalized `primeError` at all sufficiently large $x$, for its admissible parameters and $0<\varepsilon<1/100$. The analytic criterion converts that bound into nonvanishing to the right of $1/2$. We use its zeta consequence here. [Covolume comparison, scale and nonvanishing in Lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L117-L204)

**Discharges / Extends** Write each distinct nontrivial zero as $\rho=1/2+i\gamma$ with multiplicity $m_\rho$. The explicit formula gives, uniformly for $u\ge0$,

$$
D(u)=-\sum_{\rho}m_\rho e^{-\gamma^2}e^{i\gamma u}+O(e^{-u}).
$$

Each phase has modulus one. The number of zeros up to height $T$, counted with multiplicity at both signs, is $O(T\log(2+T))$ for $T\ge2$. Hence $\sum_\rho m_\rho e^{-\gamma^2}<\infty$, which gives the uniform bound. In particular $\int_N^{N+1}|D(u)|^2\,du=O(1)$ on **every** integer window $N\ge0$. The appendix derives the corresponding bounds for the signed additive shifts and the Möbius sum.

**Counterexamples / Excluded Scope** The laboratory’s independent route asks whether a direct estimate from the prime weights recovers boundedness without invoking the critical-line theorem. A finite divisor test cannot establish such an estimate.

countermodel: Beyond any finite set of probed primes, replace $\log p$ by $2^{-p}\log p$ at each power of $p$. All probed divisor identities survive, while the prime-only mass stays bounded.

obstructs: Agreement on finitely many probes cannot identify the genuine weights throughout an unbounded range of cutoffs.

**Lean / Rust / Receipt Pointers** Separate scope from the §§1–6 `S(n)` archive receipt above; the recorded Rust kernel comparison checks the five public critical-line endpoints against Mathlib (`propext`, `Classical.choice`, `Quot.sound`). The Gaussian formula and its window consequences are derived here in prose. [Checked theorem and terms](../../../../experiments/riemann_hypo/docs/grh-replay.md) · [Rust kernel receipt](../../../../experiments/riemann_hypo/docs/grh-rust-replay.json) · [Explicit formula, estimates and counterexamples](docs/signed_sum_audit.md)
