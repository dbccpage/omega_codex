# prose bundle for atlas/archive/020_symmetric_groups_and_minimal_symbol_systems/docs

Part 1. Unique sources: 3.

## `atlas/archive/020_symmetric_groups_and_minimal_symbol_systems/docs/descriptions.md`

- original: `atlas/archive/020_symmetric_groups_and_minimal_symbol_systems/docs/descriptions.md`
- sha256: `92d9f98dde566b21490fb193f852c80cb4aca31c8ea3191cb8766da7475a04ca`
- words: 40

```markdown
# Description

This paper consolidates S(n) presentation towers and MSS-N obstruction calculus.
It develops finite demand accounting, report sufficiency, typed old-image recovery,
and chain-map retraction limits on cycle repair. Standalone Lean proofs and
deterministic Python tests formalize the preservation boundaries.

```

## `atlas/archive/020_symmetric_groups_and_minimal_symbol_systems/docs/references.md`

- original: `atlas/archive/020_symmetric_groups_and_minimal_symbol_systems/docs/references.md`
- sha256: `127c0018125414f5eb2b6cdf04fddc9c89f9176b2cc2c5c8ab9357e8f3394c60`
- words: 54

```markdown
# References

All imported source records and proofs are local to this repository.

- [Paper 000: Before the First Mark](../../finite_obstruction_calculus/genesis/paper.md).
- [Paper 002: The Witnessed Difference Programme](../../finite_obstruction_calculus/witnessed_difference_programme/witnessed_difference_programme.md).
- [S(n) Syntax Grammar](../code/grammar/sn.ebnf) and [MSS Grammar](../code/grammar/mssn.ebnf).
- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002.
- Saunders Mac Lane, *Categories for the Working Mathematician*, Springer, 1971.

```

## `atlas/archive/020_symmetric_groups_and_minimal_symbol_systems/docs/sn_predecessor_claim_ledger.md`

- original: `atlas/archive/020_symmetric_groups_and_minimal_symbol_systems/docs/sn_predecessor_claim_ledger.md`
- sha256: `e6e075190c6de2815dc0997bdecf3e1d34ec1fec0baded0aceb47bc64320c637`
- words: 262
- also_byte_identical:
  - `atlas/archive/020_symmetric_groups_and_minimal_symbol_systems/source_archive/000_sn/paper_claim_ledger.md`

```markdown
# Paper Claim Ledger: S(n) Tower Architecture

**Document:** `papers/000_sn/paper.md`  
**AuthorityEffect:** None.

| Claim ID | Section | Type | Formal Statement | Evidence / Check | Scope Boundary |
|---|---|---|---|---|---|
| `SN-C01` | Sec 1 | Proved Law | Mathematical realizations have zero authority to extend Genesis. | Two Boxed Laws | Metatheoretic invariant. |
| `SN-C02` | Sec 3.0 | Proved Theorem | S(0) ground state has proved inertia (`genesis_underivable`, `supply_no_op`). | Lean 4 proof kernel | Holds over void carrier $V_0 = \emptyset$. |
| `SN-C03` | Sec 3.1 | Proved Theorem | Renaming the lone mark does not alter presentation structure. | Permutation invariance | Subsingleton carrier. |
| `SN-C04` | Sec 3.2 | Proved Theorem | Admitting two marks without distinguishing forms leaves them observationally collapsed. | $S_2$ basis permutation | Requires explicit form to separate. |
| `SN-C05` | Sec 3.3 | Proved Theorem | Cost-2 floor theorem: minimum separation cost is strictly 2 items (1 form + 1 instance). | `cost1_insufficient_general` | Minima tied under $\mu_1$, unique under $\mu_2$. |
| `SN-C06` | Sec 3.4 | Proved Theorem | Automorphism orbit closure terminates at fixpoint with zero unresolved obstructions ($s_4 = 0$). | `terminal_all_separated` | Progress theorem holds. |
| `SN-C07` | Sec 3.5 | Proved Invariant | Endogenous demand halts at closure fixpoint (`OB-1`), requiring external continuation policy. | `engine.build_tree` | Token ingestion boundary. |
| `SN-C08` | Sec 3.6 | Proved Contract | Adjacent presentation stages relate via section lift $u_N$ and retraction down-map $r_N$. | `r_N(u_N(x)) = x` | Section/retraction, not involution. |

```
