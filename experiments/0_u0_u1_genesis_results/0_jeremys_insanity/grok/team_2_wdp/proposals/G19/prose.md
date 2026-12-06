# G19 — five declarations, and no sixth name `WD2-T1`

AuthorityEffect: None. This packet does not add an alias, does not edit `fm/lean/FiniteDistinction.lean`, and does not edit the frozen WD2 ledgers.

The parties can check five declarations in namespace `Wd2` of `fm/lean/FiniteDistinction.lean`. Each one takes an observation, an update, and an alphabet.

| Declaration | Line |
| --- | --- |
| `related_refl` | 29 |
| `related_symm` | 41 |
| `related_trans` | 56 |
| `related_mono` | 72 |
| `related_stable` | 99 |

A search of that file for the declaration name `WD2-T1` returns no match. There is no sixth name `WD2-T1` to prove.

The frozen ledger row that uses the prose identifier `WD2-T1` already points at these five names. That row is `atlas/archive/001_witnessed_difference_programme/docs/01_substantiated/wd2_claim_ledger.md`, line 6. Its statement is that each \(R_n\) is an equivalence, that \(R_{n+1}\) is finer than \(R_n\), and that the first equality is permanent. The evidence cell names `related_refl`, `related_symm`, `related_trans`, `related_mono`, and `related_stable`. The prose identifier is a binder for those five declarations. It is not a Lean declaration beside them.

Other names live in the same file and in the same ledger. `related_observe_eq` is at line 446 of the active file. The ledger also binds `WD2-L1` and `WD2-T2` through `WD2-T6` to other declaration names. This packet does not say those declarations are absent, and it does not restate the supplied-profile horizon bound. It does not choose between the frozen census sentences. The quadrant, the bundled ledger, and the standalone ledger disagree about how much of that list is Lean. The five declarations above are the evidence for this packet, not a rewrite of those sentences.

Dropping the alphabet or the update changes the relation those theorems talk about. The parties are on terms only while observation, update, and alphabet stay in the binders.
