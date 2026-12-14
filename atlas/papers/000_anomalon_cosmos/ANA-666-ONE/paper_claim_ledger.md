# ANA-666-ONE Claim Ledger

**AuthorityEffect:** None.

The working claims are ONE-SAY-01 through ONE-GRM-09 in [paper.md](paper.md). Status `HOST_CHECKED` means the named Lean theorem elaborated under `leanprover/lean4:v4.33.0` with `-DwarningAsError=true` and an empty axiom list, and the named Rust test passed under `cargo test --offline`. It does not mean the saying has a denotation.

| Claim ID | Statement | Status | Evidence | Unresolved |
| --- | --- | --- | --- | --- |
| `ONE-SAY-01` | `Consequence` has no constructor. An element would yield `False`. | `HOST_CHECKED` | `nothing_follows`; Rust `nothing_follows` | The theorem records the decision. It does not generate it. |
| `ONE-ENC-02` | In the twelve-reading class, each exposed list has length at least 2. Numeral and totality attain 2. | `HOST_CHECKED` | `exposure_at_least`, `exposure_attained`; Rust `exposed` | The two language tables are not diffed against each other. Outside the class the bound is silent. |
| `ONE-FLD-03` | Fieldless inhabitants are equal. The structure transports along `Unit`. | `HOST_CHECKED` | `fieldless_unique`, `fieldless_roundtrip`, `unit_roundtrip` | Uniqueness uses host equality, which the terms refuse as a reading of the saying. |
| `ONE-NUM-04` | Maps to `Nat` are constant, and the constants 0 and 1 differ. | `HOST_CHECKED` | `numerals_not_fixed`; Rust `const_zero`, `const_one` | None inside the host statement. |
| `ONE-IRR-05` | The two constant reports differ. An irreflexive relation has no related pair. | `HOST_CHECKED` | `reports_not_fixed`, `fieldless_no_irrefl_witness` | Does not re-elaborate `mark_no_witnessed`. |
| `ONE-EMP-06` | The fieldless structure is not `Empty`. | `HOST_CHECKED` | `fieldless_not_empty`, `HostMark.presentation_not_empty` | None inside the host statement. |
| `ONE-NXT-07` | Staying and continuing differ as maps. The ledger does not select either. | `HOST_CHECKED` | `continuation_not_fixed`, `fieldless_ledger_still_selects_neither` | The ledger can be edited by hand. |
| `ONE-MRK-08` | Local `Unit` presentation: unique token, no two cases, not `Empty`. | `HOST_CHECKED` | `HostMark.token_unique`, `HostMark.no_two_cases` | Does not import or rebuild Aleph. |
| `ONE-GRM-09` | The grammar list is two words. It is not the numeral reading. | `HOST_CHECKED` | `saying_uses_grammar`; Rust `saying_grammar` | None inside the host statement. |

## Historical rows from the other prompt

These rows belong to [docs/prior_lift_forget_manuscript.md](docs/prior_lift_forget_manuscript.md) and [docs/one_rule_fugu_ultra_v2.md](docs/one_rule_fugu_ultra_v2.md). The working manuscript does not adopt them. Their status is unchanged: external text, not elaborated here.

| Claim ID | Statement | Status | Evidence | Unresolved |
| --- | --- | --- | --- | --- |
| `ONE-C01` | An obstruction does not determine a unique minimum repair without supplied admissibility and direction. | `HISTORICAL_EXTERNAL` | `docs/one_rule_fugu_ultra_v2.md` | Not part of the present terms. Categories and carriers are refused there. |
| `ONE-C02` | Relative universal repair is an adjunction. | `HISTORICAL_EXTERNAL` | `docs/one_rule_fugu_ultra_v2.md` | Not elaborated. Outside the present terms. |
| `ONE-C03` | Effective-epimorphism descent criterion. | `HISTORICAL_EXTERNAL` | `docs/one_rule_fugu_ultra_v2.md` | Not elaborated. |
| `ONE-C04` | Observational equivalence as a largest invariant relation. | `HISTORICAL_EXTERNAL` | `docs/one_rule_fugu_ultra_v2.md` | Not elaborated. |
| `ONE-C05` | `Set` without the empty set has no left adjoint over the empty set. | `HISTORICAL_EXTERNAL` | `docs/one_rule_fugu_ultra_v2.md` | Not elaborated. |
