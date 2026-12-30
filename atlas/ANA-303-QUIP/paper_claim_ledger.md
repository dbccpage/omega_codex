# QUIP Claim Ledger

**AuthorityEffect:** None. **Manuscript:** [paper.md](paper.md) 0.1.1. **Date:** 2026-12-30.

Labels: **PROVED** (Lean 4.35.0 with Mathlib v4.35.0, no `sorry`), **TESTED** (Rust or Python check on stated cases), **CITED**, **OPEN**.
"Standard axioms" means `propext`, `Classical.choice` and `Quot.sound`, as printed by `#print axioms` in [lean4/Quip.lean](lean4/Quip.lean).

| ID | Sec | Label | Statement | Evidence | Limit |
| --- | --- | --- | --- | --- | --- |
| QUIP-01 | 3 | PROVED | $\operatorname{Tr}(AB)^{n}=\operatorname{Tr}(BA)^{n}$ for $n\ge1$ | `trace_pow_gram`, standard axioms | Equality of nonzero eigenvalues follows in prose |
| QUIP-02 | 3 | PROVED | Diagonal purity is $\sum p_i^2$ | `purity_diagonal`, standard axioms | Real matrices |
| QUIP-03 | 3 | TESTED | Density entropy equals cluster entropy without partial overlap and differs with it | `tests/quip.rs`, `quip_pilot.rs` | Fixed small cases |
| QUIP-04 | 4 | PROVED | An invertible change of coordinates keeps the characteristic polynomial | `charpoly_conj`, standard axioms | Says nothing about meaning |
| QUIP-05 | 4 | PROVED | A global sign on a branch leaves its term unchanged | `branch_sign_invisible`, standard axioms | Relative signs inside one vector do matter |
| QUIP-06 | 4 | PROVED | Purity 1 can carry weight 0 on the right answer | `pure_and_wrong`, standard axioms | One explicit example |
| QUIP-07 | 5 | PROVED | Expected purity after a reply is at least the purity before | `expected_purity_ge`, standard axioms | Average only; real matrices |
| QUIP-08 | 5 | CITED | Expected entropy drop is nonnegative | Concavity of von Neumann entropy | Tested in Rust on fixed cases, not proved here |
| QUIP-09 | 6 | PROVED | Two camps exist iff every closed walk has an even sign sum | `two_camps_iff`, standard axioms | Yes/no claims only |
| QUIP-10 | 6 | PROVED | A grouping exists iff no contradiction lies inside a chain of agreements | `groups_iff`, `propext` and `Quot.sound` | Does not say which verdict is wrong |
| QUIP-11 | 6 | PROVED | Three mutually exclusive answers can be grouped but not split into two camps | `exclusive_triangle`, standard axioms | None |
| QUIP-12 | 7 | PROVED | A fact survives compression iff equal compressions have equal facts | `fact_survives_iff`, standard axioms | The reader exists; it need not be easy to compute |
| QUIP-13 | 7 | PROVED | A dropped negation cannot be recovered | `dropped_negation_unreadable`, `propext` and `Quot.sound` | Two-field model of a text |
| QUIP-14 | 8 | TESTED | The Rust procedures behave as described | `cargo test` in `omega_engine_v0` | The literal fact reader protects statements word for word and does not understand paraphrase |
| QUIP-15 | 4 | TESTED | The archived 28-dimensional state does not see a change of digits; 54 saved runs show no variation | Check script run on 2026-12-30, kept outside the repository | Archived code, not current code |
| QUIP-16 | 9 | OPEN | Density entropy beats cluster and diagonal entropy at spotting ambiguous prompts | Not run | The rule in Section 9 decides |
| QUIP-17 | 9 | OPEN | The full loop finds verified solutions with fewer tokens | Not run | None |
| QUIP-18 | 2 | OPEN | The combined loop is new | Several sources read only in part | No novelty is claimed |
