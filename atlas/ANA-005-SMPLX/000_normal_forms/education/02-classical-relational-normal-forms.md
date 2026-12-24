---
series: Simplex Normal Forms Archive
date: 2026-11-15
authority_effect: None
certified_implies_authorized: false
---

# Classical relational normal forms

## Abstract

The contracts whose ids begin with `nf.classical.` are the corpus's account of Codd, Boyce, Fagin, Date, and Darwen. Eleven of them are the only contracts that set `qualifies_as_true_normal_form: true`. This paper records the chain the wiki publishes, the reconstruction theorems the theory page names, and the narrow executable surface in this repository and in the Rust checker that later absorbed the Python predicates.

## 1. The chain

`wiki/Home.md` places these forms in the data-at-rest regime. The shape family in `identity.family` is wider: it also holds discrete Hodge normal form, Hodge canonical normal form, and minimal symbol system normal form. Those three are deferred to paper 06. The classical ids are these 14 contracts.

| ID | Short | Theory | Verification | Status | True NF | Excluded anomaly |
| --- | --- | --- | --- | --- | --- | --- |
| `nf.classical.0nf` | 0NF | established | executable | draft | no | none |
| `nf.classical.1nf` | 1NF | established | absent | active | yes | hidden nested structure / repeated groups / non-atomic attribute domains |
| `nf.classical.2nf` | 2NF | established | absent | active | yes | partial functional dependency of a non-prime attribute on a proper subset of a candidate key |
| `nf.classical.3nf` | 3NF | established | executable | active | yes | a non-prime attribute transitively dependent on a candidate key |
| `nf.classical.4nf` | 4NF | established | absent | active | yes | a non-trivial multivalued dependency whose determinant is not a superkey |
| `nf.classical.5nf` | 5NF | established | absent | active | yes | a join dependency that is not implied by the candidate keys |
| `nf.classical.6nf` | 6NF | established | executable | active | yes | a non-trivial join dependency, including independent properties of one key that can be projected apart and joined back |
| `nf.classical.bcnf` | BCNF | established | absent | active | yes | a functional dependency whose determinant is not a superkey |
| `nf.classical.dknf` | DKNF | established | absent | active | no | general integrity constraints not logically implied by domain constraints and key constraints alone |
| `nf.classical.eknf` | EKNF | established | absent | draft | yes | elementary key dependency anomaly where an elementary non-key determinant violates BCNF without elementary key attribute defense |
| `nf.classical.etnf` | ETNF | established | absent | active | yes | partial tuple redundancy under functional dependencies and full tuple redundancy under join dependencies in legal instances |
| `nf.classical.nf2` | NF2 | proposed | absent | draft | no | a hierarchical grouping that cannot be recovered after flattening, or a repeating group hidden in an undeclared scalar |
| `nf.classical.rfnf` | RFNF | established | absent | active | yes | redundancy from join dependencies whose superkey components do not cover the heading |
| `nf.classical.sknf` | SKNF | established | absent | active | yes | join dependencies with non-superkey components |

`0NF` is the raw carrier. `1NF` requires atomic scalar domains. `2NF` excludes partial dependence on a candidate key. `3NF` excludes transitive dependence of a non-prime attribute. `EKNF` sits between 3NF and BCNF as elementary-key form. `BCNF` requires every non-trivial functional dependency to have a superkey determinant. `4NF` moves from functional dependencies to multivalued dependencies. `ETNF` and `RFNF` address tuple essentiality and key-component redundancy. `SKNF` is the restricted fifth-normal-form reading. `5NF` is project-join normal form. `6NF` is the irreducible temporal or key-plus-one-attribute form as this corpus defines it. `DKNF` is domain-key normal form, which the theory page treats as the point where unrestricted constraints leave syntactic decidability. `NF2` is the nested, non-first-normal-form carrier and is marked draft.

## 2. BCNF, in the contract's own words

`normal_forms/nf.classical.bcnf.yaml` cites Boyce and Codd, 1974, *Recent Investigations in Relational Data Base Systems*. Its formal statement: a relvar is in Boyce-Codd normal form when every non-trivial functional dependency `X -> Y` has `X` as a superkey. The lossless-join pillar names Heath 1971 and a lexicographic tie-break on the attribute tuples `(X, Y)`. The dependency-preservation pillar is `not_always`. The witness is the heading `(S, J, T)` with `SJ -> T` and `T -> J`: the Heath split into `(T, J)` and `(S, T)` is lossless and drops `SJ -> T` as a constraint local to either component. Non-claims in that file include: BCNF does not by itself preserve every functional dependency; it does not certify a runtime repair without a cochain substrate; it does not imply authorization; it is unrelated to the quarantined Bell contextuality contract.

The wiki page `normal_forms/nf.classical.bcnf.md` repeats that quadrilateral and adds the street-city-zip worked case, where `zip -> city` and `zip` is not a superkey. Its terminal map sends Accept to Preserve, RejectNonSuperkeyDeterminant to Reject, and RequireDecomposition to Decompose. Required declarations are heading, candidate keys, superkeys, functional dependencies, and the relation predicate. Required evidence is empty. `verification_status` on this contract is `absent`.

## 3. What is implemented

Inside `simplex-normal-forms`, `normal_forms/README.md` says the mathematical predicates live in `normal_forms.domain` and that the surrounding modules are filesystem, SQLite, and YAML adapters. `docs/MVP_SELECTION.md` names `normal_forms/domain/relational.py` as the Armstrong-closure and 1NF–6NF module of the data-at-rest subsystem, together with a tableau chase. The studio route `POST /api/relational/normalize` in `web/app.py` is the public face of that workbench. `docs/PROJECT_STATUS.md` limits the browser compiler: it demonstrates functional-dependency lowering and one constructed subsumption comparison. It does not compile all 112 contracts.

The later PFP domain module `omega_engine_pfp/domain/bounded_contexts/mathematics/normal_forms/relational.py` no longer computes the closure itself. Its module docstring says the checks run in the native host action `relational_normal_form_evaluate`, implemented by `omega_solvers::cert_normal_forms`. A host refusal becomes `ValueError` with the host message. A missing host raises `NativeUnavailable`. The Rust file `cert_normal_forms/relational.rs` exposes `closure`, `check_1nf`, `check_2nf`, `check_3nf`, `check_bcnf`, `minimal_cover`, `project_dependencies`, `synthesize_3nf_bernstein`, `decompose_bcnf_tree`, and `check_dependency_preservation`. `relational_advanced.py` in the same PFP package is the Bernstein synthesis and BCNF tree surface, again as a caller of that host.

`omega_engine/crates_rs/auto_p/src/compiler/sql_normal_form.rs` is a different, narrower artifact. Its header says one checked AutoP profile is lowered through PTIR to SQLite, and that proof bodies are not mathematical evidence. It embeds a copy of `nf.classical.bcnf.yaml` and exposes `compile_sql_normal_form` and `verify_sql_normal_form`. The governance file `auto_p_compiler_sql_normal_form.contract.yaml` binds those symbols, sets `authority_effect: none`, and sets `evidence_ceiling: LocalReplay`. It does not own authority promotion.

## 4. Limits

Most classical contracts declare `verification_status: absent`. The classical contracts marked `executable` in the identity block are `nf.classical.0nf`, `nf.classical.3nf`, and `nf.classical.6nf`. An `executable` label is not, by itself, the list of functions in `relational.rs`. The techne developer skill still shows a sample BCNF document with `family: classical`, `theory_status: classical`, and `verification_status: verified`. The file `normal_forms/nf.classical.bcnf.yaml` in this repository says `family: shape`, `theory_status: established`, and `verification_status: absent`. The skill sample is not the contract.

## Sources

`wiki/Home.md`. `wiki/Theory-and-Cochain-Substrate.md`. `normal_forms/nf.classical.bcnf.md`. `normal_forms/nf.classical.*.yaml`. `normal_forms/README.md`. `web/app.py`. `docs/MVP_SELECTION.md`. `docs/PROJECT_STATUS.md`. PFP `relational.py` and `relational_advanced.py`. `cert_normal_forms/relational.rs`. `auto_p/src/compiler/sql_normal_form.rs`. `auto_p_compiler_sql_normal_form.contract.yaml`. `techne-code-normal-forms-developer/SKILL.md`.

---

## Classical proof obligations entered

AuthorityEffect: None. certified_implies_authorized: false.

Each row is a contract declaration. The declaration does not discharge the obligation. Atlas status is OPEN. chain.requires and chain.implied_by are a declared chain, not a depends_on edge. No theorem is added here.

| obligation id | contract id | declared obligation status | verification_status | one-line statement |
| --- | --- | --- | --- | --- |
| 1nf.set_semantics_and_domain_admissibility | nf.classical.1nf | theorem_shaped | absent | A 1NF relvar is a set of tuples over the declared scalar domains, with identity given by a candidate key. Domain scalarity is the schema's operator declaration. |
| 2nf.partial_dependency_elimination | nf.classical.2nf | theorem_shaped | absent | Membership is first normal form plus the absence of a non-prime attribute that depends on a proper subset of a candidate key. The Heath split on that dependency is lossless. |
| 3nf.zaniolo_membership | nf.classical.3nf | theorem_shaped | executable | Under functional dependencies, Codd's transitive-dependence condition and Zaniolo's superkey-or-prime condition define the same schemas. The Lean checker is_3nf_compliant implements the second condition on a caller-supplied list of non-trivial dependencies. |
| 4nf.fagin_multivalued_dependency_theorem | nf.classical.4nf | theorem_shaped | absent | Every non-trivial multivalued dependency has a superkey determinant. The Fagin split on a violating multivalued dependency is lossless. |
| 5nf.fagin_project_join_theorem | nf.classical.5nf | theorem_shaped | absent | Fifth normal form means every non-trivial join dependency implied by the constraints is logically implied by the candidate keys. The superkey component screen defines SKNF and is strictly weaker than 5NF. Constraints that are not join dependencies remain the subject of domain-key normal form. |
| 6nf.trivial_jd_characterization | nf.classical.6nf | theorem_shaped | executable | A relvar is in sixth normal form when every join dependency it satisfies is trivial. |
| bcnf.functional_dependency_superkey_condition | nf.classical.bcnf | theorem_shaped | absent | Every non-trivial functional dependency has a superkey determinant. The Lean theorem bcnf_implies_3nf shows that a list passing the Boyce-Codd checker also passes the third-normal-form checker. Dependency preservation across a decomposition is a separate obligation and can fail. |
| dknf.fagin_ultimate_normal_form | nf.classical.dknf | theorem_shaped | absent | Fagin's theorem: a schema in which every constraint follows from domains and keys has no insertion or deletion anomaly expressible by those constraints. Membership for an arbitrary constraint language is not a decision procedure. The source table's enclosure phrase names this consequence relation, not an algorithm that always produces the form. |
| eknf.subsumption_of_3nf | nf.classical.eknf | theorem_shaped | absent | Every relvar in EKNF is in 3NF, and every relvar in BCNF is in EKNF |
| etnf.between_4nf_and_5nf | nf.classical.etnf | theorem_shaped | absent | For functional and join dependencies, essential tuple normal form holds exactly when every implied non-trivial join dependency has at least one superkey component. Fifth normal form implies this form, and this form implies fourth normal form. Both inclusions are strict in the literature. This tree does not prove those inclusions. |
| nf2.nest_unnest_algebraic_isomorphism | nf.classical.nf2 | theorem_shaped | absent | On partitioned normal form, nest and unnest are inverse. Outside that class, unnest need not be inverted by nest. |

## No declared proof obligation

- nf.classical.0nf: proof_obligations is an empty list. theory_status established, contract_status draft, verification_status executable, qualifies_as_true_normal_form false. No definition.chain.
- nf.classical.rfnf: proof_obligations key is absent. theory_status established, contract_status active, verification_status absent, qualifies_as_true_normal_form true. definition.chain keys: requires, implied_by. Not an obligation and not a depends_on edge.
- nf.classical.sknf: proof_obligations key is absent. theory_status established, contract_status active, verification_status absent, qualifies_as_true_normal_form true. definition.chain keys: requires, implied_by, strict_gap_below. Not an obligation and not a depends_on edge.

## Disagreements

- src.classical.etnf_inclusion_verb. omega_engine_normal_forms/nf.classical.etnf.yaml says this tree does not prove those inclusions. omega_engine_normal_forms/nf.classical.etnf.md embeds this tree does not support those inclusions. Same obligation id, etnf.between_4nf_and_5nf.
- src.classical.wiki_native_implemented. Deep-dive Evidential Grade NATIVE IMPLEMENTED and a Verified-in cite appear in omega_engine_normal_forms/nf.classical.0nf.md, omega_engine_normal_forms/nf.classical.1nf.md, omega_engine_normal_forms/nf.classical.2nf.md, omega_engine_normal_forms/nf.classical.3nf.md, omega_engine_normal_forms/nf.classical.4nf.md, omega_engine_normal_forms/nf.classical.5nf.md, omega_engine_normal_forms/nf.classical.6nf.md, omega_engine_normal_forms/nf.classical.bcnf.md, omega_engine_normal_forms/nf.classical.dknf.md, and omega_engine_normal_forms/nf.classical.eknf.md. The cited tests/normal_forms paths are not in this checkout. Contract verification_status is executable only for nf.classical.0nf, nf.classical.3nf, and nf.classical.6nf, and absent for the other seven.
- Embedded canonical YAML replaces a guarantee word and was not given its own node. The polarity stays negative. omega_engine_normal_forms/nf.classical.3nf.yaml says preservation guarantee; omega_engine_normal_forms/nf.classical.3nf.md says preservation ensure under declared assumptions. omega_engine_normal_forms/nf.classical.4nf.yaml says is not guaranteed to remain expressible; omega_engine_normal_forms/nf.classical.4nf.md says is not ensured under declared assumptions to remain expressible. omega_engine_normal_forms/nf.classical.bcnf.yaml says not guaranteed by BCNF alone; omega_engine_normal_forms/nf.classical.bcnf.md says not ensured under declared assumptions by BCNF alone. omega_engine_normal_forms/nf.classical.eknf.yaml says drops that guarantee and does not guarantee runtime repair; omega_engine_normal_forms/nf.classical.eknf.md says drops that ensure under declared assumptions and does not ensure under declared assumptions runtime repair. omega_engine_normal_forms/nf.classical.etnf.yaml says Theorem 1.13 guarantees; omega_engine_normal_forms/nf.classical.etnf.md says Theorem 1.13 ensures under declared assumptions. omega_engine_normal_forms/nf.classical.rfnf.yaml says is not guaranteed; omega_engine_normal_forms/nf.classical.rfnf.md says is not ensured under declared assumptions.
- The canonical YAML embed matches the contract file for omega_engine_normal_forms/nf.classical.0nf.yaml, omega_engine_normal_forms/nf.classical.1nf.yaml, omega_engine_normal_forms/nf.classical.2nf.yaml, omega_engine_normal_forms/nf.classical.5nf.yaml, omega_engine_normal_forms/nf.classical.6nf.yaml, omega_engine_normal_forms/nf.classical.dknf.yaml, omega_engine_normal_forms/nf.classical.nf2.yaml, and omega_engine_normal_forms/nf.classical.sknf.yaml, and the matching wiki page of the same stem.

AuthorityEffect: None. certified_implies_authorized: false.
