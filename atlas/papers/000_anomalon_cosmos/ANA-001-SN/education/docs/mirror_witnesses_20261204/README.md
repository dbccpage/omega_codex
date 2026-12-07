# Six mirror and witness-transport prompts

**Statement.** A local receipt reaches a second fibre through a law with the required implication direction. For sign characters on the units modulo 12, multiplicativity makes the agreement test at 1 and 5 equivalent to descent modulo 4. The module `MirrorWitnessTransport` proves these finite statements.

**Holds on (Terms).** Presentations have a supplied comparison and zero predicate. A negative comparison receipt and a reflexive zero receipt are separate inputs. A transport law is quantified over the relevant presentations. Boolean false encodes sign +1 and true sign -1. The four Boolean pairs encode residues 1, 5, 7 and 11. Their multiplication is checked against multiplication modulo 12.

**Discharges / Extends.** This supplements the S(n) exercises with kernel-checked receipt transport and finite character descent. It records six user-supplied prompts and independent API reruns through GPT-6.2 Astra at max effort and Fugu Ultra v2.0. The supplied Fugu Max answers and earlier commentary are review inputs. The Lean statements and finite checks determine the claims recorded here.

**Counterexamples / Excluded Scope.** A singleton with an always-nonzero comparison shows why a negative comparison alone needs reflexive-zero evidence to prove inequality. The table (+,+,+,-) passes the first fibre and fails the second under the same operation. Reflection preserves both {1/2} and {1/4,3/4}. These cases obstruct transferring identity, a fibre verdict or a critical-line conclusion without the additional law.

**Lean / Rust / Receipt Pointers.** [Lean module](../../../lean4/MirrorWitnessTransport.lean), [finite exact checks](../../code/check_mirror_witnesses.py), [verification receipt](verification.json), [API manifest](receipts.json), [exact prompts](prompts.md) and [supplied text](supplied_fugu_max.txt).

| Prompt | Checked conclusion | Premise carrying the result |
| --- | --- | --- |
| 1 | `presentation_ne_of_receipts` proves a≠b from the two receipts. | Substitution takes reflexive zero to the comparison contradicted by the negative receipt. Same-bearer identity needs its own relation. |
| 2 | The constant report reads visibility. Equal-report pairs obstruct side and person readers. | An additional observation needs the required outcomes and a justified channel. A single four-valued observation can distinguish all four states. |
| 3 | `character_single_comparison_iff_descent` proves the single-comparison criterion. | Multiplicativity supplies the same comparison law on both mod-4 fibres. |
| 4 | Reflection averaging is idempotent. Copies preserve variance. An antithetic reflected pair has zero averaged variance. | Distinctness, independence, cancellation and quantitative control require their respective premises. |
| 5 | `uniform_sign_agreement_iff` carries agreement between fibres. | The same coefficient works at every input. `same_operation_can_fail_uniformity` proves a common operation alone does not establish that coefficient. |
| 6 | `forward_receipt` transports P through P→Q. `reverse_negative_receipt` transports ¬P through Q→P. | Implication and negation suffice. The other directions stay open, with constructive truth-value countermodels. |

There are 16 sign-valued four-row tables. Eight satisfy first-fibre agreement. Four of those descend and four fail. All four multiplicative characters obey the uniform law. Exactly two descend, precisely those with chi(5)=+1. The Python command below exhaustively checks these counts.

The supplied Fugu Max answers contain useful calculations and several overextensions. Prompt 1 identifies presentations with their bearer after deriving inequality of presentations. Prompt 2 assumes every participant observation is reflection-invariant and restricts what one observation can return without a stated output bound. Its tap reader is assigned the person's identity by definition and needs an apparatus justification. Prompt 4 assigns a binary-branching rule without deriving it from an MSS specification. Its set and mass conventions differ, and its statistical conclusions require a covariance calculation. Prompt 5 treats one shared operation as enough to guarantee a shared coefficient. The hybrid sign table refutes that implication while preserving the first receipt and the same operation. The supplied earlier review already identifies several of these issues.

A camera illustrates one-way transport through deterministic postprocessing. Let P mean two raw pixel values agree, and Q mean their values after a fixed quantizer agree. Then P→Q. Distinct raw values can quantize to the same bin, so ¬P leaves Q open. A raw-equality receipt together with unequal processed outputs would refute this apparatus rule. This tests the apparatus law. It does not automatically identify the image's bearer.

The finite character result relates to primitive-character reduction in the Dirichlet GRH proof. The square-root saving additionally needs quantitative covolume, rank and index bounds for actual arithmetic lifts. Those bounds remain open for the proposed S(n) route. [Zero-symmetry argument](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/General/NumberTheory/ZeroSymmetry.lean) · [Square-root argument](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L90-L198)

Run from the repository root with the pinned Lean 4.35.0 toolchain and Python 3.

```sh
(cd atlas/papers/000_anomalon_cosmos/ANA-001-SN/lean4 && lake build SnPresentation)
python -B atlas/papers/000_anomalon_cosmos/ANA-001-SN/education/code/check_mirror_witnesses.py
```

The new logical receipt theorems use no axioms. The sign-transport and finite descent proofs report at most `propext` and `Quot.sound`. The verification receipt binds these checks to source digests. The API manifest records model identifiers, prompt hashes, statuses and usage. Full response objects are preserved losslessly as gzip files.

## Review of the rerun replies

The first Prompt 4 replies from both providers interpret MSS as Marcus–Spielman–Srivastava graph signing. That mathematical example introduces an external theorem and does not instantiate the repository's Minimal Symbol Systems. A contextual rerun supplies the exact S(6) and MSS-6 pages. The API manifest distinguishes those inputs and preserves both sets of replies.

Fugu Ultra's Prompt 3 calls a positive local zero receipt an absence of non-descent evidence. The receipt actually establishes local agreement. Multiplicativity then supplies the global law needed for descent, as the same reply later derives. The checked module makes both steps explicit.

For Prompt 6 the common operation is T(x)=5x modulo 12. Moving between the two mod-4 fibres uses multiplication by 7, which sends (1,5) to (7,11). The initial Fugu Ultra reply instead moves by 5, staying within one fibre. The initial Astra reply gives a valid general multiplicative-shift argument but its concrete example changes T. The contextual reruns and checked instantiation keep T=5 and use translation by 7 between the two fibres, retaining the original ratio comparison.

A constant report does not automatically supply a comparison on its quotient, or turn a negative presentation-comparison receipt into a positive identity receipt. Any new report comparison must be defined, with its own preservation theorem. Likewise the same physical operation need not act on every question by a single sign coefficient. These are explicit additional premises rather than consequences of naming the operation.

## Primitive right-half reduction and the first erasure experiment

MSS here means Minimal Symbol System, introduced in this programme to describe the minimum number of glyphs needed to describe a system before a lift is needed.

The critical-strip form of Dirichlet GRH is equivalent to absence of a primitive-character zero with 1/2 < Re(s) < 1. An imprimitive zero in the open strip passes to its primitive character at the same s. Every additional Euler factor is nonzero there because its nonconstant term has modulus at most p^(-Re(s)) < 1. A primitive zero to the left of 1/2 reflects to a zero of the inverse primitive character at 1-s. Gamma factors are nonzero in the open strip, and inversion preserves primitivity. Every off-line strip counterexample therefore supplies a primitive right-half counterexample. The converse follows because primitive characters are included among all characters.

The new theorem `no_counterexample_of_transport` verifies the constructive inference used here. A forward map carrying every bad A-witness to a bad B-witness, together with exclusion of every bad B-witness, excludes every bad A-witness. It uses no choice principle. The complex L-function identities in this application are inputs from the pinned upstream proof. That proof's `New.grh` establishes the stronger right-half-plane nonvanishing statement for all characters, with the pole exception, and raises the modulus to 18480q in its arithmetic construction.

For the proposed pre-bound erasure, compare bases (e1,e2) and (e1,e2+N*e1) of the same integer lattice. The change-of-basis matrix and its inverse both have integer entries and determinant one. The Gram matrix is [[1,N],[N,N²+1]], with determinant one, while the second vector has squared norm N²+1. `shear_gram_determinant` checks the determinant identity for every integer N. The Python check verifies explicit inverse matrices and examples with N up to one million.

Thus the lattice and covolume do not determine whether every vector of the chosen basis is short. The actual `short_forms` interface includes individual norm bounds and membership in specified translated images. Replacing those data by the lattice alone requires an existential short-basis certificate or a directly proved determinant estimate. The `IndexLe` determinant witnesses, rank deficit and common normalization also need preservation. The lower comparison uses an envelope valid at every conjugate of the same family. A lower bound at a single embedding would require an additional theorem. The interface `exists_family_covolumeSq_le` already packages a common independent family with controlled index and an all-conjugates covolume envelope. A reduction in proof dependencies beyond that interface has not been established in this slice.

The contextual Prompt 4 replies derive preservation of a protected readout through the stated lift. Their hypothetical quadratic budgets give displacement bounded by a constant times m^(-1/2). The pinned GRH argument bounds a different weighted remainder as 1/m, with m of order sqrt(x). An explicit arithmetic identification and compatible budget are needed to transfer either estimate.

## Model replies

| Input | Astra 6.2 max | Fugu Ultra v2.0 |
| --- | --- | --- |
| Prompt 1 | [Reply](responses/astra_1.md) | [Reply](responses/fugu_1.md) |
| Prompt 2 | [Reply](responses/astra_2.md) | [Reply](responses/fugu_2.md) |
| Prompt 3 | [Reply](responses/astra_3.md) | [Reply](responses/fugu_3.md) |
| Prompt 4, original wording | [Reply](responses/astra_4.md) | [Reply](responses/fugu_4.md) |
| Prompt 5 | [Reply](responses/astra_5.md) | [Reply](responses/fugu_5.md) |
| Prompt 6 | [Reply](responses/astra_6.md) | [Reply](responses/fugu_6.md) |
| Prompt 4 with repository context | [Reply](responses/astra_4_context.md) | [Reply](responses/fugu_4_context.md) |
| Prompt 6 with preceding setup | [Reply](responses/astra_6_context.md) | [Reply](responses/fugu_6_context.md) |
| Primitive reduction and basis erasure | [Reply](responses/astra_grh_erasure.md) | [Reply](responses/fugu_grh_erasure.md) |

The contextual inputs preserve the [actual Minimal Symbol System context](prompt_4_with_context.txt) and [targeted GRH erasure question](grh_erasure_prompt.txt). The [Prompt 6 context](prompt_6_with_context.txt) retains the earlier mod-12 setup. These are source-context follow-ups to the unchanged six prompts. Interpret each model reply together with the checked review above.

The targeted erasure input reproduces selected Lean source from `lsernau/grh-lean` at `72fead102f663d5c7a407964a13dc0cf9d977207`. Its [Apache 2.0 license](licenses/grh-lean/LICENSE) and [upstream notice](licenses/grh-lean/NOTICE) accompany that evidence. The source includes credits to Alpöge, Claude, Sernau, Anthropic and Mathlib.

The [pre-bound erasure audit](erasure_audit.md) records which predicates survive rebasing, the proposed restricted producer, and the remaining compilation and measurement obligations.
