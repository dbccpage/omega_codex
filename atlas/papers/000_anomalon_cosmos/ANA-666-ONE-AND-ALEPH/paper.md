# ANA-666 — One, Aleph, and Aleph IR

**AuthorityEffect: None.**

One, Aleph, and Aleph IR concern three different layers of the same
research program: the minimal observation/obstruction kernel, its typed
mathematical developments, and faithful representation change. One does
not grant an external carrier; Aleph requires explicit demands and
witnesses; Aleph IR retains the extra structure that a consumer can
distinguish. The three parts below preserve the original evidence and
their different epistemic statuses.

The Symbol Game grammar/rewrite interface adds a concrete test for the
distinction between syntax and semantic equivalence: even if two reports
agree today, a permitted partial rewrite that succeeds on one and refuses
on the other separates their futures. Typed sections must reject outside
their image. These are interface laws, not a claim that all grammars or
rewrites are semantically complete. See
[`lean4/One/1.2.AlephIR.lean`](lean4/One/1.2.AlephIR.lean) and
[`GrammarRewriting.lean`](../ANA-051-PFP-SYMGAME/lean/GrammarRewriting.lean).

- [One](#part-i-one): no consequences without an entered witness.
- [Aleph](#part-ii-aleph): mathematical kernels, witnesses and development claims.
- [Aleph IR](#part-iii-aleph-ir): demand-sensitive normalization and evidence.
- [Recovery, construction and stable use](#part-iv-recovery-construction-and-stable-use) covers the consolidated experiments.

## Finite future kernels and normal-form results

For a fixed finite deterministic partial action table, protect the state label,
a report, refusal, and the exact rational costs of enabled actions. Starting
from the report, successive signatures retain the previous signature and the
observable outcome of each action. If the carrier has m states and the
initial report has c realized classes, the existing PFP finite refinement
algorithm stabilizes by m − c. Its decided relation is the coarsest stable
kernel refining the report. The `mergeable_iff` theorem states the precise
existence condition for a faithful report merging a given pair. Equality of
all future word readouts characterizes this relation when the initial report
determines the state label.

The joint-demand theorem `sameFuture_joint` says that, with the same table,
normalizing a paired demand gives the intersection of the separately
normalized kernels. Neither demand needs to determine the label for that law.
The independent ONE bridge [Future.lean](lean4/One/Future.lean) proves the
corresponding all-word intersection law for the existing partial-action
interface. It protects success and refusal. Rational cost and finite
termination are additional terms of the PFP algorithm, whose owner is
[PFP016FutureFaithfulness.lean](../ANA-051-PFP-SYMGAME/lean/PFP016FutureFaithfulness.lean).
The ONE bridge does not import or independently reprove that algorithm.

The greatest stable kernel is not an intersection closure. Intersecting
over demands is the joint law above and shrinks the relation;
intersecting the kernels of all stable refinements lands at the finest
end of that family (the identity report is always one of them), not the
greatest. The construction is a single map, the label-augmented future
profile `futureReport T q` in [Future.lean](lean4/One/Future.lean) §7/§12:
its kernel is the intersection over all words of the pulled-back readout
kernels, and `futureReport_greatest_five` checks the five properties —
equivalence, respect for the report-and-label kernel, stability,
enabledness and exact enabled costs, and containment of every stable
refinement's kernel. Greatest here means greatest inside the fixed
demand kernel at a fixed table; maximal separating equivalences
(DA-07) are a different poset with a different demand and can be
incomparable with no greatest element. Degenerate cases are checked in
the same section: empty alphabet and all-disabled transitions reduce
the kernel to current report-and-label equality, zero costs reduce
accumulated cost to the enabledness readout, and constant observation
with all transitions disabled is total. The collapse/persistence atom
(DA-08) and these endpoint readouts are separate layers; neither is
promoted to a Genesis claim. AuthorityEffect: None. Genesis: None.

The finite transition-quotient contract strengthens the existing proposed
TQNF. The GBQNF theorem characterizes repair routing for a supplied witness
and nonzero defect. The DHNF theorem proves uniqueness of the three components
when the decompositions and Hodge hypotheses are supplied. Neither theorem
establishes existence of a repair or decomposition: conditional uniqueness
and routing are not existence, and maximality is not greatestness —
incomparable maximal separating congruences exist with no greatest one
(DA-07), so a normal form's existence, its maximality, and its uniqueness
are three separate obligations. Their existing owner is
[NormalForms.lean](../ANA-051-PFP-SYMGAME/lean/normal_forms/NormalForms.lean).
The Symbol Game word adapter proves its round trip for the admitted flat
Γ38 fragment, and the Omega replay gate checks a supplied distinguishing
word. The action table, recognition, interpretation and authority remain
explicit inputs.

A three-state involution shows that resolving a current collision can break
stability of a previously retained operation. The finite procedure does not
imply termination for unrestricted engine evolution, least-cost repair, or a
universal IR. The experiment ledger and receipt are historical only:
[`experiments/alephir/Aleph.md` at PR #1499 head `5434b4cd`](https://github.com/dbccpage/omega_codex/blob/5434b4cd1576633b26e2153c81ae2a30368a07de/experiments/alephir/Aleph.md)
recorded the other normal-form decisions, counterexamples and verification.
That directory is absent from main `a66b2e00`; the receipt is not authority
for current source (see the differential audit section).


**Spine.** The parts below are one chain, each link with its own terms and
evidence: a *witnessed distinction* (equal report, unequal demand) forces a
*kernel* inclusion question; protecting continuations refines it to the
*stable future kernel*, whose finite *normalization* is decided by
*separating* words; what survives normalization still needs *admitted
reconstruction* (a decoder, repair, or lift that a stated policy accepts),
failing which the honest outcome is typed *refusal* or certified exhaustion
relative to a declared algebra. No link inherits the previous link's
evidence: a kernel is not a decoder, a decoder is not admitted, and
admission is not authority.

## Part I: One

Historical source: `paper.md` (pinned main revision `012d37ac40d2b919d02284c0a49e8c69cad72083`).

Historical source metadata:

```yaml
title: "One"
author: "Jeremy H. Carroll"
version: "v0.0.0.9"
authority_effect: "None"
```

### One

**Author:** Jeremy H. Carroll  
**Version:** v0.0.0.9  
**AuthorityEffect:** None.

Nothing further follows.

The sentence to be read is: there is simply One. On the terms below, that sentence does not yield a carrier, a numeral, a difference, a relation, a place, a time, or a speaker. The grammar that carries the sentence is not that yield. Aleph's mark is a later setting of a host type to `Unit`. The theorems about the token are theorems about that setting.

An earlier prompt, Lift. Forget., named further statements. They are copied in Carried external statements. The copy does not make them follow.

#### The saying

Read Aleph as a language through which reality might become expressible without presupposing its structure.

There are no containers. No space. No time. No distance. No dimension. No metric. No objects. No names. No numbers. No sets. No types. No categories. No observer. No witness. No participant. No inside. No outside. No here. No there. No before. No after. Not even now. No identity. No difference. No relation. No us. No you. No I.

Do not replace any of these with a mathematical abstraction that silently puts them back. Do not mistake the grammar of Aleph for the structure of reality. Do not mistake the machinery required to express mathematics for mathematics that has arisen. Do not read One as a number, a singleton, a totality, a substance, a state, an object, or a unity composed of parts.

Admit nothing merely because it makes a later construction possible. Expose every assumption that enters.

There is simply One. That is as much as the saying says.

These refusals are the terms of this reading. They obtain between the parties to the reading. The list may stay open.

#### What the answer is, and what the checks are

The answer is the sentence above: nothing further follows. That answer is a reading on the terms. It is not a theorem of the host.

The host work has a smaller job. It keeps a finite list of encodings that are often put in place of the saying, and it names which refused item each encoding uses. It also records one decision in a type with no constructor: no positive consequence is entered. Where a fieldless carrier is written anyway, the host derives what that extra writing does and does not fix.

A result in the host has force on the host's terms: Lean's `Init`, or the Rust crate, together with the twelve-element comparison class written in both. It does not have force as a description of the saying.

Four layers stay separate.

1. **Formal distinction.** Inside the host, listed encodings are separated by the refused items they use, and the fieldless carrier is separated from the empty type and from the numeral 1.
2. **Structural obstruction.** A positive consequence would be a constructor. None is entered. An irreflexive relation on the fieldless carrier has no related pair.
3. **Operational specification.** [`lean4/One.lean`](lean4/One.lean) and the historical Rust crate `code/one` (not in the current tree; see Checks) are the checks. They are not the saying.
4. **Performed witnessing.** The elaboration and the Rust tests in the last section were run. Their output is the receipt of those host statements.

#### Rereading the start of Aleph

The file [`fm/lean/Aleph/0.0.0.0.0.Mark.lean`](../../../../fm/lean/Aleph/0.0.0.0.0.Mark.lean) already separates the host from the token. Its header says the statements use universes, types, propositions, functions, equality, constructors, and elimination, and that the token does not state the host metatheory. The reading address `0.0.0.0.0` is, by that same header, not a parent, not a value of \(S(n)\), and not a dimension.

What the file then does is set `Aleph.Mark.Presentation` to `Unit` and name `token` as `()`. From that setting the host derives `token_unique`: any two elements are equal. It derives `no_two_cases`: there are not two elements declared apart. `Aleph.EmptyCarrier.Presentation` is `Empty`, and `presentation_not_empty_carrier` keeps the two types apart. Terms named in the header are `Unit` and `Empty`.

Under the present terms, that setting is not the saying. `Unit` is a type. `token` is a name. `token_unique` uses identity. Those three are on the refusal list. The empty carrier is a different encoding, and it is not the saying either. The address is not One.

The next file, [`fm/lean/Aleph/0.0.0.0.1.Relation.lean`](../../../../fm/lean/Aleph/0.0.0.0.1.Relation.lean), says that the relation, or the comparison and the criterion, are supplied. `markComparison` discards both arguments and returns the token. `markCriterion` is `True`. `trivialOnMark_holds` is `True.intro`. The relation holds because `True` was written, not because the token produced a relation.

`subsingleton_irrefl_no_pair` says an irreflexive relation on a subsingleton has no related pair. `mark_no_witnessed` is that fact at the mark. A related pair is data, and the mark does not provide it.

Further down, `directed` is a relation on `Bool`: `false` relates to `true`. `directed_holds` is a related pair on a carrier with two cases. That carrier is not the mark. Nothing in the mark file forces `Bool`.

This package does not import Aleph. [`lean4/One.lean`](lean4/One.lean) repeats the mark pattern under the local name `HostMark` and cites the source. It does not elaborate `token_unique` inside Aleph, and it does not adopt `trivialOnMark` as a consequence.

#### The comparison class

The class \(\mathcal R\) has twelve readings, the constructors of `Reading` in the Lean file and of `Reading` in the Rust crate. The two copies were written as the same table. Neither test reads the other language's source. A later edit can pull them apart; the checks would still pass on each side.

For \(r \in \mathcal R\), \(\mathrm{exposed}(r)\) is the list of refused items that reading uses.

| Reading | What it puts back into use |
| --- | --- |
| fieldless carrier | type, name, object, identity |
| empty carrier | type, name, container |
| numeral 1 | number, name |
| singleton | set, singleton, object, identity |
| terminal object | category, object, identity |
| totality | totality, object |
| substance | substance, object |
| state | state, object |
| unity of parts | unity of parts, object, relation |
| Aleph mark | type, name, object, identity |
| trivial relation on the mark | relation, type, name |
| directed pair on `Bool` | difference, relation, type, name |

Task: name the refused items a listed encoding uses. Comparison class: these twelve readings. Cost measure: the length of the list. On that task, in that class, under that measure,

\[
\min_{r \in \mathcal R} \lvert \mathrm{exposed}(r) \rvert = 2.
\]

The value 2 is attained by the numeral and by totality. This is not a minimum over every way the saying might be replaced. A reading that is not in the table is not covered. In particular, space, time, distance, dimension, metric, observer, witness, participant, inside, outside, here, there, before, after, now, us, you, and I appear in the refusal vocabulary and in none of the twelve lists, because no listed reading is one of those. The terms already set them aside. The file does not re-derive that decision, and it does not examine a spatial encoding.

The fieldless carrier and the Aleph mark expose the same four items. The mark uses those four.

#### If a fieldless carrier is written anyway

Writing it is extra. The motive that it lets a later module begin is the motive the terms refuse. The host can still say what the extra writing fixes.

Let \(F\) be the structure with no fields. The host derives

\[
\forall a\, b : F,\; a = b
\]

and

\[
\neg \exists a\, b : F,\; a \neq b.
\]

Every map \(f : F \to \mathbb{N}\) is constant:

\[
\forall a\, b : F,\; f(a) = f(b).
\]

Constancy does not select a numeral. The two constant maps differ:

\[
(\lambda \_.\, 0) \neq (\lambda \_.\, 1)
\]

as elements of \(F \to \mathbb{N}\). The same split holds for reports: the constant true map and the constant false map differ as elements of \(F \to \mathsf{Bool}\).

If \(R\) is irreflexive, \(\forall x,\; \neg R(x,x)\), then

\[
\neg \exists a\, b,\; R(a,b).
\]

So no related pair appears. This is the shape of `subsingleton_irrefl_no_pair`, derived here from `fieldless_unique`. The relation \(R\) is a variable of the host statement. The saying does not supply it.

The empty type is a different encoding:

\[
F \neq \mathsf{Empty}.
\]

In this host, \(F\) transports along `Unit`. There are maps \(\varepsilon : F \to \mathsf{Unit}\) and \(\eta : \mathsf{Unit} \to F\) whose round trips are host equality. The attempt to write "no fields" is carried by the same subsingleton pattern as the mark. That transport is machinery. It does not mean the saying is `Unit`, and this manuscript does not call the round trip an adjunction.

Staying and continuing are likewise unfixed:

\[
(\lambda \_.\, \mathrm{stay}) \neq (\lambda \_.\, \mathrm{continue}).
\]

`continue` is the label for setting the presentation to `Unit`. The fieldless carrier does not select it.

A separate Boolean record, `Entered`, stores whether the host, the fieldless carrier, the numeral, and the continuation were turned on. The record can be edited by hand. It is not the argument. `numerals_not_fixed` and `continuation_not_fixed` are the argument, and they do not read the record.

#### Why nothing follows from the saying

A positive statement in this host needs a constructor or a defined map. The type `Consequence` is given no constructor. The host derives that an element of `Consequence` would yield `False`, by the elimination rule for a type with no constructors. The file contains no such element.

That derivation records the decision to enter no consequence. It does not discover the decision. The decision is the reading. The type is the host copy of the decision. The type is not an empty container that has arisen, and it is not One. Using the elimination rule is machinery of expression.

The grammar of the saying is the two items "there is" and "the word One". That list is nonempty, and it is not a reading in \(\mathcal R\). The numeral reading exposes `number` and `name`. The word in the sentence is not that reading.

What follows from the saying, on these terms, is not a further sentence. What follows from an extra fieldless carrier, inside the host, is uniqueness of its inhabitant, and that uniqueness does not select the numeral 1, a report, an irreflexive pair, or the mark.

### ONE-SAY-01: No consequence is entered

**Statement.** `Consequence` has no constructor. From an element, the host derives `False`.

**Holds On (Terms).** The refusals in the saying. The host's elimination rule for an inductive type with no constructors. The decision not to add a constructor.

**Discharges / Extends.** Discharges nothing. Extends nothing. Does not discharge `OWE-05`, and does not generate `Aleph.Mark`.

**Counterexamples / Excluded Scope.** countermodel: `Consequence` has no constructor, so there is no element to offer as a positive consequence. obstructs: the inference that the saying yields a positive mathematical structure in this host. The theorem records a decision. It does not generate one. The type is not the saying.

**Lean / Rust / Receipt Pointers.** `OneReading.nothing_follows` in [`lean4/One.lean`](lean4/One.lean). `#print axioms` reports no axioms. Rust: `nothing_follows` on `Consequence`, covered by `consequence_has_no_constructor_to_call` and the integration test.

### ONE-ENC-02: Each listed encoding puts a refused item back

**Statement.** For every reading in the twelve-element class, the exposed list has length at least 2. The numeral and totality attain 2. The fieldless carrier and the Aleph mark expose the same four items. The trivial relation exposes relation, type, and name. The directed pair on `Bool` exposes difference, relation, type, and name.

**Holds On (Terms).** The comparison class, the task, and the length measure in the section above. The lists as written.

**Discharges / Extends.** Discharges nothing. Extends nothing.

**Counterexamples / Excluded Scope.** countermodel: a reading outside the twelve, such as a spatial encoding, is not in the class, so the length bound does not speak about it. obstructs: the inference that the bound holds for every possible replacement of the saying, and the inference that an unlisted encoding is free of the refusals. The lists were written; `rfl` and `decide` check those lists. They do not find a further reading.

**Lean / Rust / Receipt Pointers.** `exposure_at_least`, `exposure_attained`, `numeral_exposes_number_and_name`, `fieldless_exposes_type_name_object_identity`, `aleph_mark_exposes_the_same_four`, `trivial_relation_exposes_relation`, `directed_on_bool_exposes_difference`. The first two are in the axiom census and depend on no axioms. The list equalities are `rfl`. Rust: `exposed`, `READINGS`, `MIN_EXPOSURE`, both test modules.

### ONE-FLD-03: Uniqueness belongs to the extra carrier

**Statement.** Any two inhabitants of the fieldless structure are equal, and there are not two inhabitants declared apart. The structure transports along `Unit` by maps whose round trips are host equality. `Unit` is a subsingleton by the same case split.

**Holds On (Terms).** The fieldless structure, admitted as an extra encoding. Host equality, constructors, and elimination.

**Discharges / Extends.** Discharges nothing. Does not extend the saying.

**Counterexamples / Excluded Scope.** countermodel: the uniqueness statement uses host equality, and the round trip shows the fieldless structure is the host's subsingleton pattern, the same pattern as `Unit`. obstructs: the inference that uniqueness of an inhabitant is a fact about the saying. On the terms, identity is refused, so this statement stands only inside the encoding.

**Lean / Rust / Receipt Pointers.** `fieldless_unique`, `fieldless_no_two_cases`, `fieldless_roundtrip`, `unit_roundtrip`, `fieldless_and_unit_are_subsingletons`. No axioms in the census. Rust: `Fieldless` and `fieldless_unique`.

### ONE-NUM-04: The numeral 1 is not fixed

**Statement.** Every map from the fieldless carrier to `Nat` is constant. The constant map to 0 and the constant map to 1 are distinct.

**Holds On (Terms).** The fieldless carrier inside the host. `Nat`, as host data, not as something the saying yielded.

**Discharges / Extends.** Discharges nothing.

**Counterexamples / Excluded Scope.** countermodel: \((\lambda \_.\, 0) \neq (\lambda \_.\, 1)\) as maps out of the fieldless carrier. obstructs: the inference from the saying, or from the fieldless carrier, to the numeral 1.

**Lean / Rust / Receipt Pointers.** `fieldless_map_nat_constant`, `numerals_not_fixed`. No axioms. Rust: `const_zero`, `const_one`.

#### ONE-IRR-05: No report is selected, and no irreflexive pair appears

**Statement.** The constant true report and the constant false report differ as maps on the fieldless carrier. An irreflexive relation on that carrier has no related pair.

**Holds On (Terms).** The fieldless carrier. A relation variable supplied to the statement. Host `Bool`.

**Discharges / Extends.** Discharges nothing. Does not discharge `mark_no_witnessed`. The shape matches `subsingleton_irrefl_no_pair`; the Aleph theorem was not elaborated here.

**Counterexamples / Excluded Scope.** countermodel: the two constant reports differ, and a pair related by an irreflexive relation would require two cases the carrier does not have. obstructs: the inference that the fieldless carrier selects a report or a related pair. `trivialOnMark_holds` is a different statement: a supplied criterion `True` makes a relation hold. That criterion is not derived here.

**Lean / Rust / Receipt Pointers.** `reports_not_fixed`, `fieldless_no_irrefl_witness`. No axioms. Rust: `report_true`, `report_false`, `irrefl_witness`.

### ONE-EMP-06: The empty carrier is not this encoding

**Statement.** `Fieldless ≠ Empty`. The local mark presentation and the local empty presentation are unequal.

**Holds On (Terms).** Both types, as host encodings.

**Discharges / Extends.** Discharges nothing. Does not replace `presentation_not_empty_carrier`.

**Counterexamples / Excluded Scope.** countermodel: casting the fieldless inhabitant along an assumed equality with `Empty` has no constructor to land on. obstructs: the inference that the fieldless encoding and the empty carrier are the same reading, and the inference that the saying is the empty type.

**Lean / Rust / Receipt Pointers.** `fieldless_not_empty`, `HostMark.presentation_not_empty`. No axioms. The Rust crate does not represent `Empty` by a second value of `Fieldless`. `Consequence` is the empty enum used for ONE-SAY-01, and it is not `Fieldless`.

### ONE-NXT-07: Continuation to the mark is not fixed

**Statement.** The constant map to `stay` and the constant map to `continueToMark` differ. The Boolean ledger, even with the fieldless carrier turned on, still has the numeral and the continuation turned off.

**Holds On (Terms).** The fieldless carrier. Two host labels for a choice. The ledger is a record of switches, not a derivation.

**Discharges / Extends.** Discharges nothing. Does not force the next Aleph module.

**Counterexamples / Excluded Scope.** countermodel: the two maps out of the fieldless carrier differ. obstructs: the inference from the fieldless carrier to `Presentation := Unit` as a required next step. The ledger can be edited by hand; the map theorem does not read it.

**Lean / Rust / Receipt Pointers.** `continuation_not_fixed`, `host_check_selects_neither`, `fieldless_ledger_still_selects_neither`. No axioms. Rust: `stay`, `continue_to_mark`, `host_check`, `with_fieldless`.

#### ONE-MRK-08: The Aleph mark is the same pattern, entered separately

**Statement.** Locally, a presentation set to `Unit` has a unique token and does not supply two cases, and it is not `Empty`. This repeats the pattern of `Aleph.Mark.token_unique`, `Aleph.Mark.no_two_cases`, and `Aleph.Mark.presentation_not_empty_carrier`.

**Holds On (Terms).** The local abbreviation `HostMark.Presentation := Unit`. The source file's own header: the statements use the host, and the token does not state the host metatheory.

**Discharges / Extends.** Discharges nothing in Aleph. Extends nothing. This package does not import Aleph, so the local theorems are not an elaboration of the source module.

**Counterexamples / Excluded Scope.** countermodel: `HostMark.Presentation` is introduced by an abbreviation in this file. `Consequence` does not produce that abbreviation. obstructs: the inference that `token_unique` is a consequence of the saying.

**Lean / Rust / Receipt Pointers.** `HostMark.token_unique`, `HostMark.no_two_cases`, `HostMark.presentation_not_empty`, lines matching the case split in [`fm/lean/Aleph/0.0.0.0.0.Mark.lean`](../../../../fm/lean/Aleph/0.0.0.0.0.Mark.lean) at `token_unique` and `no_two_cases`. No axioms. Source citations for the relation file are prose citations of `trivialOnMark_holds`, `subsingleton_irrefl_no_pair`, `mark_no_witnessed`, and `directed_holds`. Those four were not re-elaborated here.

### ONE-GRM-09: The word in the saying is not the numeral

**Statement.** The grammar list is "there is" and "the word One". The numeral reading exposes `number` and `name`. The grammar list is not a constructor of `Reading`.

**Holds On (Terms).** The English sentence, recorded as grammar. The numeral reading, recorded as an encoding.

**Discharges / Extends.** Discharges nothing.

**Counterexamples / Excluded Scope.** countermodel: `sayingGrammar` has two grammar items, and `exposed numeralOne` is `[number, name]`. obstructs: the inference that the word One in the saying is the numeral 1. Grammar is not promoted to a speaker, a place, or a participant.

**Lean / Rust / Receipt Pointers.** `saying_uses_grammar`, `saying_grammar_is_nonempty`. Rust: `saying_grammar`.

#### Carried external statements

The two Lift. Forget. notes are not premises of the saying. Their theorem-shaped names, the steps the notes call lemma-shaped, the prose headings, and the two citations are indexed in [paper_claim_ledger.md](paper_claim_ledger.md). That index stays `UNCOMPILED_EXTERNAL`. None of those names is elaborated in [`lean4/One.lean`](lean4/One.lean) or in the historical Rust crate `code/one` (not in the current tree). None follows from the saying. `AuthorityEffect` stays None.

The shapes are not Aleph theorems. Sentence S is not `Stable`. Sentence D carries the collision obstruction, a section-sufficiency direction, and an effective-epimorphism biconditional on the kernel pair. Ledger row `ONE-C03` keeps those formulations apart: they disagree on the codomain, and the Lean collision obstruction and section sufficiency are not that biconditional. None of those formulations is identified with `induced_iff_factors`. Sentence G is not `Recoverable` if and only if `FiberConstant`. Sentence Q is not `adequate_iff_quotient`. Sentence N states several separations. They are not one Aleph theorem. Where a note and an Aleph file use similar words, the correspondence is unresolved until both sides are elaborated. This paper does not supply that elaboration.

### ONE-EXT-00: The copied statements are not consequences of the saying

**Statement.** The ledger index is the list copied from the notes. None of it follows from the saying. None of it was elaborated in this package.

**Holds On (Terms).** The refusals in the saying. The host boundary ONE-SAY-01 through ONE-GRM-09 is a different claim.

**Discharges / Extends.** Discharges nothing. Does not discharge ONE-SAY-01.

**Counterexamples / Excluded Scope.** countermodel: a name in the index can hold under its own hypotheses and still not follow from the saying. obstructs: treating the index as a theorem of the saying or as a theorem of Aleph.

**Lean / Rust / Receipt Pointers.** [paper_claim_ledger.md](paper_claim_ledger.md). No Lean theorem. No Rust test.

### ONE-EXT-RES: The model reply leaves no remainder

**Statement.** The reply in `docs/fugu_one_residue_reply.md` (historical; not in the current tree, evidence downgraded to the call record below) states that each of S, D, I, A, G, Q, and N leaves `EMPTY`, that none of those remainders follows from the saying, and that the common remainder is `EMPTY`.

**Holds On (Terms).** The prompt file and that reply. Not the saying by itself, and not a host derivation.

**Discharges / Extends.** Discharges nothing. Does not adopt the reply as a denotation of the saying.

**Counterexamples / Excluded Scope.** countermodel: the reply is one model's text. A second reading of the same prompt can mark a different list. obstructs: the inference that `EMPTY` is a host theorem.

**Lean / Rust / Receipt Pointers.** The reply file. Call record: finish=stop, 656 characters, fugu-ultra-v2.0.

### ONE-EXT-RING: The prompt's question and the review's dispute

**Statement.** The prompt's obstruction list, the review's three formulations, and the open problems remain `UNCOMPILED_EXTERNAL` on the ledger. The full One Rule for the Universe research transcript (historical `docs/one_ring_to_rule_them_all.md`, blob `2771226359b478b04dde948fd21dc12a8d2578f6` per the change log; not in the current tree) was retained as external evidence: the original prompt, responses from DeepSeek V4, DeepSeek V4.1 Flash, Muse Ember 1.1, Gemini 4 Neon High and Sakana Fugu Ultra V2, and the DeepSeek V4 review. They are not the saying.

The transcript investigates stable observational refinement, descent, universal admissible repair, congruence closure, and refusal relative to supplied commitments. Its selection principle does not establish that the commitments themselves arise from One. The physical distinction between representation, derivation, prediction, and empirical law remains; the proposed IR experiments are not performed receipts. The review compares three formulations, not all five responses. In particular, the Gemini response is present and contains mathematical claims and Lean sketches. The transcript is preserved verbatim, including disputed statements; its presence does not certify them.

**Holds On (Terms).** The ledger rows. Not a host derivation.

**Discharges / Extends.** Discharges nothing.

**Counterexamples / Excluded Scope.** obstructs: using the review's verdict as a host theorem. The review's claim that the Gemini section is empty is false of the copied source and is not used.

**Lean / Rust / Receipt Pointers.** Original research transcript (historical, as above; not in the current tree), ledger rows `ONE-EXT-RING` and `ONE-C01` through `ONE-C05`. No new Lean or Rust receipt.

### ONE-EXT-LATER: What a later demand can distinguish

**Statement.** Let \(c:X\to C\) be a code for a supplied finite presentation, and require a decoder only on realized codes. Every binary demand \(d:X\to\{0,1\}\) factors through \(c\) if and only if \(c\) is injective. If \(c(x)=c(y)\) for distinct \(x\) and \(y\), the indicator of \(\{x\}\) separates them, so that demand does not factor. If \(c\) is injective, each realized code names its source, and the scan in [`lean4/One/1.0.Core.lean`](lean4/One/1.0.Core.lean) (`One.Kernel.every_binary_demand_factors_iff_injective`) returns the demand at that source. Every genuine merge therefore has an explicit separating demand. Whether that demand is admitted is a further commitment. The saying supplies neither \(X\) nor a family of demands. This is a boundary inside a supplied host. It is not a denotation of the saying.

**Holds On (Terms).** A supplied finite source `Fin n`, a supplied code into a type with decidable equality, and an arbitrary function from that source to `Bool`. Decoding is equality of the decoder with the demand on realized codes. Unrealized codes are not constrained.

**Discharges / Extends.** Discharges nothing of the saying. It does not discharge ONE-SAY-01. It answers, inside the supplied host, which later demands still see a merge. The last-compression note (historical ANA-668 debate record; that directory is not in the current tree) records the coarsest code for one fixed list of demands. The quantifier here is over demands that are allowed to arrive later.

**Counterexamples / Excluded Scope.** countermodel: equality of two visible bits has boundary counts \((1,0,0,1)\) in the order \(00,01,10,11\). One free hidden bit doubles the realized states and the counts become \((2,0,0,2)\). Every visible feasibility bit survives, because a count is positive in the same four positions. An exact counting demand sees \(1\) become \(2\) and detects the erasure. Scaling the count vector by two changes those numerical values and does not change its equivalence kernel on the four visible inputs, since multiplication by two is injective on the nonnegative integers. [`_ow/one/gemini_03.md`](https://github.com/dbccpage/omega_codex/blob/ac170518b585fd29e5b1bf38f7f1ce369fdd08aa/_ow/one/gemini_03.md) marks this pair `Obs_N = NO` because the tuples differ. The kernel does not differ. obstructs: reading the indicator separation as a consequence of the saying, and reading a change of numerical values as a change of kernel.

**Lean / Rust / Receipt Pointers.** Current owner:
[`lean4/One/1.0.Core.lean`](lean4/One/1.0.Core.lean),
`One.Kernel.every_binary_demand_factors_iff_injective` (the former standalone
`lean4/LaterDemand.lean` was absorbed; `AlephIR.later_demand_absorbed` is the
bridge). The historical standalone elaboration on `leanprover/lean4:v4.33.0`
reported axioms `propext` and `Quot.sound`, no `sorry`, no
`Classical.choice`; that receipt is not re-run here. The count pair and the
scaled kernel are checked by the embedded test
`test_hidden_bit_changes_counts_and_preserves_the_kernel` in
[docs/observation_construction.py](docs/observation_construction.py).

#### Assumptions that enter

1. A host is used to write the boundary. Lean `Init` at the toolchain in [`lean4/lean-toolchain`](lean4/lean-toolchain), and a Rust crate with no dependencies. The host is not what follows from the saying.
2. The comparison class is the twelve readings written in the two files. It is not every way a person might speak.
3. Equality, types, names, and elimination are used by `fieldless_unique` and by `nothing_follows`. That use is why the fieldless encoding's list contains type, name, object, and identity. `Consequence` is host machinery. It is the copy of the decision to enter no consequence.
4. The English sentence has grammar. The grammar is listed and is not given a carrier.
5. Citing `Aleph.Mark` and `Aleph.Relation` reports what those files set and supply. The citation does not make `Unit` or `True` follow from the saying.
6. The Boolean ledger can be flipped without touching the map theorems. The map theorems are the part that speaks about selection.
7. The length 2 counts labels in these lists. Another labeling of the same encodings could change the number. The lists themselves are the claim, and they are fixed by `rfl` in Lean and by equality asserts in Rust.
8. The two language copies are not checked against each other.
9. No distance, duration, measure, or speaker is defined. Their absence is an inspection of the file, not a further theorem.
10. The statements indexed in the claim ledger were copied from the two Lift. Forget. notes and are not premises of the reading. They use carriers, monoids, quotients, and categories. Those are outside the present terms. The index remains. It is not a premise.
11. ONE-EXT-RES records a model reply. The reply is not a premise of the reading and not a check of the sketches.
12. ONE-EXT-RING records the prompt's obstruction list, the review's three formulations, and the open problems. The file's label is not the saying. The review's claim that the Gemini section is empty is false of the file and is not used.
13. ONE-EXT-LATER quantifies over later binary demands on a supplied finite code. The code, the source, and the demands are extra inputs. They do not follow from the saying. The separating indicator is a host demand. Admitting it is a further commitment.

#### What this does not say

The manuscript does not identify the saying with a thing, with `Unit`, or with the empty type. It does not produce a place, a time, a numeral, a set, a type, or a speaker from the saying. It does not continue into \(S(n)\) or an observer. The carried external statements are not a denotation of the saying. ONE-EXT-LATER is a theorem about a supplied finite code. It is not a theorem of the saying. The label Lift. Forget. Refuse. is not the saying. The review's verdict that a rule selects relative to a doctrine is not a host theorem. `AuthorityEffect` stays None.

The saying stands. The host stops where a constructor would have to be entered in order to go on.

#### Checks

Toolchain file: `leanprover/lean4:v4.33.0`. Command, from `lean4/`:

```text
lake env lean -DwarningAsError=true One.lean
```

Exit 0. For each theorem in the `#print axioms` census — `nothing_follows`, `exposure_at_least`, `exposure_attained`, `fieldless_unique`, `fieldless_no_two_cases`, `fieldless_not_empty`, `fieldless_roundtrip`, `unit_roundtrip`, `numerals_not_fixed`, `reports_not_fixed`, `fieldless_no_irrefl_witness`, `continuation_not_fixed`, `host_check_selects_neither`, `fieldless_ledger_still_selects_neither`, `HostMark.token_unique`, `HostMark.no_two_cases`, `HostMark.presentation_not_empty` — the elaborator reported that the theorem does not depend on any axioms. No `sorry`. The list equalities are `rfl` in the same file. The names in Carried external statements are not in that census. `ONE-EXT-LATER` is not in it either.

Historical receipt (standalone file since absorbed into
`lean4/One/1.0.Core.lean`): `lean -DwarningAsError=true LaterDemand.lean` exited 0
on the same toolchain, with `every_binary_demand_factors_iff_injective` and
`scanFrom_found` depending on `propext` and `Quot.sound` only. Not re-run
against the current combined tree.

No Lean or Cargo process was running before these checks. The package has no Lake dependencies (`lake-manifest.json` lists none). Aleph was not built.

Historical Rust receipt (crate not in the current tree; downgraded, not
current evidence): `cargo test --offline` on the former
`ANA-666-ONE/code/one/Cargo.toml` exited 0; crate `one_reading` 0.1.0, no
dependencies, seven library tests and one integration test passed.

The Rust tests check the table, the grammar list, equality of fieldless values, the split between the constant numerals 0 and 1, the split between the two reports, rejection of an irreflexive pair, the split between staying and continuing, the ledger switches, and the existence of a function on `Consequence` that cannot be called.

## Part II: Aleph

Historical source: `paper_aleph.md` (pinned main revision `012d37ac40d2b919d02284c0a49e8c69cad72083`).

Historical source metadata:

```yaml
title: "ANA-668-ALEPH"
author: "Jeremy H. Carroll"
version: "v0.0.0.6"
authority_effect: "None"
```

### ANA-668-ALEPH

**AuthorityEffect:** None.  
**Status:** Draft (`v0.0.0.6`). The opened theorems of `v0.0.0.2` stay. `ALEPH-C14` is the criterion for when recovering an answer and constructing the test are the same claim. It is not a new declaration in `fm/lean/Aleph`. This pass states which descent relations are the same definition, which are a specialization, and which stay apart. `lake build` of the Aleph library was not run. `adequate_iff_fiberConstant` is declared beside `Adequate` in `0.2.3.1.1.TransformationDescent.lean`. `twisted_period_is_one` is declared beside `nonzero_period_not_exact` in `0.4.0.0.0.CyclePeriod.lean`. Acceptance item 14.3 is not complete. Section 5 records the families that were opened and the modules that were not.

**Survey parent:** `a8a887c41cb19c5aa84b4ee763b4c85d0dbfa831`. The earlier survey revision remains `42607a7a8c6c53acd568642aa23d3c509e53c6df`.

**Claim ledger:** [paper_claim_ledger.md](paper_claim_ledger.md).  
**Change log:** [paper_change_log.md](paper_change_log.md).  
**Development record:** `docs/` (historical contents largely retired; current tree keeps `observation_construction.py`, `merged_final.md`, and the oracle file whose custody is flagged in the audit).  
**Library:** [`fm/lean/Aleph`](../../../../fm/lean/Aleph/README.md).  
**Alignment register for ANA-000 through ANA-003:** [CANONICAL_ALEPH_ALIGNMENT.md](../CANONICAL_ALEPH_ALIGNMENT.md).

Aleph, in this paper, is the Lean layer. The reusable mathematics for the cosmos papers lives in `fm/lean/Aleph`, and the aggregate import is `fm/lean/Aleph.lean`. This manuscript explains that layer. It does not own a second cosmos. Reading order is not a proof dependency. The earlier papers remain the accounts of their own bands: [cosmos index](../README.md).

Under that Lean layer sit normal forms and intermediate representations. Both have a first seat on disk, and both are unfinished. `fm/lean/Aleph.lean` does not import `fm/lean/NormalForms`. `fm/lean/NormalForms/NormalFormsCore.lean` imports `Aleph.«0.0.0.0.4.Refinement»` and states list-extremum facts with `Aleph.Obstruction.O`. The IR seat was ANA-667-ALEPH-IR (consolidated into Part III of this paper; no such directory in the current tree), the Python package `omega_engine_one_aleph_ir`, and the Rust package `src/aleph/ir`. Further normal-form layers and further IR layers are still part of the stack under Lean. A theorem proved in one of those seats is a theorem of that seat.

#### 1. How this draft was checked

The address tree and the module DAG were regenerated by `fm/lean/Aleph/Education/build_aleph_dag.py`. The parent stored DAG, at `a8a887c41cb19c5aa84b4ee763b4c85d0dbfa831`, has 783 files and 15300 theorems. The regenerated summary has 812 files and 16615 theorems. The file difference against that parent node list was computed from the two `file_nodes` arrays:

- 29 paths are only in the parent list. They are the deleted Discovery forwarders, and that list gives them 0 theorems.
- 58 paths are only in the current list. Each file is present at the parent commit and was absent from the stored parent DAG. Those nodes contribute 1294 theorems. None of the 58 paths is new since the parent commit.
- `783 − 29 + 58 = 812`.
- Eight shared paths change theorem count, by 21 in total. Six of those files are byte-identical to the parent and account for 19: `FutureFaithfulCompression` +1, `Diagnostics` +12, `InstitutionRecovery` +3, `CoveringDescent` +1, `PricedRefinement` +1, and `LGGR` +1. The other two are edits in this pass: `TransformationDescent` +1 (`adequate_iff_fiberConstant`) and `CyclePeriod` +1 (`twisted_period_is_one`).
- `1294 + 21 = 1315 = 16615 − 15300`.

- `_aleph_tree.json` schema `aleph_address_tree_v1`. Counts written by the generator: 796 address files, 781 address nodes, 15 shared addresses, 2 named root modules. The document has no `discovery_redirects` field.
- A directory walk of flat `fm/lean/Aleph/*.lean` found 798 files: 796 addressed and 2 named. That matches the tree. The generator's module set, including the aggregate `fm/lean/Aleph.lean` and excluding `AlephExternal`, is 812 modules.
- The regenerated DAG summary: 812 files, 16615 theorems, 8812 defs, 1572 formal internal import edges, 243 external import edges, 1084 section edges, 796 sections, both import graphs acyclic, 0 `sorry`, 0 custom axioms, 2 Mathlib files, 15 unresolved header imports, 687 files in the aggregate closure.
- The 15 unresolved headers are Mathlib imports in `0.6.3.0.3.ActivationReal` and `1.2.0.0.62.LpWeakDuality_legacy`, `GenesisCompUniv` in `0.8.4.0.2.FixedInterpreter`, and `Imported.LegacyTopLevel.*` in the `1.2.0.0.60`–`71` packet modules whose targets are not on a Lake `srcDir`. The generator writes that inventory and then exits 1. `--self-test` accepts a clean summary and rejects a summary with one unresolved import, one `sorry`, one Mathlib file, or one custom axiom. Those imports were not removed. `ActivationReal` and `LpWeakDuality_legacy` were not compiled here, so their Mathlib imports were not shown to be dead.

The republication gate was not run. `lake build` of the library was not run.

#### 2. Terms

A result has force on terms: what must hold between the parties for it to count. The cosmos index uses `Terms`, `holds_on`, `supplies_terms`, and a `Receipt` for what was checked. The library does not have one structure that covers every module. Opened examples include `Aleph.SeparatingLessons.Terms` in `0.3.0.0.0.SeparatingLessons.lean`, whose field `separates` is the term the lesson holds on, and further `Terms` structures in `0.3.1.0.0.MemoryRecall`, `0.3.2.0.0.MemoryConflict`, `0.3.2.3.0.JointReports`, and `0.2.5.0.0.BypassContact`. Each one has its own parameters.

In the moved notes, admission remains the Woland availability event. It is not a synonym for these terms. The criterion order `le` in the uncompiled criterion transcript is a third thing.

`Aleph.Teaching` in `0.0.0.0.6.TeachingInterface.lean` is one comparison and one sameness. The library README records that it does not replace `Aleph.Obstruction.O` or `RelWitness`.

#### 3. The address map

Active modules are flat. A dotted stem is one import component, as in `import Aleph.«0.0.0.0.4.Refinement»`. The filename prefix is the reading address. The second component selects a display rung. The tree records this map.

| Second component | Display rung |
| --- | --- |
| 0 | R0 |
| 1 | R1 |
| 2 | R4 |
| 3 | R2 |
| 4 | R5 |
| 5 | R3 |
| 6 | R6 |
| 7 | R4 |
| 8 | R7 |
| 9 | R7 |

Components 2 and 7 share the display id R4. Components 8 and 9 share R7. A rung id is a reading bucket. It is not a dependence proof.

Filename census of the flat modules, by that second component:

| Second | Rung id | Flat files |
| --- | --- | ---: |
| 0 | R0 | 60 |
| 1 | R1 | 240 |
| 2 | R4 | 171 |
| 3 | R2 | 43 |
| 4 | R5 | 208 |
| 5 | R3 | 2 |
| 6 | R6 | 19 |
| 7 | R4 | 5 |
| 8 | R7 | 45 |
| 9 | R7 | 3 |
| named | — | 2 |

File and theorem counts from the regenerated `file_nodes`, by the display rung the generator records. The aggregate module is the extra file in no rung.

| Rung | Files | Theorems |
| --- | --- | ---: |
| R0 | 75 | 1410 |
| R1 | 240 | 6330 |
| R2 | 43 | 701 |
| R3 | 2 | 23 |
| R4 | 176 | 2962 |
| R5 | 208 | 3814 |
| R6 | 19 | 444 |
| R7 | 48 | 931 |

Fifteen addresses are shared by two flat files. The tree lists both on one leaf. The two named root modules are `FiniteDistinctionAlephCheck.lean` and `LGGRPrimitiveDifference.lean`.

The 29 Discovery forwarding modules are not in this tree. Each public declaration they forwarded still has its numbered owner. The crosswalk is `fm/lean/verification/aleph_discovery_crosswalk.tsv`. A forwarding import is not a second proof.

#### 3.1 Relations that are one definition, and relations that are not

`Adequate` in `Aleph.Discovery.TransformationDescent` is defined as `InstitutionalReasoning.FiberConstant` of `p ∘ t`. `adequate_iff_fiberConstant`, in that same file, is `Adequate p t ↔ FiberConstant p (p ∘ t)`, proved by `Iff.rfl`. The two sides are the same definition. That is definitional equality of the propositions, not a new property of every report.

`InducedTransition` is defined as `Descends`. `induced_iff_factors` already says that proposition is `Factors` of `p ∘ t`, again by `Iff.rfl`. It was not restated.

`adequate_iff_quotient` is a propositional equivalence for an endomorphism of `Image p`: adequacy of one total step against that image quotient. `Factors` asks for a map whose domain is all of `R`. Those are different types. `factors_empty_report_empty_demand` is the case where a total decoder exists: `Factors (id : Empty → Empty) id` and `¬ Nonempty Empty`. The separation, fiber constancy without a total decoder, is `fiberConstant_not_factors_empty_demand`. The FiberWidth boundary is `factors_iff_recoverable_and_nonempty_of_nonempty_report`: `Factors p q ↔ Recoverable p q ∧ (Nonempty R → Nonempty Q)`. `realized_fiber_decode_iff` is the equivalence of a decoder on `RealizedReportFiber` with fiber constancy. It does not mention an unrealized value of `R` or `Factors`.

`Stable` in `FutureFaithfulCompression` is a predicate on a `FutureTable` and a report. `adequacy_not_stable_cost` is a conjunction. The first conjunct says `currentReport` is fiber-constant under the constant step `if x = 2 then 2 else 2`. The second conjunct says `¬ Stable costTable currentReport`. The theorem does not say that the constant function fails `Stable`. The theorem stays in that file.

`fiberConstant_of_factors` needs no `Nonempty` hypothesis. `factors_of_fiberConstant` assumes `[Nonempty Q]`. `FiberDescent` says that hypothesis is sufficient and not necessary: an empty report type and an empty demand type still have a total decoder, `factors_empty_report_empty_demand`. `factor_implies_constant_not_converse` is one empty-source counterexample, not the exact boundary. The boundary named in `FiberWidth` is `factors_iff_recoverable_and_nonempty_of_nonempty_report`: `Factors p q ↔ Recoverable p q ∧ (Nonempty R → Nonempty Q)`. This draft does not add a theorem that drops `Nonempty R → Nonempty Q`. `factors_iff_fiberConstant` still assumes `[Nonempty Q]`. The subtype image and the realized-fiber quotient are existence-equivalent in `ImageFactorBridge` by `Classical.choose` one way. The functions are not the same function.

`SixPredicates` keeps six predicates. The file's implication graph is the statement. Three implications hold. The other pairs are separations. They are not one predicate.

`exact_iff_period_zero` says `IsExact g ↔ period g = 0` for the maps on one three-edge integer cycle. `twisted_period_is_one`, in `0.4.0.0.0.CyclePeriod.lean`, says `period twistedOneCochain = 1` and that cochain is not exact. The integer 1 is that loop sum. The theorem does not say that the integer is a cohomology class, and it does not say that it is not one. ANA-110's `H¹` is `ker κ¹` on its own cochain complex. This cycle does not identify the two.

Nothing in this section says that Lift, Forget, or Refuse follows from the sentence "there is simply One."

Description length, counted as file bytes, not as Kolmogorov complexity. At the parent, `fm/lean/Aleph/Discovery` was 82 files and 1,378,446 bytes, of which 29 Lean forwarders were 3,273 bytes. Those 29 files are deleted. The numbered owners were already the declarations. The two theorems named above sit in those owner files. Of the retirement files under `fm/lean/verification`, 38 successors are blob-identical to the parent, 1,092,236 bytes. `aleph_discovery_disposition.tsv` is 11,168 bytes and `check_aleph_preservation.py` is 23,745 bytes. Those two new files make that retirement set 40 files and 1,127,149 bytes. Fourteen narrative files are pinned by blob id and not copied.

#### 4. Theorems opened in this pass

Each claim below uses the five fields of an active claim. Status names in the ledger mean: `OPENED` for a declaration whose text was read and not re-elaborated; `PAPER_READING` for a consequence read off a definition in this manuscript; `LOWER_LAYER` for a declaration outside the Aleph aggregate; `NOTE` for the moved development record; `OPEN` for a row the alignment register already leaves open.

##### ALEPH-C01. The Lean layer and the seats under it

1. **Statement.** The Lean layer accounted for here is `fm/lean/Aleph` with aggregate `fm/lean/Aleph.lean`. Normal forms have a first Lean seat at `fm/lean/NormalForms`. IR has a first seat in ANA-667, `omega_engine_one_aleph_ir`, and `src/aleph/ir`. Further normal-form layers and further IR layers remain to be built under this Lean layer.
2. **Holds On (Terms).** The survey revision, the import line of `NormalFormsCore.lean`, and the absence of a `NormalForms` import in `Aleph.lean`, as checked by search in this pass.
3. **Discharges / Extends.** Replaces the v0.0.0.1 sentence that the package supported no mathematical claim.
4. **Counterexamples / Excluded Scope.** `countermodel:` ANA-667 still records the λ=0 claim that a scorer always minimizes at the quotient as conjectured in that paper. `obstructs:` reading a conjecture of ANA-667, or a theorem of `NormalForms`, as a theorem of the Aleph aggregate.
5. **Lean / Rust / Receipt Pointers.** Paths above. No Lake receipt. No Cargo receipt in this pass.

##### ALEPH-C02. The mark and the empty carrier

1. **Statement.** `Aleph.Mark.Presentation` is `Unit`. `Aleph.EmptyCarrier.Presentation` is `Empty`. `presentation_not_empty_carrier` says the two types differ. `no_two_cases` says the mark token does not supply two distinct cases. `no_witness` says the empty carrier supplies no related pair.
2. **Holds On (Terms).** The two presentation types as declared in `0.0.0.0.0.Mark.lean`.
3. **Discharges / Extends.** The alignment register's distinction between mark `Unit` and empty carrier `Empty`.
4. **Counterexamples / Excluded Scope.** `countermodel:` the empty carrier has a report into `Unit` refused by `no_report_in_empty_expr`, because the required map `Unit → Empty` is missing. `obstructs:` treating the inhabited mark and the empty carrier as interchangeable generators of later carriers.
5. **Lean / Rust / Receipt Pointers.** `fm/lean/Aleph/0.0.0.0.0.Mark.lean`, `no_two_cases` at the opened declaration, `presentation_not_empty_carrier` immediately after it. No Lake replay.

##### ALEPH-C03. An obstruction blocks a decoder

1. **Statement.** For a report `pi : X → R` and a demand `need : X → Q`, `O pi need a b` is `pi a = pi b` and `need a ≠ need b`. `Factors pi need` is a map `d : R → Q` with `d (pi a) = need a` for every source element `a`. `O_blocks_factors` says a witnessed `O` pair rules out `Factors` for that same report and demand. `O_irrefl` and `O_symm` are the two equational laws of that pair.
2. **Holds On (Terms).** The supplied report and the supplied demand, as the module header states.
3. **Discharges / Extends.** The teaching pattern "equal report, unequal need."
4. **Counterexamples / Excluded Scope.** `countermodel:` `subsingleton_source_no_obstruction` refuses an `O` pair on a subsingleton source, and the module header says that refusal does not use the equal-report conjunct. The empty source has no `O` pair and still has no `Factors` witness, because the decoder would be a map into `Empty`. `directed_not_obstruction_relation` keeps a witnessed irreflexive pair that is not the `O` relation of any report and demand. `obstructs:` passing from "there is no `O` pair" to "a decoder exists," and passing from an arbitrary irreflexive witness to `O`.
5. **Lean / Rust / Receipt Pointers.** `fm/lean/Aleph/0.0.0.0.3.Obstruction.lean`: `O` at the abbrev, `Factors` at its abbrev, `O_blocks_factors` at the opened theorem. `Cert` stores the report, the demand, and the pair. `ExistsPair` is only the proposition that a pair exists. The header says no declaration builds a `Cert` from `ExistsPair`.

##### ALEPH-C04. Fiber constancy decodes on realized reports

1. **Statement.** `realized_fiber_decode_iff` says a demand factors through the quotient of source elements identified by `pi` if and only if `pi a = pi b` implies `need a = need b`. The decoder in that statement has type `RealizedReportFiber pi → Q`. `Factors` asks for a map `R → Q`.
2. **Holds On (Terms).** The report kernel whose relation is `pi a = pi b`, and the positive fiber-constancy hypothesis.
3. **Discharges / Extends.** ALEPH-C03. The positive half is `demand_descends_to_realized_fibers`, by `Quotient.lift`.
4. **Counterexamples / Excluded Scope.** `countermodel:` a value of `R` that is not `pi a` for any `a` is outside that quotient, so fiber constancy does not choose it. Uniqueness is exactly as strong as the factorization equation: any two total decoders agree on the realized image `im pi`, and off-image values are free subject to the codomain — extensions correspond to arbitrary maps `R \ im pi → Q`. So a total decoder (when one exists) is unique iff `pi` is surjective **or** `Q` is a subsingleton: with `pi : Unit → Bool` constant `true` and `Q = Unit`, the total decoder is unique despite the unrealized report `false`. Off-image freedom implies non-uniqueness only when some off-image value exists and `Q` has two distinct elements. A paper reading of the definition, not a named library theorem: absence of an `O` pair is `pi a = pi b → ¬¬ (need a = need b)`. The biconditional that was opened uses the positive implication. `obstructs:` promoting fiber constancy to a total decoder on all of `R`, and promoting the double-negation reading to a compiled theorem.
5. **Lean / Rust / Receipt Pointers.** Same file, `demand_descends_to_realized_fibers` and `realized_fiber_decode_iff`. No Lake replay.

##### ALEPH-C05. The joint report separates what it retains

1. **Statement.** `Joint pi need` sends `a` to `(pi a, need a)`. `joint_adequate` gives a decoder for `pi` and a decoder for `need` through that pair, namely the two projections. `joint_eq_iff` says agreement of the joint report is agreement of both coordinates. `joint_least` says that if another report `refined : X → R'` has decoders for both `pi` and `need`, then `refined` separates every source pair that `Joint` separates.
2. **Holds On (Terms).** The two equations `p (refined a) = pi a` and `d (refined a) = need a` for every source element. The module header says no cost order is used.
3. **Discharges / Extends.** ALEPH-C03 on the occasion example: `rho` separates `.alpha` from `.omega`, and `Factors rho keepCase`. The constant demand `sameToken` factors through the one-valued report `pi`.
4. **Counterexamples / Excluded Scope.** The file states that `joint_least` is the separation consequence and that the file defines no report-kernel preorder. The decoder equations constrain `p` and `d` on the image of `refined`. `joint_has_no_own_obstruction`, in the restriction module, says `Joint report need` has no `O` pair against that same `need`. `obstructs:` reading `joint_least` as an order-theoretic universal property, and reading a repeated copy of `need` as a new distinction against `need`.
5. **Lean / Rust / Receipt Pointers.** `fm/lean/Aleph/0.0.0.0.4.Refinement.lean`, theorems `joint_adequate`, `joint_eq_iff`, `joint_least`. Companion: `joint_has_no_own_obstruction` in `0.2.3.3.0.RestrictionTransport.lean`.

##### ALEPH-C06. Minimum report width for one edge and for the five-cycle

1. **Statement.** `MinimumReportWidth edge width` says there is a faithful report into `Fin width`, and every faithful report into `Fin k` has `width ≤ k`. The task is the edge relation. The comparison class is maps into `Fin k`. The cost measure is `k`. `single_edge_minimum_two` says one undirected edge between distinct endpoints has minimum width 2. `c5_minimum_three` says the five-cycle `C5Edge` has minimum width 3, witnessed by `color3`.
2. **Holds On (Terms).** `Faithful` and `Proper` for the edge relation. `faithful_iff_proper` is stated under decidable equality on the report codomain. Distinct endpoints for the one-edge bound.
3. **Discharges / Extends.** The cosmos-provenance line for `0.2.1.3.0.FiniteReportWidth`: width 2 for one edge and width 3 for the five-cycle.
4. **Counterexamples / Excluded Scope.** `c5_width_lower_bound` is the lower bound from the five adjacencies. The width counts report labels in `Fin k`. `unaryC5Report` is a separate faithful report by lists of one glyph, and `unaryCode_injective` recovers the length. `obstructs:` reading the width as a glyph-alphabet size, or dropping the distinct-endpoint hypothesis from the one-edge bound.
5. **Lean / Rust / Receipt Pointers.** `fm/lean/Aleph/0.2.1.3.0.FiniteReportWidth.lean`: `MinimumReportWidth`, `single_edge_minimum_two`, `c5_minimum_three`. No Lake replay. The historical sentence that Lean 4.33.0 checked 130 public signatures of a former `Anomalon.lean` is the library README's record of an earlier run, and this pass did not repeat it.

##### ALEPH-C07. Restriction transports an obstruction on the image

1. **Statement.** If `restrict : Y → X` commutes with both the report and the demand, then `O` for the maps on `X` at `restrict a`, `restrict b` is equivalent to `O` for the maps on `Y` at `a`, `b`.
2. **Holds On (Terms).** The two commutativity equations, for every `y : Y`.
3. **Discharges / Extends.** ALEPH-C03 along a supplied map.
4. **Counterexamples / Excluded Scope.** `countermodel:` `lower_obstruction_need_not_lift` gives a `Bool` report and demand with an `O` pair, a map from `Unit` that hits only `false`, and commutativity, while the obstruction on `Bool` is outside that image. `obstructs:` the inference that every obstruction on a larger carrier lifts along a commuting restriction. The module header says the statement is not a sheaf, a cochain, or an exhaustive search.
5. **Lean / Rust / Receipt Pointers.** `fm/lean/Aleph/0.2.3.3.0.RestrictionTransport.lean`, `obstruction_iff_on_image` and `lower_obstruction_need_not_lift`.

##### ALEPH-C08. A bounded horizon blocks the first bit

1. **Statement.** For the Ch04 system `horizonSys T`, the report of all unit-action trajectories of length at most `d`, with `d ≤ T`, has an `O` certificate against the demand that reads the first component of the state. `bounded_report_blocks_decoder` says that report does not factor that demand. `next_depth_separates` says Ch04 supplies an adaptive strategy of depth `T + 1` that returns `false` on `(false, 0)` and `true` on `(true, 0)`.
2. **Holds On (Terms).** Ch04's deterministic system, the unit action, and the bound `d ≤ T`. The certificate pair is `(false, 0)` and `(true, 0)`.
3. **Discharges / Extends.** ALEPH-C03 for this report and this demand. The proof calls `cert_blocks`.
4. **Counterexamples / Excluded Scope.** The module header says these finite statements do not supply a sheaf, a repair-cost law, or an arithmetic or physical implementation. `obstructs:` extending the blocked decoder from depths `d ≤ T` to a claim at every depth.
5. **Lean / Rust / Receipt Pointers.** `fm/lean/Aleph/0.3.6.0.0.HorizonCertificates.lean`. The file imports `GenesisAtlas.Ch04_HorizonAndEndogenous`. This pass did not rebuild that import.

##### ALEPH-C09. Exactness on one three-edge cycle is period zero

1. **Statement.** On the cycle `0 → 1 → 2 → 0`, with integer values on vertices and edges, `d0` is the edge difference and `period` is the sum of the three edge values. `period_comp_d0_zero` says every edge difference has period 0. `exact_iff_period_zero` says `IsExact g ↔ period g = 0` for these maps.
2. **Holds On (Terms).** The oriented edges, `d0`, `period`, and cochain equality, as the file header states.
3. **Discharges / Extends.** The library README's sentence that this file does not state an H¹ class.
4. **Counterexamples / Excluded Scope.** `countermodel:` the README records `nonzero_period_not_exact` for `twistedOneCochain`, a cochain of nonzero period that is not exact. `obstructs:` reading period zero on this one cycle as a cohomology class, or as exactness for a longer cycle. The moved note's argument that an oriented cycle of length `n ≥ 1` is exact exactly when its period is zero stays a note argument. Exactness past one cycle stays open there.
5. **Lean / Rust / Receipt Pointers.** `fm/lean/Aleph/0.4.0.0.0.CyclePeriod.lean`, `exact_iff_period_zero`. The note was `docs/aleph_developed.md` §10 and §14 (historical; not in the current tree).

##### ALEPH-C10. One deletion is an obstruction for the scalar maximum

1. **Statement.** In `NormalForms`, `extremum2Cochain` is `Joint` of `maxL` and one `eraseMax`. `scalar_max_fails_quotient_descent_witness_is_O` says `[10, 9]` and `[10, 2]` are an `O` pair for `maxL` and that one-deletion demand. `two_deletion_obstruction` says `[10, 9, 8]` and `[10, 9, 2]` are an `O` pair for the two-coordinate report and `twoDeletionDemand`. `two_deletion_misses_one_deletion_pair` says the two-deletion demand agrees on `[10, 9]` and `[10, 2]` while one deletion does not.
2. **Holds On (Terms).** The list functions `maxL` and `eraseMax` as used in those statements, and `Aleph.Obstruction.O`.
3. **Discharges / Extends.** ALEPH-C03 and ALEPH-C05 on these finite lists. This is the lower-layer seat using the Lean obstruction.
4. **Counterexamples / Excluded Scope.** The one-deletion pair and the two-deletion pair are different pairs. `obstructs:` using the two-deletion demand as a witness for the one-deletion collision. The same file also states relational normal-form tags and other repair laws. Those declarations were not reviewed in this pass, so they are not theorems of this section.
5. **Lean / Rust / Receipt Pointers.** `fm/lean/NormalForms/NormalFormsCore.lean`, the four opened theorems from `extremum2Cochain_is_joint` through `two_deletion_misses_one_deletion_pair`. No Lake replay. This file is outside `fm/lean/Aleph.lean`.

##### ALEPH-C14. Recovering an answer is not constructing the test

1. **Statement.** Let \(A\) be a finite family of tests. Write \(r \preceq_D A\) when any two inputs that agree on every answer from \(A\) also agree on the answer to \(r\). Let \(\mathrm{cl}_\Omega(A)\) be the tests generated from \(A\) by the admitted constructors \(\Omega\). Two finite families are observationally equivalent when each test in either family is recoverable from the other. They have the same constructive closure when \(\mathrm{cl}_\Omega\) agrees on them. Those two relations agree for every pair of finite families if and only if
   \[
   \mathrm{cl}_\Omega(A)=\{r:r\preceq_D A\}
   \]
   for every finite \(A\). Compare \(A\) with \(A\cup\{r\}\). Adding \(r\) preserves the observational distinctions of \(A\) exactly when \(r\preceq_D A\). Adding \(r\) preserves the constructive closure exactly when \(r\) is already in \(\mathrm{cl}_\Omega(A)\). The two inclusions are separate obligations: every constructor preserves recoverability, and every recoverable test has an admitted construction.
2. **Holds On (Terms).** A supplied set of inputs, a supplied answer of a test at an input, and a closure operator generated by \(\Omega\). The witness fixes the inputs as \(\mathbb N_0^3\). The constructors are \(0\), \(1=(1,1,1)\), componentwise addition, and componentwise multiplication. The numerical answer is \(N_r(f)=f\cdot r\). The existence answer is \(B_r(f)=[f\cdot r>0]\).
3. **Discharges / Extends.** ALEPH-C04 asks when a demand decodes from a report. This claim asks when that success is the same fact as an admitted construction of the test. `factors_iff_recoverable_and_nonempty_of_nonempty_report` stays the `Factors` boundary in `FiberWidth`. It is not restated, and it is not counted again.
4. **Counterexamples / Excluded Scope.** The witness below separates the two inclusions. `obstructs:` reading a rational decoder, or a Boolean function of existence bits, as a construction from \(0,1,+,\odot\). This pass does not add a characteristic-wide canonicality dichotomy. It does not give the odd switching class on the four-cycle a dihedrally invariant representative, and it does not change `fm/lean/NormalForms/SwitchingNormalForm.lean`, whose normalizer takes a supplied forest. Subtraction is not an admitted constructor. A cap need not preserve it: truncating at \(2\) sends both \(2\) and \(3\) to \(2\), while \(2-1\) and \(3-1\) truncate to different values. A Hermite normal form for a language that admits subtraction is a separate extension.
5. **Lean / Rust / Receipt Pointers.** No new declaration in `fm/lean/Aleph`. `lake build` of the library was not run. The finite procedure and the witness are [docs/observation_construction.py](docs/observation_construction.py), checked by [docs/test_observation_construction.py](docs/test_observation_construction.py). The six original `test_*` functions were concatenated into the module file, which therefore did not parse as committed (mid-file `__future__` import, self-import); the final repair splits implementation and tests, removes the misplaced `__future__`/self-import, and adds three degenerate tests (empty/zero RREF, empty width, constant readouts): 9/9 pass run directly, `py_compile` exit 0 (pytest not installed in the checking environment).

On \(\mathbb N_0^3\), numerical recovery and existence recovery have exact descriptions. The numerical answer to \(r\) is a function of the numerical answers to \(A\) exactly when \(r\) lies in the rational span of \(A\). If it does, each coordinate of the answer is a rational combination of those readings. If it does not, some integer vector is orthogonal to every test in \(A\) and not to \(r\), and the positive and negative parts of that vector are two inputs in \(\mathbb N_0^3\). The existence answer to \(r\) is a function of the existence answers to \(A\) exactly when the support of \(r\) is a union of supports of tests in \(A\), allowing the empty union. A nonnegative vector meets a coordinate set exactly by meeting its members, and the standard basis vector of one coordinate separates distinct supports.

| What the report must recover | Exact criterion |
| --- | --- |
| Numerical answer to \(r\) | \(r\) lies in the rational span of \(A\) |
| Existence answer to \(r\) | the support of \(r\) is a union of supports of tests in \(A\), allowing the empty union |
| A construction of \(r\) from \(0,1,+,\odot\) | \(r\) lies in the generated unital subsemiring \(S(A)\) |

Let \(U=\{100,010,001\}\) and \(V=\{200,020,002\}\), with the strings read as triples. Both families span \(\mathbb Q^3\), so both numerical kernels are equality of inputs. Both support-closures are the full power set of the three coordinates, so both existence kernels are equality of the set of positive coordinates. The two families therefore distinguish the same pairs of inputs under both readouts. Membership goes the other way. \(010\) is already in \(U\), so \(010\in S(U)\). Every vector in \(S(V)\) has three coordinates of the same parity: the generators, \(0\), and \(1=(1,1,1)\) do, and componentwise addition and multiplication preserve that property. \(010\) has mixed parity, so \(010\notin S(V)\). A numerical decoder can halve the second reading of \(V\). The admitted constructors cannot produce the second unit vector.

The other inclusion fails on a different pair. From \(110\) and \(101\), componentwise multiplication constructs \(100\). The inputs \(100\) and \(011\) give the same two numerical readings \((1,1)\), and the same two existence readings, while \(100\) separates them. The constructed test is not recoverable from the family that constructed it.

**Corollary.** Membership of a target \(r\) in \(S(A)\) is decided by capping coordinate \(i\) at \(r_i+1\) and closing under capped addition and capped multiplication, starting from \(0\), \(1\), and the caps of the generators. The cap preserves both operations. The target is the only vector that caps to itself, so it occurs in the capped closure exactly when it occurs in \(S(A)\). The search has at most \(\prod_i(r_i+2)\) states. A positive result stores an expression in the original generators. A negative result stores the finite capped set: it contains the cap of each generator, it is closed under the capped operations, and it excludes the target.

For \(010\) against \(V\), the cap is \((1,2,1)\), so the state bound is \(12\). The closed set has these \(9\) triples and does not contain \(010\):

`000`, `001`, `020`, `021`, `100`, `101`, `111`, `120`, `121`.

The generators \(200\) and \(002\) sit outside that box. Their caps, `100` and `001`, are in the set. \(020\) is already inside it.

The same procedure accepts \(010\) from \(U\) by the generator itself, and accepts \(100\) from \(\{110,101\}\) by the expression \(110\odot 101\).

One finite regression checks the two readout criteria on every family of nonzero supports in \(\{0,1\}^3\). There are \(128\) families and \(16384\) ordered pairs for each readout. On those families, equality of existence kernels on the \(8\) vertices agrees with equality of support union-closures, and equality of numerical kernels on \(\{0,1,2\}^3\) agrees with equality of rational row spaces. Inside the box \(\{0,1,2,3,4\}^3\), which has \(125\) points, the constructed semirings meet the box in \(55\), \(125\), and \(35\) points for \(W=\{100,110,101\}\), \(U\), and \(V\). Those sets are the vectors with first coordinate at least the other two, the whole box, and the equal-parity vectors. The regression does not replace the argument for a general finite family.

#### 5. Families opened, and families left apart

Acceptance item 14.3 is not complete. ALEPH-C14 is not an identification of the `Factors` boundary with equality of semiring closures. A bridge was added only where a definitional equality was already the definition and a separating example did not kill it: `adequate_iff_fiberConstant` in the file that defines `Adequate`. `twisted_period_is_one` names `period = 1` on one cochain beside `nonzero_period_not_exact`. No other family below survived as a new equivalence. Modules outside this list were not pairwise compared. `fm/lean/Aleph/AlephExternal` holds 99 Lean files that this pass counted and did not read. An `EXACT` alignment row still requires the audit token, a statement excerpt, its sha256, and a printed axiom footprint. This draft adds none.

**Already the same definition, or an existing specialization.** `ObservationalAdequacy` defines `TAdequate` as `Adequate` and `induced_iff_factors` by `Iff.rfl`. That file already states the consolidation. It was not copied. `ContextualRepair.obstruction_iff_collapsed` is `O (pairReport r i j) id false true ↔ collapsed r i.val j.val`, a specialization of `O` to that report, not `adequate_iff_fiberConstant`. `HandoffRetention` already says `SummaryDecides` is the assigned-context specialization of `SummaryDecidesAll`. `FutureEquiv` is `∀ c, answer s c = answer t c`. `BehavioralEquiv` is `∀ t, Tfam t → p (t a) = p (t b)`. The file calls `FutureEquiv` a summary form. The quantifiers differ, so no new biconditional was added. `FiberWidth.factors_iff_recoverable_and_nonempty_of_nonempty_report` is the exact `Factors` boundary. `decoder_iff_of_section` is the existing specialization `FibreConstant ↔ Factors` when a right inverse of the report is supplied. `FiniteReportWidth.quotient_decoder_iff` is `FibreConstant ↔ Factors (fibreMk rep)`, the existing `recoverable_iff_fiber_constant` on the quotient map.

**Obstructions.** `Apartness.IsApart` requires irreflexivity, symmetry, and cotransitivity. `O_irrefl` and `O_symm` are proved. Cotransitivity is not stated. A separator: `a` and `b` have the same report and different demands, and `z` has a different report from both. Then `O` holds at `a, b` and fails at `a, z` and at `z, b`. `HigherCellOnset.d1_cycleTri` is `d1tri cycleTri = 3` for `cycleTri = (1, -1, 1)` on `Int × Int × Int`, and `cycleTri_not_exact` says that triple is not a coboundary. `CyclePeriod`'s twisted cochain has period 1 on a different carrier. `d1_d0_tri` is a direct proof on the triple. `Cochain.coboundary_square_zero` quantifies over a `Complex` and an `AddCommGroup` and is not the proof used. `CoveringDescent.diamond_agreement_not_flat` gives `p1 = p2` with `curvature p1 1 rca ≠ 0`, witnessed by `2, 2, 0`. Path agreement is not flatness and is not `Factors`. `CertifiedHolonomy` defines `proj` on rationals and `D4`. Its `circ` is `e.1 + e.2.1 - e.2.2`, and `d1_d0_zero` says `circ (d0 x y z) = 0`. That is not `period` on the three-edge cycle and not `IsExact`. `GaugeCountermodels.Gauge2` is `Int → Int → Int`. `Sym` and `SepAdd` are properties of that function. The file does not mention `FiberConstant`. `AuthorityFirewall.isAuthS_factors_through_isAuth` says `IsAuthTerminal (guardedTerminal e)` for a `Sum.inl` section. That is not `Obstruction.Factors`. `no_guard_truth_decoder` says no `SevenGuards → Bool` recovers every claim from an all-true guard, and `asserted_guards_not_evidence` is one all-true guard with `¬ (1 = 2)`. `LGGRPrimitiveDifference.zeroRel_equivalence` says `ZeroRel` is an equivalence, hence reflexive. `O` is irreflexive. `SixPredicates` keeps six predicates. Three of the thirty directed implications hold. The predicates were not collapsed. `0.0.0.0.3.Obstruction.lean` is 11,865 bytes and `1.1.2.0.0.Obstruction.lean` is 19,592 bytes. Neither file was deleted.

**Section map, opened and not identified.** `XiArithmetic`, `ConditionalDensityLift`, and `DualWitnessXi` are the integer and rational port: mass, dot products, and the conditional-density statements. A search of those files found no `FiberConstant` and no `Factors`. Zero mass stays refused there, and the real analytic bounds stay unclaimed, as the README says. `0.4.1.10.3.ConditionalDensityChecks` is outside the public aggregate. `SingleCrossing.MeanValueOn` is a hypothesis on a function and an interval. `endpoint_spike_not_mean_value` separates one rational function from that hypothesis. It is not fiber constancy. `ActivationReal` imports Mathlib and was not elaborated. `BilateralRecordChecker` checks stored fields. The file header says those results hold on the stored fields. A search found no `FiberConstant`. `FiniteExhaustion` is a finite-fuel run. `RelationLabels` defines `Sameness` and `DiagonalZero` for a supplied comparison. `ne_of_noSameness` uses the diagonal law. Searches of `StageCapacityControls`, `BoundaryAndEdgeExamples`, and `QuadraticAndModularReadouts` found no `FiberConstant` and no `Factors`. The gauge range `0.4.1.3.0.CoordinateWiseGauge` through `0.4.2.9.0.JordanQuaternion`, and `0.4.1.11.*` and `0.4.1.12.*`, stay Init cores. `GaugeCountermodels` was the file opened from that range. The real `Fin k → ℝ` theorem, Hahn–Banach, and the cofinal density step stay in `fm/lean/Math/ProjectionObstruction`, outside this aggregate. One-note sentences stay carried external statements in ANA-666. They are not Aleph theorems. Lemma S6 stays the deposited open obligation. The integer period is not `ker(κ¹)`.

#### 6. The moved development record

The contents of `_ow/aleph` were moved into `docs/`; most of that record has since been retired from the current tree, so the table below is a historical inventory, not live links.

| File | Role |
| --- | --- |
| `docs/aleph_developed.md` (historical; not in the current tree) | §§1–16. Woland solutions, GLM synthesis, criterion algebra read once, responses, and the discipline rule. |
| `docs/glm_developed.md` (historical; not in the current tree) | GLM-only pass. |
| `docs/aleph_prompts.md` (historical; not in the current tree), `docs/glm_prompts.md` (historical; not in the current tree) | Retired prompt ledgers. One prompt still asks for the text of `canonicalLabels_eq_iff`. |
| `docs/responses_aleph.md` (historical; not in the current tree), `docs/responses_glm.md` (historical; not in the current tree) | Source responses. They were not compiled here. |
| `docs/archive/` (historical; not in the current tree) | Manifests, transcripts, the criterion algebra, Lean witnesses, the GLM package, and the historical GLM lake receipt. |

Evidence labels inside those notes stay as written. Excerpt means archived Lean whose build was not rerun. Receipt means the GLM lake receipt text, not a rerun. Argument means a proof written in the note. Supplied means uncompiled text. Cited means an owner that is not in the vendored package. Open stays open.

##### ALEPH-C11. The commitment lattice is a note, with an archived witness

1. **Statement.** On frame readings, the note's K1–K7 are reflexivity, symmetry, transitivity, distinctiveness of singletons, separation of the empty frame from a nonempty frame, multiplicity, and `orderRespecting`. K7, as written, says `R(x, y)` implies `x = y` as host lists. The note's argument says K1 and K7 together are list equality, and therefore yield K2, K3, K4a, K5, and K6. Symmetry, transitivity, and distinctiveness have separate countermodels in the note: `directedR`, `nontransR`, and the coarsest reading.
2. **Holds On (Terms).** The predicates as named in `docs/archive/archive_aleph/src-20261213-015-wit-aleph-canonical.lean`, and the frames those predicates quantify over.
3. **Discharges / Extends.** Nothing in the Aleph aggregate. A search of `fm/lean/Aleph` for `orderRespecting` found no match.
4. **Counterexamples / Excluded Scope.** `countermodel:` `directedR` satisfies K1 and K3 and fails K2. `nontransR` satisfies K1 and K2 and fails K3. The coarsest reading satisfies K1–K3 and fails K4a. `obstructs:` treating K7 as mere order preservation, treating the seven rows as independent, and promoting the archived witness to a theorem of `fm/lean/Aleph.lean`.
5. **Lean / Rust / Receipt Pointers.** `docs/aleph_developed.md` (historical; not in the current tree) §2, label Argument for the collapse and Excerpt for the named countermodels. The witness file was not typechecked in this pass.

##### ALEPH-C12. Rows the alignment register leaves open stay open

1. **Statement.** `OWE-05`, `Q-01` through `Q-07`, MSS-N licensed depth `D = 0`, and `GCA-C8-06` stay open. `MSS-2 = S(2)`, the Postnikov identification, and the rejected carrier-card formula stay refuted. `SameReportTree`, `MSS-8`, and `MSS-18` stay `NOT_PORTED`.
2. **Holds On (Terms).** The dispositions in [CANONICAL_ALEPH_ALIGNMENT.md](../CANONICAL_ALEPH_ALIGNMENT.md).
3. **Discharges / Extends.** Nothing. This paper records the register. It does not close a row.
4. **Counterexamples / Excluded Scope.** `obstructs:` marking any of those rows `EXACT` from the census in §1.
5. **Lean / Rust / Receipt Pointers.** The register and `canonical_aleph_claim_crosswalk.tsv`. `check_canonical_aleph_alignment.py` was not run in this pass.

##### ALEPH-C13. One-step adequacy is fiber constancy; one cochain has period 1 and is not exact

1. **Statement.** `adequate_iff_fiberConstant` is `Adequate p t ↔ FiberConstant p (p ∘ t)`, by `Iff.rfl`. `induced_iff_factors` is definitional and was already named. On `twistedOneCochain`, `period = 1` and the cochain is not exact.
2. **Holds On (Terms).** One total step `p` and `t` for the adequacy biconditional. The three edge maps of `0.4.0.0.0.CyclePeriod` for that one cochain. Not every report, and not ANA-110's cochain complex.
3. **Discharges / Extends.** Names the definitional equation next to `Adequate`. Names the integer 1 next to `nonzero_period_not_exact`. Does not replace `induced_iff_factors` or `adequacy_not_stable_cost`.
4. **Counterexamples / Excluded Scope.** `countermodel:` `adequacy_not_stable_cost` keeps fiber constancy of `currentReport` under the constant step and separately `¬ Stable costTable currentReport`. The empty source in `factor_implies_constant_not_converse` is fiber-constant and not `Factors`. `obstructs:` reading either biconditional as `Stable`, reading `period = 1` as `H¹ = 1` or as `H¹ = 0 + ε`, and marking "the integer is not a cohomology class" as a theorem of `twisted_period_is_one`.
5. **Lean / Rust / Receipt Pointers.** `fm/lean/Aleph/0.2.3.1.1.TransformationDescent.lean` and `fm/lean/Aleph/0.4.0.0.0.CyclePeriod.lean`. Elaborated by `fm/lean/verification/check_lean_statements.py` with `leanprover/lean4:v4.33.0`. `#print axioms Aleph.Discovery.TransformationDescent.adequate_iff_fiberConstant` does not depend on any axioms. `#print axioms Aleph.CyclePeriod.twisted_period_is_one` depends on axioms: [propext, Quot.sound]. `lake build` of the library was not run.

#### 7. What the next pass can add

A Lake replay of the modules named in §4, at the pinned toolchain, with the axiom footprint of each named theorem. Elaboration of the two Mathlib hosts and of `FixedInterpreter`, whose `GenesisCompUniv` import is not on a Lake `srcDir`. Normal-form layers beyond `NormalFormsCore`, and IR layers beyond the ANA-667 boundary and the packages already on disk. The prompt for `canonicalLabels_eq_iff` is still unanswered. The match with `kernelPattern_eq_iff` stays open with it. Whether a repeated lawful extension can shorten proofs that are already written, beyond the definitional abbreviations in §3.1, stays open. It is not a claim about every module.

## Part III: Aleph IR

Historical source: `paper_aleph_ir.md` (pinned main revision `012d37ac40d2b919d02284c0a49e8c69cad72083`).

### When must Aleph remember a distinction?

**Aleph IR research plan and decisions B1–B6**  
**AuthorityEffect: None. Disposition: WAIT.**

Aleph should earn a new representation by showing what a consumer could do with it that the old report made impossible. The smallest convincing result would fit on one page: a declaration supplies a demand, two inputs agree under the old report, a permitted continuation separates them, a checked repair explains both the split and the merges that survive, and a second family uses the repair. An inventory, a small quotient, and a short encoding each answer a different question.

The decisions below specify the design. Slice 0, the five-path component boundary, is commissioned in `lean4/ComponentBoundary.lean`, in `omega_engine_one_aleph_ir/aleph_ir/component_boundary.py`, and in the production crate `src/aleph/ir`. A source inventory of `fm/lean/Aleph` and of `bignum-main`, measured with the repaired import parser, is recorded at the end, followed by elaboration of the two size-2 pairs on Lean 4.33.0. Ablation, harvest, the MDL scorer, and a full Mathlib build still wait.

#### A distinction we can explain to a reader

Take two module paths, one with components `[A, "B.C"]` and one with components `[A, B, C]`. Flattening components with a dot displays both as `A.B.C`. Now ask for the displayed name of the parent. The first yields `A` and the second yields `A.B`. Any function of the flattened string alone must return the same answer on both. That proves a component boundary matters to this consumer.

The five-state fixture adds the empty path, `[A]` and `[A,B]`, with parent fixing the empty path. Flattening initially gives four classes. The two paths above constitute the sole ambiguous pair. Splitting it leaves five singleton classes, so parent descends and no further split is possible. This is a proof on five inputs. Moving to a Lean module resolver requires a separate check of quoted components, package identity, search paths and ambiguous imports. The supplied `ir_2.md` (historical IR notes; not in the current tree) reports the finite checker result. A later slice should replay it and exhibit a real resolution or invalidation decision repaired by preserving that boundary.

**Theorem on fixed terms (paper proof).** Give one participant a carrier $X$, an observation $O$ comprising the report and protected readouts, and admitted deterministic total operations $G$ on that carrier. Include the empty word. Define

$$
x\sim y \quad\Longleftrightarrow\quad
  \forall w\in G^*,\ O(w(x))=O(w(y)).
$$

The empty word gives a decoder from the realized quotient to $O$. Prepending a generator to each tested continuation proves stability, so $[x]\mapsto[g(x)]$ is well defined. Conversely any stable equivalence that preserves $O$ preserves $O\circ w$ by induction on word length. Every such equivalence therefore refines $\sim$. This gives the unique coarsest partition on these terms, up to class labels. Finite exhaustive refinement begins at equality of $O$, splits by inverse images until stable, and can make at most $|X|-|X/\ker O|$ strict increases in block count. A separating word proves necessity. Decoding and stability prove sufficiency. Neither construction selects a canonical representative or proves minimum byte length.

Keep types, observers and equality conventions in the terms. For partial operations, specify what the participant observes when an operation refuses and at which step. For binary operations, test the admitted contexts in both slots. Dependent arguments require typed transports. With missing transitions or an exhausted search budget, return the unexamined frontier. With constant $O$ and only total operations, every pair agrees after every word. The rule forgets everything on those terms. The origin of the first contrast or demand remains open.

#### B1. Preserve the paste as a sketch

Choose the rewrite path. Keep the pasted crate in `ideas.md` (historical IR notes; not in the current tree) as design history. A future implementation can reuse an algorithm or a test vector after checking it against B2 and B5. Compiling an unchanged copy first adds no evidence about the chosen contract. The verification notice records an arithmetic check of logarithm constants and no executed `cargo test`. The pilot's Lean results belong to a different artifact. The first Rust test claim must name the actual revision, command, toolchain, tests discovered, exit and failures of the rewritten crate.

#### B2. One versioned wire contract

Use the following field list for **refiner schema v1**. This is a proposed contract for the later Rust component. It has its own version independently of the Python index, declarations, evidence records and CP2 receipts.

`NodeId` is **u32**, a dense handle local to one immutable shard manifest. `ClassId`, `OpId` and `ReportId` are u32 scoped to the relevant partition or registry. A persistent expression reference uses its shard manifest plus node handle, or a content digest with canonical bytes available for equality checks. Check capacity including exclusive-end offsets before allocation. Split an oversized shard or record a capacity limit. Never truncate an ID. `Digest` is 32 SHA-256 bytes.

| ObstructionWitness variant | Ordered fields |
|---|---|
| Collision | `a: NodeId, b: NodeId, shared_class: ClassId, op: OpId, img_a_class: Option<ClassId>, img_b_class: Option<ClassId>` |
| MissingImage | `op: OpId, unreached_target: ReportId` |
| CompositionDefect | `op_left: OpId, op_right: OpId, a: ClassId, b: ClassId, lhs_witness: NodeId, rhs_witness: NodeId` |
| SelectionSymmetry | `base_class: ClassId, symmetry_op: OpId, fiber_size: NonZeroU32` |
| JointGluingFailure | `conflict_cycle: Vec<(ClassId, OpId)>` |
| DiagonalWitness | `representation_class: ClassId, fixed_point_free_op: OpId` |

`Some(c)` means a defined successor in class $c$. `None` means a checked, observable refusal under a contract with one refusal outcome. Unknown input or an absent edge cannot produce `None`. Use explicit option tags, preserving the full ID range. A rejection, an actual self-loop, an absorbing state and an observed refusal each retain their declared behavior. A system with several distinguishable refusal outcomes needs those outcomes represented before this contract can accept it. Identify the composition diagram and its side order in the terms manifest. A witness points into evidence: for example, checking a missing image requires complete coverage of the stated domain, and a conflict cycle earns a minimality claim only after a separate check.

| EscalationAction variant | Ordered fields | Rank |
|---|---|---:|
| PartitionSplit | `splitter_class: ClassId, op: OpId` | 0 |
| BaseCover | `unrolled_cycle: Vec<ClassId>` | 1 |
| FiberEnrich | `target_class: ClassId, schema_id: u32` | 2 |
| CocycleWeaken | `op_a: OpId, op_b: OpId, cocycle_table: Digest` | 3 |
| CommitmentDrop | `dropped_op: OpId` | 4 |
| HardRefusal | `reason: Digest` | 5 |

Bind the schema registry to the run manifest. A schema identifies the actual fiber observations, their checker and decoder. Cardinality alone would identify many inequivalent repairs. Keep both operations in a cocycle repair. A change of terms must identify the old and new contracts. A weakened or dropped protected demand can never pass the old comparison. A permitted drop of a soft demand is recorded and scored against the original evaluation workload.

| EpochReceipt field, in wire order | Type and meaning |
|---|---|
| schema_version, epoch | u32, u64. Use version 1 and start at epoch 1. |
| prev_receipt, run_manifest | Digest, Digest. Use a zero predecessor at genesis. The manifest binds inputs, initial partition, environment, checker, registries, observations, commitments, scorer configuration and budgets. |
| partition_merkle_root, forcing_witnesses | Digest, vector of Digest. Record the resulting partition and sorted distinct replayable witnesses. |
| action, decision_record | EscalationAction, Digest. The decision record binds the candidate set, checked outcomes, resulting terms, score components, exclusions and any tied alternatives. |
| mdl_before, mdl_after | Tagged score in each position: finite Q16 u128, hard-infeasible, or unscored with a reason digest. |
| non_canonical_tie, receipt_hash | Boolean, Digest. Record a tie between distinct equally ranked candidates before the deterministic digest choice. |

The receipt is **hash-linked and unsigned**. It has no named signer, signing key or signature field. Compute its hash over the schema-specific domain tag and every preceding field in the displayed order, excluding the hash itself. Use big-endian fixed-width integers, explicit variant tags and length-prefixed vectors. Sort sets by canonical bytes and retain order in sequences such as a cycle traversal. Bind or canonically number classes before hashing. A replay checks the input manifest, predecessor, candidate, witness and resulting partition, then recomputes the hash. Authorship would require a separately specified signature protocol.

#### B3. Register hypotheses now and score them only on counted evidence

The four families of thresholds are prospective empirical hypotheses. They do not gate starting a shard. Freeze the protocol before inspection, publish counts alongside rates, and record intermediate outcomes between a target and its stated refutation boundary. Failure speaks to the measured shard and specified comparison.

| Hypothesis | Quantity and interpretation |
|---|---|
| Anti-memorization | $\rho=\lvert Q_{\rm train}\rvert/\lvert X_{\rm train}\rvert$. Target ≤0.05, refutation band >0.25. Report exact counts. |
| MDL savings | For each of Baseline 1 (raw hash-consed terms) and Baseline 3 (frequency compression), report $(L_b-L_{IR})/L_b$ on the same finite workload and code convention. Target ≥25% against **each**. Also report actual serialized sizes, decoder, residual, evidence and retained-source costs separately. |
| OOD transfer | Per 1,000 evaluated unseen proof steps under a frozen schema, count distinct hard collision events using a fixed step/event identity. Target ≤5.0 and strictly lower than Baselines 2 (syntactic hashing) and 3. Record unseen inputs, abstentions, unsupported steps and coverage for every method. |
| Rediscovery | On the same aligned, labelled items, use arithmetic-normalized mutual information $2I/(H_1+H_2)$. Target ≥0.80 separately on A and B and ≥0.65 on C. Below 0.40 on A or B is a prespecified failure for that suite. Check whether C actually shares a construction across domains. Record degeneracies as unscored. |

For this design $X_{\rm train}$ means **distinct admitted, typed expression nodes** in the frozen discovery split under one root, pin and equality/interning convention. Publish the node-to-shard manifest, count only nodes the admission contract covers, and deduplicate across selected modules by checked structural identity. Record excluded nodes and reasons. File paths, declarations, visits to a shared subterm and external pins have different denominators. A missing harvest leaves the denominator **unknown**. A zero denominator is unscored. A missing proof trace precludes a per-step metric even if an expression shard exists. Do not infer tactic transitions from a final kernel term.

Hold out import families and their dependent leaks before training. Remove aliases, duplicates and solution-bearing bodies across splits, document shared prerequisites, and report the achieved split sizes. The proposed 70/15/15 shares are planning targets. Evaluate frozen schemas on new inputs through a specified recognizer and record out-of-support cases. A partition of the training nodes by itself makes no prediction on a new node. Any unsound promoted merge invalidates that evidence path regardless of its score.

#### B4. Keep separate owners

Reserve **`fm/aleph_refiner/`** for a possible Cargo package named **`aleph-refiner`**. This is the proposed location if execution is commissioned. Keep `omega_engine_one_aleph_ir` as the Python digest and discovery owner. Start from its extractor, inventory, indexed retrieval, Lean replay, LLR and CP2 independent checker. A Rust component would consume immutable manifests and return checked finite proposals through a versioned interface. Its first justification would be a measured bottleneck and agreement with the existing checker.

Mathlib remains a separately supplied Lake root. An absorbed construction enters Aleph with a checked instantiation, precise recovery claim, source-specific remainder and live dependency list. Keep Mathlib outside `lean_lib Aleph`; wholesale `import Mathlib` would defeat that dependency accounting.

**Commissioned homes.** The application remains `omega_engine_one_aleph_ir`. Production Rust is the package `aleph-ir` at `src/aleph/ir`. The Lean check lives in this paper's `lean4/`. The earlier proposal of a separate package `fm/aleph_refiner` named `aleph-refiner` is not the location in use.

#### B5. Freeze one scoring rule and separate its proof obligation

For a nonempty complete finite workload, let $n=|X|$, $q=|Q|$, $r$ be the number of active observable report labels, $s_c=|c|>0$, and $d_g$ the number of blocks with a defined transition under operation $g$. Let $w$ count distinct unresolved soft collision records keyed by the ordered operation and canonical unordered pair of input nodes on the frozen workload. Let $e$ be the whole-bit size of the canonical auxiliary payload needed to interpret the model beyond the costed tables, including masks for partial domains, schema and cover data, and any nonshared dictionary. Publish the payload and the common side information for all baselines. Define $S=2^{16}$, $h(k)$ as the Q16 integer logarithm below and $\delta(q)$ as the whole-bit Elias-delta length for a positive integer. On hard-feasible candidates the single score, in units of $1/S$ bit, is

$$
\begin{aligned}
L_\lambda ={}&
 S\,[\delta(q)+e]+q\,h(r)+\sum_{g\in G}d_g h(q)\\
 &+\sum_{c\in Q}s_c\,[h(n)-h(s_c)+\lambda h(s_c)]\\
 &+w\,[h(n)+h(r)] .
\end{aligned}
$$

The three lines charge model, data and soft exceptions. A witnessed hard violation has score $+\infty$ represented by the hard-infeasible tag. Incomplete hard checks, empty inputs, arithmetic overflow and budget exhaustion give unscored outcomes with reasons. Use checked integer arithmetic, keep the breakdown and use no floating point. This is an exact integer evaluation of a specified **MDL proxy**. Its idealized table widths and exception price are not a decodable bitstream. A claim about lossless storage requires an actual encoding, a round-trip, and measured bytes.

**One logarithm.** For positive u64 $k$, compute $b=\lfloor\log_2 k\rfloor$ by bit length. Normalize $k/2^b$ to Q60 by shifts, flooring a right shift. Square the Q60 integer in u128 and shift right 60. Append a one if the result is at least $2^{61}$, halving it by a right shift in that case. Otherwise append a zero. Repeat 17 times starting from an empty fractional bit string. For its resulting integer $f$, return $S b+\lfloor(f+1)/2\rfloor$. Thus $h(1)=0$; zero is outside the domain. This defines the approximation including rounding. Table lookup has no normative role. With $j=\lfloor\log_2 q\rfloor$, $\delta(q)=j+2\lfloor\log_2(j+1)\rfloor+1$.

**Two fiber modes.** Use exactly $\lambda\in\{0,1\}$. Zero prices operational forgetting. One charges the flat within-fiber residual. At one the entire data line reduces identically to $n\,h(n)$, a useful arithmetic invariant. A soft-probe sensitivity study varies a separately versioned probe manifest and holds the fiber mode fixed. Compare candidates only on the same terms and workload.

**Selection.** Require independent hard-feasibility replay first. Among eligible repairs minimize the tuple $(0,L_\lambda,\mathrm{rank},q'-q,\mathrm{partition\_root},\mathrm{candidate\_digest})$ lexicographically, using signed growth. The final digest covers canonical action, terms, auxiliary schema and evidence, resolving distinct actions with the same partition. Deduplicate identical packets first and verify canonical bytes on a digest collision; an unresolved collision blocks selection. Flag distinct candidates tied through growth and retain every tied alternative. Digest order chooses a reproducible representative. For an optional soft change, retain the existing feasible model unless the *total* score strictly falls. For a hard defect, restoring the contract takes priority over cost. Rank 5 `HardRefusal` is a terminal receipt outside the minimization. Record it when a checked obstruction remains and no authorized candidate repairs it among those evaluated. Record incomplete enumeration as such; a timeout cannot establish impossibility. A refusal leaves the partition and its score unchanged and binds its reason in the decision record.

**Proof status.** The fixed-terms coarseness theorem above has a paper proof. The assertion that the general scorer at $\lambda=0$ always minimizes at that quotient is **CONJECTURED** and unavailable as an implementation assumption. Even on one carrier, a soft exception charge can reward distinguishing a pair the hard operations never separate. A narrower theorem could fix total deterministic operations, a fixed report alphabet and auxiliary cost, no soft exceptions, and only stable refinements as competitors. It would still need to show monotonicity for the actual fixed-point score, handle equal scores, and say whether it proves a minimizer or uniqueness. Keep claims about covers, selection and minimum storage separate.

#### B6. First typed shard

Use the **repository-root `omega_codex` Lake package** (`./lakefile.toml`, `./lean-toolchain`, `leanprover/lean4:v4.33.0`). The six allowed target names are **DitaTorus, Computation, BornObserver, NumberTheory, FiniteToContinuum, PhaseKernels**. Resolve their module memberships from that manifest, including explicit globs. Read only matching artifacts from that build environment, normally under the root's `.lake/build/lib/lean/`, after checking their source, pin and ownership. A missing artifact is an outstanding input. Modules from a nested build with the same source path do not substitute for it. The root target selection and pin were checked against the reference revision. [Root Lake manifest](https://github.com/dbccpage/omega_codex/blob/c3e0477ac3a64f4fbc1470731a8cd021aca1bf06/lakefile.toml) · [Root toolchain](https://github.com/dbccpage/omega_codex/blob/c3e0477ac3a64f4fbc1470731a8cd021aca1bf06/lean-toolchain)

Record each import leaving the shard, including bare `Mathlib` and every `Mathlib.*`, as external with its identity and resolution status. Mathlib closure at this stage is incomplete. Block promotions that require that closure. Keep the nested Math 4.34.1 package and historical 4.35.0 IR evidence in separate manifests. Leave the `mathlib4` pin `d13f23b723b8a846827a245b89c10fc7d3f11612` unfetched. Reading sources for a census and certifying a declaration at typed depth are separately counted activities.

#### Campaign sequence after a separate instruction to proceed

| Slice | Work and acceptance evidence |
|---|---|
| 1. Reproduce the baseline | Pin revision, owner map and environment. Replay Python, CP2–CP4, LLR and applicable Lean checks. Verify CP2 actually discovers tests. The supplied baseline reports 654 systems and 7,425 assertions under direct execution. Preserve CP3's failed prediction of 51 classes against 50, including the exact failure and its separate corrected regression. |
| 2. Make evidence trustworthy | Replay the 100,001-dependency invalidation and prove the tail change reaches dependents or marks closure incomplete. Test cycles, diamonds, missing modules, nested comments, quoted names and ambiguous roots. Bound work before pair scoring, measure recall against exhaustive small cases, and profile one 10,000-declaration bucket. Keep CP2 v1 replayable. Test any compact certificate against a forged split, unnecessary refinement and swapped input. |
| 3. Trace one demand through the existing IR | At B6 scope, connect source and owner (IR-0), elaborated binders and expression (IR-1), operations and dependencies (IR-2), candidate law (IR-3), witness or bridge (IR-4), and a replayed Lean claim or counterexample (IR-5). Preserve universe, type, hypotheses and available bodies. Search for existing descent or reconstruction first. A failed search or failed `rfl` leaves the relation open. |
| 4. Admit a repair and try to erase it | Cite a specific use site and preservation obligation. Pull the protected readout back along a separating continuation. Minimize the repair by erasure, exhibit the old-report decoder and induced operations, and test a new demand that breaks an old map. Compare complete fibres across batch, incremental, reordered and repeated runs. On retraction permit merges from original evidence. |
| 5. Test discovery and transfer | Run the four experiments below on separate manifests. Register a versioned schema with recognizer, constructor, checker, counterexamples, dependencies and invalidation terms. Measure whether it enables a checked operation in a second import family. Disable the schema and repeat under the same budget. |
| 6. Scale by evidence depth | Start with one complete declaration, then a representative 500-source shard, accessible Aleph families and disjoint Math families as their roots become available. Reconcile tracked paths, blobs, modules, declarations and missing bytes. Count every declaration independently at inventoried, dependency-resolved, typed, recognized, verified, absorbed and reused depth. Record the denominator and remainder at each depth. |
| 7. Freeze for prospective intake | Before the next 20,000 files, freeze engine, schemas, root and split manifests, budgets, baselines and metrics. Rehearse interruption, rollback, no-op replay, renamed or changed dependencies and adding a root. Compare incremental output to a clean run. Score the new families before adaptation. Report verified reuse, false promotions, abstentions, misses, elapsed time, peak memory, persistent bytes and cost per checked reuse. |

The existing pilot in `ir_0.md` (historical IR notes; not in the current tree) reports 32 Aleph and seven Math files, 2,415 declarations and 29 candidate pairs. Twelve pairs were definitionally equal, one more logically equivalent, one separated by counterexample, and 15 remained unresolved. Seven of the twelve definitional equalities had different expression trees. Those are historical pilot measurements. The review's 190,791 tracked Math source paths at the reference revision are a tree count. Neither supplies a training-node count or an observed savings rate.

**Four discovery experiments.** A recovers known append and marked-partition results and checks a separator visible only after composition. B is guided Hadamard transfer. An independent entrant freezes symbolic derivation, competing candidates, all predicted fibres for moduli 2–12, revision and digest before any exhaustive comparison or access to the answer key. Compare fibres modulo relabelling and keep every surprise. **Provenance disclosure:** the authoring session opened the supplied oracle before a prediction freeze. It produced no predictions and did not execute the oracle. Exclude this session from blind discovery credit; give a fresh entrant only the public problem and inputs. C freezes a selection rule and search budget, mines an unnamed consumer, records a baseline miss and checked repair, and tests reuse on an independent family. D attacks the construction rule. For lawful answer sets `{p}, {p,q}, {q}`, the middle state may join either end; the two coarsenings are incomparable. For `{p,q}, {q,r}, {r,p}`, every pair admits a common answer and the triple admits none. Deterministic continuation equivalence and lawful selection have different hypotheses.

The proposed **Mathlib ablation suites** are a separate future benchmark: A for Galois and closure structures, B for the algebraic hierarchy, C for filters across domains and D for obstruction and refusal controls. Their labels are independent of the four discovery experiments. Pin the supplied root, align gold labels, specify observable traces and budget, audit leakage and count the shard before scoring. The resource estimates and pass bars in `ideas.md` (historical IR notes; not in the current tree) remain forecasts.

**Receipt for a substantive result.** Give the revision and environment, source declaration and typed demand, original report, separating inputs and continuation, replay command and exit, repair and old-report decoder, attempted erasures, remaining merges, second consumer, source remainder and measured cost. Distinguish PROVED, FINITELY CHECKED, MEASURED, CONJECTURED, REFUTED and OPEN. Distinguish verified transport from independent reconstruction by auditing transitive dependencies, and record axiom dependencies for Lean claims. At a checkpoint record the last completed shard, first open obligation and exact resume command.

**Surviving rule.** Keep exactly the distinctions that a permitted continuation can expose to a protected observation. This rule takes a carrier, contrast, comparison, permitted contexts and a demand as inputs. A witness can force a split once those terms exist. Choosing the terms, choosing among lawful repairs, and discovering a reusable encoding each need their own evidence.

**Present disposition: SLICE 0.** B1–B6 remain the design. The five-path boundary is the checked component witness. The source inventory and the four-file elaboration below are measurements on revision `079cb43ad88`. Ablation, harvest, the MDL scorer, `aleph_ir.detect`, `aleph_ir.verify`, and a full Mathlib build remain open.

#### Source inventory at 079cb43

The Lean sources are revision `079cb43ad88cc92920406835325faca42f83d7eb`. `fm/lean/Aleph` and `fm/lean/External` were clean at that revision. The parser under test is the uncommitted worktree edit of `omega_engine_one_aleph_ir/aleph_ir/inventory.py`. The pinned toolchain string is `leanprover/lean4:v4.33.0`. No checked toolchain was supplied, and `compile_status` stays `not_attempted`. `classification = ok` means the file was read as Lean source. `src/aleph/ir` was not changed. The scan databases were written outside the repository.

##### AIR-C07. Import lines and the Aleph source graph

**Statement** `[AIR-C07]` (**Measured**). On this parser, `import all Foo` stores the target `Foo` and the modifier `all`. A plain import of the same target keeps that modifier. `public` and `private` are modifiers and are not inputs to `dep-fp/v1`. A line that begins as an import and does not finish as module names plus an optional `--` comment adds one anomaly and no target. Import lines whose file is not `.lean` are side records. They leave the Lean graph.

**Holds On (Terms)** The module root for Aleph is `fm/lean`, so `Aleph/Foo.lean` is `Aleph.Foo`. `package` is not a name prefix. The fingerprint version string is `dep-fp/v1`. A complete certificate is empty unless `closure_status` is `complete`, and then it equals the fingerprint. Modifiers are stored on the record and compared by the resume key. They are not hashed into the fingerprint.

**Discharges / Extends** The Aleph inventory command was `python -m aleph_ir.inventory` on `fm/lean/Aleph` with `--module-root fm/lean`, `--revision 079cb43ad88cc92920406835325faca42f83d7eb`, `--package aleph`, and `--pinned-toolchain leanprover/lean4:v4.33.0`. It saw 920 files in 17.5 seconds: 910 Lean files classified `ok` and 10 non-Lean files classified `unsupported`.

| Aleph edge count | Pre-repair inventory | Repaired parser |
|---|---:|---:|
| Resolved | 1108 | 1108 |
| External | 404 | 403 |
| Unsupported, Lean-graph | 17 | 0 |
| Non-Lean origin | counted in the 17 | 17 |
| Unresolved edges | 421 | 403 |
| Unresolved module names | 287 | 278 |
| Complete certificates | 530 | 536 |
| Ambiguous, missing, duplicate identities | 0 | 0 |

The 17 non-Lean origin edges are the Python import lines in `0.8.3.5.1.CosmosLadderWitness.py`, `Education/build_aleph_dag.py`, `Education/validate_taxonomy.py`, and `check_import_boundary.py`. Their tokens are `collections`, `hashlib`, `json`, `os`, `re`, `subprocess`, `sys`, and `tomllib`. Those eight names, plus the prose token below, are the nine names that left the unresolved set.

`fm/lean/Aleph` contains no line of the form `import all`. Under `fm/lean/External`, 28,084 files were read as text. 127 Lean files contain 218 such lines. Each line contributes one target. The target roots are `CslibFrontier` 176, `CslibFrontierTests` 25, `Mathlib` 5, `Batteries` 4, `Init` 4, `Complexitylib` 2, and `Physlib` 2. No target remains the bare name `all`, and the text parse reported no anomaly. One recorded line is `import all CslibFrontier.Computability.Circuit.Encoding.Combinators` in `cslib-frontier-main/CslibFrontier/Computability/Circuit/Boolean/BatcherPayload.lean`. This text parse does not rebuild the External union graph. The pre-repair union counts remain the baseline for those 28,059 Lean files.

**Counterexamples / Excluded Scope**

countermodel: In `0.8.6.0.0.ProposalFidelityCore.lean` the prose line `import wiring is not yet verified (see RECEIPT lake fence).` was stored by the unanchored parser as the module `wiring`. The repaired parser records one anomaly and no target. That file, and the five Lean files whose only obstruction was this edge (`0.2.3.1.5.FutureFaithfulCompression.lean`, `0.8.6.0.1.ReentryScopeFuel.lean`, `0.8.6.0.2.DetectorCustody.lean`, `0.8.6.0.3.AuthorityFirewall.lean`, and `0.8.6.1.0.OperadicInterface.lean`), change from incomplete to complete. That is the whole of the 530 to 536 certificate change.

obstructs: A prose line that merely begins with the word `import` is still seen. `0.4.4.0.8.Breaking.lean` and `1.2.0.0.32.LocalStrategyCapacity.lean` each gain an anomaly from `import.` and `import,`. Their target lists and closure status stay as they were. Block comments are not skipped. The 218 `import all` lines are not yet edges in a rebuilt External inventory, so they do not change the pre-repair union totals. The 99 files under `Aleph/AlephExternal` were not edited, and this scan does not decide whether their module identity is `AlephExternal` or `Aleph.AlephExternal`.

**Lean / Rust / Receipt Pointers** No `lake` build and no change to `src/aleph/ir`. From `omega_engine_one_aleph_ir`, `py -3.12 -m unittest` on the inventory, fingerprint, contract, production, and remediation modules ran 145 tests. The inventory modules passed. Two failures are outside this parser: `test_remediation_slice_b` compares a `Path` string that uses a backslash on Windows, and a local Lean environment digest left `Init` unresolved.

##### AIR-C08. Smallest complete source closures

**Statement** `[AIR-C08]` (**Measured**). Among complete certificates, rank by closure size, then by the number of direct edges, then by path. Drop a closure that contains `Aleph.AlephExternal` or an unresolved edge whose root is `Mathlib`, `Batteries`, `Init`, `Std`, or `Lean`. The minimum may be a file that imports nothing. The minimum among closures with at least one edge is the first pair that carries a dependency.

**Holds On (Terms)** A closure is eligible only when `closure_status` is `complete` and the certificate equals the stored `dep-fp/v1` digest. The digest was recomputed from the stored source hashes and the resolved import names, with modifiers left out. Both selected pairs matched that recomputation. The bignum module root is the checkout directory `fm/lean/External/bignum-main`.

**Discharges / Extends** The Aleph filter removed 0 of the 536 certificates. The bignum filter removed 0 of the 16. The bignum inventory saw 42 files in 0.8 seconds: 41 Lean files classified `ok`, one non-Lean file, 69 resolved edges, one external edge, and 16 complete certificates, the same certificate count as the pre-repair bignum inventory. The external edge is `Bignum/Memory/Lemmas.lean` importing `Batteries.Data.Nat`. That file stays incomplete.

| Tree | Role | Path | Closure |
|---|---|---|---|
| Aleph | Minimum, no edge | `0.0.0.0.0.Mark.lean` | `Aleph.«0.0.0.0.0.Mark»`, digest `100736afae05a6db5e5a4e7af7c5f6f4da1ceb2d0373f0a2e2e358c3510856d3` |
| Aleph | Minimum with an edge | `0.0.0.0.1.Relation.lean` | imports `Aleph.«0.0.0.0.0.Mark»`, digest `f9f7789b7be482164de282f67e73c2a70a58d732d9aede41206d982bd31d5957` |
| bignum | Minimum, no edge | `Bignum/BitVec/Basic.lean` | `Bignum.BitVec.Basic`, digest `9d85d3a446171f42ccafdd3114860fcd8ebbb178a35fccdcb33901a1fe3b0c11` |
| bignum | Minimum with an edge | `Bignum/BitVec/Lemmas.lean` | `public import Bignum.BitVec.Basic`, digest `c8284472db051b059e258c34790bf9905fda7123db2068c861b2a3edb1dd69cd` |

The `public` modifier on `Bignum.BitVec.Lemmas` is stored. The matching recomputation does not hash it.

**Counterexamples / Excluded Scope**

countermodel: `0.0.0.0.0.Mark.lean` and `Bignum/BitVec/Basic.lean` are complete because they import nothing. A size-1 closure does not exhibit a dependency.

obstructs: These four digests are source fingerprints. They obstruct a compression claim and a claim that the External union or the Math corpus has been rebuilt. Their elaboration is AIR-C09. `Aleph.AlephExternal` did not occur in any complete Aleph closure selected here; that absence does not name the package.

**Lean / Rust / Receipt Pointers** Same inventory commands as AIR-C07, plus the bignum checkout scanned with its own directory as module root. Detect and verify were not run. Elaboration of these two pairs is AIR-C09.

##### AIR-C09. Elaboration of the two size-2 pairs

**Statement** `[AIR-C09]` (**Finitely checked**). The four files of the two size-2 closures elaborate with Lean 4.33.0, commit `d8b18978322de05a8f3dba51ef03cf5461676c17`, `x86_64-w64-windows-gnu`. Each `lean -o` exit code was 0. A second run elaborated `0.0.0.0.1.Relation.lean` with `Mark.olean` on `LEAN_PATH` and no `Mark.lean` in the source tree, and elaborated `Bignum/BitVec/Lemmas.lean` with `Basic.olean` on `LEAN_PATH` and no `Basic.lean` in the source tree. Both second runs exited 0.

**Holds On (Terms)** The sources are revision `079cb43ad88cc92920406835325faca42f83d7eb`. The binary was `leanprover/lean4:v4.33.0`. The command was the `lean` executable with `-o`. `lake` was not invoked, and the Eschaton package was not configured. `LEAN_PATH` for each pair was only that pair's output directory. Aleph's first working directory was `fm/lean`. bignum's first working directory was `fm/lean/External/bignum-main`. The `.olean` files were written under the temporary directory `aleph_ir_elab_079cb43`, outside the repository.

**Discharges / Extends**

| File | Bytes | SHA-256 |
|---|---:|---|
| `Aleph/0.0.0.0.0.Mark.olean` | 39936 | `be184e1e713dc41f4be2e8875c568bfca0e2941f2c386cdbfe030f6118ef03b5` |
| `Aleph/0.0.0.0.1.Relation.olean` | 195808 | `89def8d21930a0262567121ebd9c72dec018f82180c122b9036d7645b4d9ff39` |
| `Bignum/BitVec/Basic.olean` | 34232 | `c59159a0a6ce6714f967f6b83f74cedaaac569eefc22aa1475684619f3ed58de` |
| `Bignum/BitVec/Lemmas.olean` | 86672 | `68a5591d95ca265d5114e9cd53a37ab36d199e7e7695190d839af61cad1575df` |

`#print axioms` is in the two Aleph sources. The seven printed theorems in `0.0.0.0.0.Mark.lean`, covering `Aleph.Mark` and `Aleph.EmptyCarrier`, depend on no axioms. Twenty-three of the twenty-four printed theorems in `0.0.0.0.1.Relation.lean` depend on no axioms. `Aleph.Relation.finite_nested_attains_infCriterion` depends on `propext`, `Classical.choice`, and `Quot.sound`. Its proof uses `classical` and `Classical.byContradiction`.

The bignum sources do not print axioms. A checker outside the repository imported both elaborated modules and printed these fourteen declarations. `propext` alone: `BitVec.toBitString`, `BitVec.extractLsb'Alt`, `BitVec.overwriteLsb'Alt`, `BitVec.ofNat_mod_cancel`, `BitVec.ofNat_mod_cancel_of_ge`. `propext` and `Quot.sound`: `BitVec.setLsb`, `BitVec.overwriteLsb'`, `BitVec.toNat_lt_twoPow_length`, `BitVec.add_ofNat_ne_self`, `BitVec.toNat_add_mod_shift`. `propext`, `Classical.choice`, and `Quot.sound`: `BitVec.setLsb_getLsb`, `BitVec.overwriteLsb'_extractLsb'_low`, `BitVec.overwriteLsb'_extractLsb'_mid`, `BitVec.overwriteLsb'_extractLsb'_high`.

No printed declaration depends on an axiom outside `{propext, Classical.choice, Quot.sound}`. The four sources contain no `sorry`, no `admit`, and no `axiom`.

**Counterexamples / Excluded Scope**

countermodel: `finite_nested_attains_infCriterion` elaborates, and its axiom set is the standard three. The other twenty-three printed Relation theorems depend on no axioms.

obstructs: These four `.olean` files obstruct a claim about the other Aleph Lean files, the other bignum files, External, or `fm/lean/Math`. `aleph_ir.detect` and `aleph_ir.verify` were not run. The inventory `compile_status` column was not rewritten. This is not a compression.

**Lean / Rust / Receipt Pointers** Direct `lean -o` on the four paths named in AIR-C08. The bignum axiom checker was `axiom_check.lean` in the same temporary directory. `src/aleph/ir` was not changed. No repository Lean file was edited.

## Part IV. Recovery, construction and stable use

**Question.** If a report retains every answer we currently ask for, can we build the requested term and use the report after an operation?

**Terms.** Fix a domain, tests, protected answers, permitted operations and permitted extensions. Count realized report values when comparing report sizes. Count added generators separately.

**Result.** These are three distinct checks. For instance, on three coordinates the doubled basis recovers numerical profiles but cannot generate the middle unit vector with constants, addition and multiplication. On component paths, the same printed name can have two different printed parents. A successful repair needs a term in the specified language or a permitted extension together with its witness.

**Evidence.** [Core](lean4/One/1.0.Core.lean) covers report kernels and unary words. [Aleph](lean4/One/1.1.Aleph.lean) covers future agreement, parity, capped construction, chains and enumeration. [Consolidation](lean4/One/1.4.Consolidation.lean) supplies the remaining proofs and the tests below. [One.lean](lean4/One.lean) imports them and requests the axiom dependencies. The original [replay record](https://github.com/dbccpage/omega_codex/blob/395c1de8d751958fd5c16469ba780f7f1ac3b0d3/experiments/900_one_aleph/README.md) applies to the six standalone sources. The combined build was verified 2026-12-17 on a local mirror of the package (see Differential audit); repo CI replay remains separate.

**Limit.** Proof sketches below retain the source identifiers. Only named Lean declarations specify the formal scope. A finite replay checks its listed inputs. It does not prove an enumeration formula for all sizes or derive a carrier from One.

### What the additional proofs cover

|Source|Result and boundary|
|---|---|
|007 and 010|In `One.Kernel`, `twoReports` rules out a decoder on a colliding pair, `joint` characterizes retention of a pair, and `realized` gives a unique answer on each occupied fiber. The old `collapse`, `total` and `binary` appear as `ek_collapse`, `total_factorization` and `binary_retains_iff_injective`.|
|011 and 012|`Chains.monotone` and `broken` together refute transitivity of projected edges even for a monotone rank. `Algebra.emptyFailure` rules out the target (1,2) with an empty original test family under Boolean protection.|
|013 and 006|`One.Dual.Words` gives the split-map normal form. `Aleph.Finite.replay` checks the table and partition counts and cross-multiplies both staircase identities for sizes 1 through 8.|
|R04 and G2|`finiteUse` extracts the existence of a finite generator list. `jointPool` applies saturation to the intersection of Boolean recovery and a supplied second predicate. It does not compute a bound for preimages of capped generators. `avoid` treats forbidden targets alone.|
|R05, R07, U03, Q10|`binaryLoss` excludes a two-label code for three distinguishable answers. `modFourObstruction` isolates the doubling contradiction. `rayCover` and `noInvariantMap` supply the two-ray witness. `badLaw` and `badEK` separate monotonicity from the EK inequality.|
|G3 and T03|The five [component paths](lean4/ComponentBoundary.lean) have four displays. `displayAgrees` checks dot joining and `parentAgrees` checks deletion of the last component. Given equal displays, agreement on **any one** of parent display, length or optional last component forces equality by `distinctions`. Hence `parentStable` forces every stable refinement to be discrete.|

For G1, an existing report may have room for a distinction without permission to add a new operation. The [discussion of certification](https://github.com/dbccpage/omega_codex/blob/395c1de8d751958fd5c16469ba780f7f1ac3b0d3/experiments/900_one_aleph/gemini_002.md) supplies a related question. If two cases share a certificate and differ on permission, any function of the certificate alone still merges them (`receiptLimit`, `certificateGap`). If permission is itself reported, the identity decoder works. This conditional result gives no general conclusion about intelligent agents, recursive improvement or physical containment.

### Reading the claims

A01 and A02 refer to the supplied host and library in Parts I and II. The following arguments concern those supplied objects. “Proof” denotes a mathematical argument. “Source Lean” identifies a result in the original standalone check record.

#### Recovery

**D01 Proof** (ANA-668 C03–05). For functions p,q on X, q decodes on im p iff ker p ⊆ ker q. Necessity is substitution, sufficiency assigns the unique answer on each realized fiber. In classical sets a total decoder additionally needs surjectivity or an inhabited answer type (use a default, or evaluate an existing decoder off-image). Empty → Unit with answer Empty separates them. Uniqueness: factorization determines a decoder exactly on `im p`; off-image it is arbitrary subject to the answer type, so (given existence) the total decoder is unique iff `p` is surjective or the answer type is a subsingleton — e.g. constant `true : Unit → Bool` with answer `Unit` has a unique total decoder although `false` is unrealized. Five levels stay distinct: (1) kernel inclusion / fiber constancy, (2) realized-image decoder (existence equivalent to (1), but a function on the quotient, unique outright), (3) total decoder on all reports, (4) admitted decoder (a total decoder a stated policy accepts), (5) reconstruction/lift (recovering source or literals, e.g. a section — strictly more than answering one demand). Separations: (2)≠(3) by Empty→Unit/Empty, (3)≠(4) and (4)≠unique by policy countermodels (DA-03), (3)≠(5) since answering a demand need not recover the source. The joint report has the greatest kernel retaining both. [LaterDemand](lean4/One/1.0.Core.lean) treats finite codes and Boolean demands. Every such demand factors exactly for injective codes, since a singleton indicator exposes any collision. For finite nonempty X, supplementing p to recover x needs exactly max fiber size many auxiliary labels among fixed-alphabet side channels, by injectivity per fiber and reuse across fibers.

**D02 Proof** (CMP-008, [criterion and mergeFeasible](lean4/One/1.1.Aleph.lean) for totalized steps). For deterministic partial actions with visible failure, extend by an absorbing failure with a distinct label. Intersect kernels of all protected readouts after all words including empty — an intersection over observations, i.e. the kernel of the future-profile map, not an intersection over candidate stable equivalences, which would give the finest rather than the greatest relation (see the finite-future-kernels section and `One.Future.futureReport_greatest_five`). Prefixing gives stability. Induction puts every stable refinement inside this relation. On finite X split first by outputs then successor blocks until stationary. Each strict round adds a block, and induction identifies round k with words through length k. The limit is independent of splitting order if every outstanding split is eventually made. Required mergers must lie inside the limit and a cap on realized labels must cover its index. These conditions suffice when arbitrary class coding is allowed. The five [IR paths](lean4/ComponentBoundary.lean) have four displays and five stable classes. Parent distinguishes [A,"B.C"] from [A,B,C]. No claim about all resolvers.

**D03 Proof.** For finite moves preserving evaluation, the invariant distinguishes undirected components iff the number of realized outputs equals the component count (surjection of finite sets). Linear evaluation modulo translations by im d needs kernel exactly im d, equivalently vanishing there and rank equal to codimension. Neither test chooses an equivariant representative or proves directed termination. A stable report admits a quotient action by applying each update to any representative. Agreement of raw reports alone fails this check.

**A03 Proof on supplied Boolean operations.** XOR and constants stay affine by substitution, missing AND by its odd truth-table parity. NAND with reuse gives negation, conjunction and then disjunctive truth tables (supply constants also at arity zero). This concerns finite functions. A finite deterministic state set repeats or stops within its size on a fixed autonomous run. Unbounded storage, scheduling and interpretation remain separate terms.

#### Scope and tests

**I01 Source Lean** for the Boolean implication equivalence in [sharing](lean4/One/1.0.Core.lean). For symmetric irreflexive Boolean apartness on slots the false edges give a partition iff apartness is cotransitive. Reflexivity and symmetry are immediate, transitivity is the checked equivalence. One edge on three slots fails. Conversely complement any partition. Class minima give unique codes on ordered finite slots (regressive idempotent functions have their fixed value least in each fiber). A distinction on *values* supplies none of these slot data.

**I02 Proof.** On finite domains let w(j) count private extensions satisfying a conjunction at boundary assignment j. Disjoint private scopes give a Cartesian product on joining at fixed j, hence multiplication. Hiding sums. Induction gives substitutivity for these contexts. Renaming private ports is harmless. For even ternary parity T, T(a,b,t) and T(c,d,u) determine t,u uniquely. Requiring t=u, leaving them independent or demanding inequality gives even, arbitrary or odd quadruples (8,16,8). Every proper projection of even parity is full. Replacing sharing by an equality atom still shares slots with that atom. Reopening a hidden bit distinguishes pins 0 and 1 of equal closed count. A free bit doubles counts while preserving support.

**I03 Proof.** For finite coordinates J, weights and arbitrary profiles in ℕ^J including zero, read N_w(f)=w·f or B_w(f)=[w·f>0]. For finite tests A, N_r decodes exactly for r in rational row span. Outside it choose a separating null vector by elimination, clear denominators and split signs to get two profiles. B_r decodes exactly when supp r is a union of generator supports (empty union allowed). Otherwise add to the complement of supp r a point missed by every contained generator. Old tests agree and r separates. Thus RREF with ordered columns and union closure classify the respective kernels. For relabeling use the row projector Bᵀ(BBᵀ)⁻¹B for independent rows B over ℚ, zero for rank zero. It acts identically on the row space and kills its orthogonal complement. Supports may require exponentially many masks.

**I04 Proof.** For Boolean conjunctive tests with fresh existential bits, affine constraints give zero or a common power of two extensions by translating the homogeneous kernel. Equality and disequality test precisely complement-pair sums or hits, since a signed star isolates each pair. A cycle is feasible iff its edge XOR vanishes, by propagation along a tree. T alone permits only supports containing zero and tests each subspace {0,x} by tying active bits and pinning the rest. The zero singleton and these tests recover counts, while presence of zero collapses all such input supports for B and otherwise B recovers support. Adding disequality pins one and isolates every singleton. Distinct-slot equality uses T(abu),T(auv),T(buv), forcing a=b=v and u=0. Pin zero by all four triples on four bits (subtract equations then use odd arity). These gadgets minimize hidden bits and clauses for exact multiplicity one with those visible bits alone. Three total bits give only one independent triple, fewer give none, and the required ranks on m bits are m−1 and m respectively. Binary Boolean conjunctions with auxiliaries preserve majority (each pair of majority coordinates occurs together in some row), unlike T on 000,110,101. A larger auxiliary alphabet can encode a satisfying tuple with binary projection constraints.

**I05 Proof.** OR(x,h) gives (1,2), implication x→h gives (2,1). Tensor either with the empty test (1,1) independently per bit. Determinant ±1 per factor recovers every count. For OR with loops, existence detects the downward closure of the input support by positive pins and monotonicity. Without loops any input hitting weight ≥ n−1 passes every conjunction (set private bits high). Else test the upward cone of x by all edges touching a one of x. Missing such a one forces every other bit high. For implication either constant assignment passes every test. Otherwise isolate a mixed x up to the constants by equating each block and ordering zero-block below one-block. These describe exact B kernels, including empty support.

#### Construction

**I06 Proof.** Let S(A) use 0,1,+ and pointwise product. For target r, truncate coordinate i at rᵢ+1. Truncation respects both operations with saturated arithmetic, including overflow times zero. The target fiber is singleton. Close the generator images and constants under both operations in at most ∏(rᵢ+2) states. Every inserted state has a term by induction and every term appears by closure. Mutual generator membership decides equality. This decision need not give a shortest term or a unique syntax. Supports of S form the bounded union/intersection lattice. Its rational span consists of functions constant on equal generator columns, by multiplying affine factors separating one column from each rival and scaling.

**I07 Source Lean** ([collapseCriterion](lean4/One/1.1.Aleph.lean), C14, under the stated adjoining law). For a fixed readout, recovered tests Rec(A) are all tests constant on answer fibers. Equality of kernels and equality of generated closures define the same comparison on all finite families iff Rec(A)=S(A) for each. The law says adjoining a test preserves closure iff it was constructible. [Both implications can fail](#two-independent-losses). Keep both invariants.

**I08 Proof.** With subtraction, any finite homomorphic image of an infinite additive group identifies a nonzero difference with zero and so isolates no target. In ℤ^J instead take the integer lattice of 1 and generators, repeatedly adding products of basis rows and reducing to Hermite form. Bilinearity proves closure at stationarity, and subgroups of finite-rank free abelian groups are finitely generated (project to one coordinate and induct on the kernel), so the union has generators at a finite stage. Smith coordinates separate a nonmember by a violated divisor or reduction modulo an integer larger than a nonzero free coordinate.

### What the finite chains actually classify

**Q01 Terms.** Levels 0…n, n≥1, I=1. A lawful table L is zero below the diagonal, positive ≤n elsewhere and monotone on intervals U ordered by containment. This is exactly the level requirement for Hom(a,b) ≅ Hom(I,L(a,b)) in the chain with two additive mod-two arrows on each comparable pair. Send a pair of arrows to their sum, use identity on phase labels for the Hom bijection. Associativity and naturality reduce to addition. One may duplicate objects by a tag z with the same arrows. These are extra terms. Unit means L(1,b)=b. Base means L(a,b)≤max(1,b). EK here means **only** the inequality L(u,v)≤L(L(x,u),L(x,v)) for all triples.

**Q02 Proof.** For a family of tables take the common equality kernel of their outputs on U. Order its classes by **reachability** of containment edges. Every coordinate is monotone along paths, so a cycle forces coordinatewise equality. This is the least order making the projection monotone. Every monotone map constant on classes descends uniquely by evaluation. For arbitrary proposed partitions acyclicity between distinct classes is necessary and sufficient for exact scalar monotone coding. Topologically sort and assign increasing positive ranks. For U_n embedded in U_M extend by the maximum of 1 and all assigned ranks on contained old intervals. Thus the least M among enlarged chains retaining levels and coding exactly this kernel is max(n,number of classes). Distinct classes need distinct labels. An increasing injection into a chain need not reflect order.

**Q03 Proof.** [commonKernel](lean4/One/1.1.Aleph.lean) checks the joint equality for every n≥1. Take B_n of all base, unit tables without EK. Its quotient map is
q(a,b)=[max(1,a),max(1,b)].
The two separating tables are right endpoint and interval length, extended by zero. Thus two tables suffice and for n≥2 one cannot, since N=n(n+1)/2>n. Representatives with positive endpoints give exactly the interval containment order. Hull is join, singletons are minimal, disjoint intervals have no meet. A scalar realization at M=N on the old domain is precisely a linear extension by ranks. Counts concern restrictions, with no uniqueness asserted for arbitrary tails.

**Q04 Proof.** Write K=[1,1], C_b=[1,b]. Base or unit prevents exact scalar coding for n≥2. If K has rank 1 and C_b≤b, the b intervals ending at b≥2 need b distinct labels excluding 1 and at most b. Base forces both hypotheses, as does unit. EK also prevents coding even without either. Capacity gives M≥3. At (x,u,v)=(3,1,2) both inner values are zero so C₂≤K, while monotonicity and q give K<C₂. [ek_collapse](lean4/One/1.0.Core.lean) checks the local antisymmetry argument. This is specific to the demanded classes.

**Q05 Proof.** Without a ceiling across old levels, append intervals ending at b by decreasing left endpoint for successive b. This gives a K-first family with consistent ranks on old U_n. Requiring agreement on **all** U_N of the old enlarged carrier fails already at the next level for n≥2. The next interval [1,n+1] contains every old interval, so requires a rank >N even though n+1≤N.

**Q06 Proof.** For unit EK tables on 0…n, all entries with b<n are ≤a=L(0,0) by x=n. Hence the first row is constant a until its final n, with a∈{n−1,n} by unit (n=1 gives 1). An extension requires a=n by applying the bound one level higher. Conversely append a column of n+1 and zeros below. New triples with v=n+1 have target n+1, with x=n+1 and old v target n, and u>v is trivial. Uniqueness follows at the new top m from EK(m,1,m), forcing L(m,m)=m since the old first row is ≤m−1. Monotonicity fills that column. Conversely a lower table restricts to an upper one by the bound and the identical argument at m (first row below m equals m−1). No three successive compatible tables exist. With base but no unit only all ones above and on diagonal, or replacing the last column by n, survive. The bound gives ones before n. If L(0,n)>1 apply EK(n,0,n) to force L(n,n)=n, then monotonicity. Both pass by splitting v<n and v=n. Only all ones persists indefinitely.

#### Exact enumeration

**Q07 Proof.** Send [a,b] to cell (a,n+1−b). This reverses order into the staircase λ=(n,n−1,…,1) with coordinate order. Reverse each extension. For any partition λ padded to n rows, write xᵢ=λᵢ+n−i and m=Σλᵢ. The count is

$$F(λ)=m!\,\frac{\prod_{i<j}(x_i-x_j)}{\prod_i x_i!}.$$

Here is a proof independent of fitting initial values. At zero the Vandermonde cancels the denominator. Removing a corner in row i multiplies F by $x_i\prod_{j\ne i}(x_i-1-x_j)/(m\prod_{j\ne i}(x_i-x_j))$. Invalid rows contribute zero. For P(t)=∏(t−xᵢ), these ratios times −m are the residues of tP(t−1)/P(t) at xᵢ. Their sum is the coefficient of 1/t at infinity by partial fractions, namely $\binom n2-\sum x_i=-m$ by multiplying the factors $1-1/(t-x_i)$. Thus F satisfies the last-cell recurrence. Substituting the descending odds and cancelling gives

$$e_n=N!/\prod_{j=1}^n(2j-1)^{n+1-j},\qquad
e_{K,n}=\frac{e_n}{N}\prod_{j=1}^{n-1}\frac{2j+1}{2j}.$$

The second expression removes the top-row corner last in the reversed order. At n=5 the pair is **292864, 48048**. Ideal enumeration through n=8 is in [Aleph.Finite](lean4/One/1.1.Aleph.lean).

**Q08 Proof on fixed sum action and skeletal levels.** Every natural choice of the naming bijection on nonempty Hom sets differs by a single flip. Naturality for zero-phase arrows expanding each interval to the full one forces the same flip everywhere. The constant phase-one natural automorphism exchanges the two. To compose the names as actual endomorphisms first require L(I,I)=I (or specify transport). In a minimal skeletal coding this requires K first. Only the unflipped map preserves identity and addition. For e extensions, k K-first, the four rules allow respectively any flip, correct flip when defined, defined only, defined and correct. Raw counts are (2e,2e−k,2k,k). Identifying flips only off K-first gives (e+k,e,2k,k). Allowing all flips makes the second and fourth predicates fail invariance, with saturations first and third. None of this classifies arbitrary arrow actions.

### Two independent losses

**R01 Counterexample.** It is false that either comparison determines the other. The basis U=(100,010,001) and its double V separate all numerical profiles and all supports under B. Yet every V-term has uniform coordinate parity, excluding 010. Conversely uniform parity suffices by subtracting a common 1 externally if odd and adding doubled generators. For A={110,101} multiplication gives 100, so adjoining it changes no term closure but separates 100 and 011 on both readouts. S(A) consists exactly of (a,b,c) with a≥max(b,c), using min(b,c) copies of 111, the excess via 110 or 101 and padding via 100. A raw count is a sum of products, so multiplying two answers introduces cross terms.

**R02 Counterexample.** It is false that support lattice membership alone suffices in Gemini E2 (lines 1848–1860). For A empty, J of size two, r=(1,2), full support belongs by the free unit. No nonzero test can be adjoined without separating zero from some profile. Constant terms cannot realize r. One coordinate cannot fail since all naturals are constants. A nonempty example is A={100}, r=112.

**R03 Source Lean** ([repair](lean4/One/1.1.Aleph.lean), corrected criterion). Allow any finite nonnegative integer generator extension preserving B on all profiles. Let H be the union/intersection closure of the original supports including ∅ but **without adjoining J**. Then r becomes constructible iff some integer 0≤c≤min r satisfies supp(r−c·1)∈H (empty coordinates trivial). Lean proves the equivalent offset form c≤r with {i : c<rᵢ} a nonempty finite meet of unions. Each term uses finitely many added generators.

**R04 Proof.** Under N protection replace the generator pool by all nonnegative integer points of the rational span. Under both protections also require each added support in the original union closure. Necessity is I03 and sufficiency follows because a term uses finitely many generators. This gives a finite decision even for both. For each capped vector from I06 and eligible support, require exact small coordinates, lower bounds at overflow, prescribed zeros and the integer equations cutting out the span. Feasibility is an existential Presburger problem. T01 asks for explicit bounds. For a finite forbidden set F alone, a safe generating extension exists iff S(A∪{r}) avoids F by inclusion. Combining the protections requires the **same** extension.

**R05 Counterexample.** It is false that carrier size determines available repair. For p=0001,q=0110, three answer pairs suffice on four cases, but no binary report works. Pairing can be available or forbidden on the same data. For p constant on three states and T=(0,2,2), the partition 01|2 refines the observational quotient but fails stability. A restriction to two states cannot witness this intermediate-partition failure. Requiring all binary demands makes compression impossible by D01. Distinguish proved exhaustion, refusal of permission and a search timeout.

### Coefficients matter

**R06 Proof.** In a complex starting in degree zero, a closed r is repairable by an old primitive iff [r]=0 in H¹. Over a field, outside the image extend an image basis by r to obtain an annihilator evaluating to 1 on r. Over ℤ/p², maps to prime fields miss the nonzero multiple p, whereas sending 1 to 1/p² mod ℤ detects it. Integral involutions swapping basis vectors and diag(1,−1) differ mod 2 but are conjugate after inverting 2 using the sum and difference basis.

**R07 Proof.** Killing a nonzero class rules out injectivity on H¹. For extension of C⁰ alone by a free generator e with de=r, new kernel modulo old kernel is the annihilator of [r] by projection to the e coefficient. For multiplication by 2 over ℤ and r=1 this adds ℤ. Over a principal ideal domain with annihilator (m) nonzero choose da=mr and impose me=a. Old C⁰ embeds since tm=0 implies t=0. Every new cycle has e coefficient divisible by m and reduces to an old cycle. Thus H⁰ survives and H¹ loses exactly the cyclic submodule. Over ℤ/4 with the same differential, preserving H⁰ in an injective extension forces 2e−1 to be old 0 or 2. Doubling gives old 2=0, impossible. This example does not classify all coefficient rings.

### Unary words and witnesses

**U01 Proof.** See [allModels, infiniteOrbit and noPair](lean4/One/1.0.Core.lean). Supply a≠b, unary L,F and FL=id on a common carrier. Both identity and simultaneous swap on two points preserve the distinction. These exhaust the two-point cases since L is injective. Infinitude needs more, e.g. a outside im L gives distinct iterates by cancellation. FL→empty shortens and has no self-overlap, so disjoint deletions commute and induction gives unique words LᵐFⁿ. Composition cancels min(n,p) in LᵐFⁿLᵖFᑫ. With both inverse laws the normal form is integer displacement. Without equations use raw words. Evaluation gives the unique homomorphism from the indicated free syntax, with apartness generated only as required. An equation in a chosen model may identify distinct words. Structural induction gives at most one dependent variable per term, excluding injective pairing on nontrivial carriers.

**U02 Counterexample.** It is false that the free pointed algebra always has a coarsest distinction-preserving quotient. Identity merges a with La, swap merges La with b, joint coarsening loses the witness. Non-apartness needs I01. In contrast D02 fixes observations. For split maps between sorts, any extra point y outside im L collides with LFy under F. A one-point base and two-point total space suffice. Injective F forces LF=id. If outputs are instead nonempty subsets of k labels, at most 2ᵏ−1 distinguishable states fit, attained by all subsets except empty. This changes observations.

**U03 Proof.** For the constant-zero endomap on two points cover by two disjoint ℕ rays advanced by successor, projecting each head to 1 and the rest to 0. Swapping rays has no fixed point. Any map from an initial nonempty surjective cover commuting with projection and update would equal its swap, impossible. A pointed version is a different category. For internal fresh injective witnesses of unordered unequal pairs among n≥2 points, n(n−1)/2≤n and freshness leaves n=3 with the third point forced. Directed pairs need n(n−1) slots and freshness rules out n=2 too. Finite binary trees with ordered pairing supply a countable model. Dropping injectivity and requiring symmetric recovery w(x,w(x,y))=y gives triples covering each pair exactly once, and conversely.

### Where the chain arguments break

**Q09 Counterexample.** [Projected edges](lean4/One/1.1.Aleph.lean) need not be transitive. On U₂ take 00→1, 11,01,22→2, 12→3, 02→4. This is monotone and extends to level 4 by Q02. The first two classes compare via 00⊂01 and the next two via 22⊂12, but 00 is outside 12. On U₁ only two strict comparisons into the same top exist, so no such three-class chain occurs. Three output levels cannot witness this failure since the largest value occurs at the full interval. For a same-carrier example take U₄ and assign 4 to every interval ending above 2. Unlike Q03, arbitrary families require reachability. Even convex blocks may cycle (two disjoint chains with reversed block colors). Exact tag classes at constant level colored 0,1,0 along a three-cell chain also cycle. Tag equality differs from isomorphism.

**Q10 Counterexample.** It is false that an arbitrary nontrivial kernel obstructs EK (Max 50 compression lemma). Q06's last-column example has two classes and passes EK. Conversely on 0,1,2 the table 222/011/001 gives a lawful naming bijection but fails EK at x=0,u=0,v=1 since 2>1. Actual arrows for the composable chain 0→0→1 exist. In the disconnected three-object groupoid with only phase endomorphisms name diagonal pairs at I and others at 0. Triple (I,0,v) needs 0→I, absent, though no corresponding composite exists. Actual composition, its transport through bijections and an internal operation at every triple have different types.

**Q11 Counterexample.** It is false that strict unit forces additive object tags. Use unit levels and choose tag z_B on every pair, independent of A, keeping sum on arrows. This is functorial and strict on I, yet disagrees for z_A=1. Constant shifts alone miss it. Isomorphic objects need equal levels. Composing I→L(I,I) with itself without an identification is **ILL-TYPED**. Even at equal levels a literal equality of tagged objects needs a convention. At n=2, e=2,k=1, Q08 gives pointed (3,2,2,1), differing from raw (4,3,2,1). Naming the identity breaks a symmetry. The bare inequality alone allows swapping labels. A weaker equivalence such as literal equality also preserves the strict predicate.

**Q12 Counterexample.** It is false that phase representability forces closed types. Any candidate terminal has two endomorphisms. A product of A,B tested from level zero would require four arrows instead of two. A thin chain loses the endomorphism witness. Finite sets with function sets give the naming bijection and products, without requiring compact duals (in a cartesian category a dual forces identity to factor through the terminal object by yanking). Conversely both triangle identities give inverse naming and evaluation by cancellation without a dagger. A one-object phase group with tensor addition is compact and has no terminal. A two-element endomorphism monoid need not be a group (idempotent zero). A countable finite syntax cannot distinctly name uncountably many complex rays. None of these arguments rules out arbitrary encodings or selects measurements.

**Q13 Open** for unrestricted co-Kleisli closure. The zero comonad gives singleton hom sets. Direct sums give products by pairing linear maps out of !C, but linearity of an exponential bijection is extra. Max 06 substitutes the dimension of the exponential at A=0 for the dimension at arbitrary A. Even the numerical recurrence admits exponential growth. The constant-positive-dimension subcase is impossible. Naturality makes the counit image invariant under all automorphisms, hence zero in dimension above the bound. Embeddings force it zero everywhere, violating the counit law. If !0=0, cartesian closure would make every Hom(A,B) singleton by testing at terminal zero.

**Q14 Counterexample.** It is false that an invariant always supplies a symmetric representative. On a binary four-cycle, vertex switches preserve parity and propagation along three edges connects any two equal-parity labelings. A rotation-fixed labeling is constant and hence even. The odd orbit has no such representative. Over rationals with fixed sum one, uniform quarters are rotation-fixed. The binary obstruction calls for a symmetry choice, not a particular data structure.

### Which finish line?

|Property sought|Domain, comparison and observations|Verdict|
|---|---|---|
|Syntax|Unary words modulo FL, compare by allowed equations|U01 gives terminating unique representatives. Extra equations change it|
|Semantics|All split algebras, equality under every interpretation|Free-word model distinguishes different normal words. One two-point model cannot|
|Observation|All nonnegative profiles, equal raw N or B answers|I03 exact for explicit finite A. Restricted profile sets may merge more|
|Representation|Reachable U classes, exact level equality|Q02 exact in an enlarged chain. Q04 rules out base plus faithfulness|
|Construction and decision|Finite generators, exact target equality under I06|Decidable independently of recovery. R01 separates both ways|
|Normalization|Moves modulo connectedness with evaluation visible|D03 tests separation. Q14 blocks equivariant section. A self-loop defeats termination even with singleton quotient|
|Composition|Finite words with failures visible|D02 necessary and sufficient. Q04 blocks a different internal composition requirement|
|Minimality|Retain demands among arbitrary finite reports, cost realized values|D02 index. U02 blocks an unrestricted least quotient. No byte optimum follows|
|Computational universality|Simulation of arbitrary unbounded programs with halting and output visible|No such simulation follows from A03. A closed fixed finite autonomous machine has bounded distinct states|
|Faithful translation|Source versus IR under a named family of contexts|Need preservation and reflection plus operational simulation when execution is claimed. Five paths establish only their fixture|

For the present experiments the required goals are explicit semantics, faithful relative observation and stability for promised uses. Add construction when promising synthesis, and decidability for an algorithm. A canonical section, universal machine and shortest code are separate demands. One's reading has no internal domain for these tests. Aleph needs a source-specific bridge for each claimed use.

### Source and open questions

The [review](https://github.com/dbccpage/omega_codex/blob/395c1de8d751958fd5c16469ba780f7f1ac3b0d3/experiments/900_one_aleph/001_review_and_disposition.md) and [126-row source map](https://github.com/dbccpage/omega_codex/blob/395c1de8d751958fd5c16469ba780f7f1ac3b0d3/experiments/900_one_aleph/005_provenance.tsv) preserve the earlier evidence. The [terms](https://github.com/dbccpage/omega_codex/blob/395c1de8d751958fd5c16469ba780f7f1ac3b0d3/experiments/900_one_aleph/RESEARCH_CONTRACT.md), [mathematical spine](https://github.com/dbccpage/omega_codex/blob/395c1de8d751958fd5c16469ba780f7f1ac3b0d3/experiments/900_one_aleph/000_mathematical_spine.md) and [counterexamples](https://github.com/dbccpage/omega_codex/blob/395c1de8d751958fd5c16469ba780f7f1ac3b0d3/experiments/900_one_aleph/002_obstructions.md) fix the original scope. The [twenty targets](https://github.com/dbccpage/omega_codex/blob/395c1de8d751958fd5c16469ba780f7f1ac3b0d3/experiments/900_one_aleph/003_frontier_dag.md) and [three assignments](https://github.com/dbccpage/omega_codex/blob/395c1de8d751958fd5c16469ba780f7f1ac3b0d3/experiments/900_one_aleph/004_next_three_prompts.md) record the research agenda at consolidation. T01 still needs explicit bounds on legal representatives and T02 still needs exhaustive ambient-size classifications. T03 above concerns only the five named paths.

## Differential audit (2026-12-17)

Independent review of Astra's reconstruction against nine supplied attachments
(Aleph.md, Aleph.patch = PR #1499, receipt/Replay, PFP016Audit, gemini,
gemini_alpha_ir, fugu, merged_aleph). Full ledger: `DIFFERENTIAL_AUDIT.md`.
New verified Lean: `lean4/One/DifferentialAudit/` (core-only, Lean 4.33.0,
no sorry/new axioms; imports the `One.Core`/`One.Aleph`/`One.Future`/
`One.LocalCuts` owners rather than duplicating them, and is imported by
`lean4/One.lean`). Final-repair receipt (2026-12-17, local mirror of the package with the
staged modules overlaid; not a repo CI run, not pushed): `lake build One`
exit 0 at pinned Lean 4.33.0 (12 linter warnings, 11 in `One/Future.lean`,
no errors), 139 `#print axioms` principals in `One.lean` depend only on
subsets of {propext, Classical.choice, Quot.sound}, no `sorryAx`. This
supersedes the earlier 132-principal receipt; the stale
`kernel_agreement` principal (theorem re-owned as
`kernel_retains_no_obstruction`) is repaired in the same pass. This also discharges
the pinned 4.33.0 replay for SG-AIR-01/02 (`AlephIR.SymbolGame.*`, axiom-free);
SG-AIR-03 (ANA-051 `GrammarRewriting.lean`, outside this package) remains
4.35.0-only. Python: finite-model tests pass 8/8 (run directly; pytest not
installed in the checking environment); `docs/observation_construction.py`
is split from `docs/test_observation_construction.py` and its 9 tests
pass run directly (see ALEPH-C14). PR #1499 is already merged; the patch was
not re-applied. `experiments/alephir/` is absent from main `a66b2e00`, so its
receipt (pinned at PR #1499 head `5434b4cd`) is historical provenance, not
authority for current source.

The audit results sit on the spine stated at the front of this paper:

```text
Witnessed distinction (equal report, unequal demand)
  -> Demand fixed -> Kernel inclusion / joint refinement
  -> Stable future kernel N_T(q)   [label, report, refusal, exact cost]
  -> Normalization (finite bound d = |X| - |im q|; strict refinements,
  |   detection iterate, distinguishing length are distinct quantities)
  -> Separating continuation (shortest, minimality-certified;
  |   countdown sharpness at d, none at d-1;
  |   joint law N_T(jointList qs) = N_T(const) ∩ ⋂ N_T(q), empty family
  |   is the constant-demand kernel, not total)
  -> Admitted reconstruction (realized / total / admitted decoding are
  |   distinct levels; uniqueness holds on the realized image, off-image
  |   freedom is codomain-dependent — a subsingleton answer type makes a
  |   total decoder unique even with unrealized reports)
  -> Lift or typed refusal (repair / certified exhaustion relative to a
      declared algebra / refusal; zero budget is pending, not exhaustion;
      a receipt is never authority)
```

Two boundaries guard the ends of the chain. Beside lift/forget:
unrestricted rewriting reachability collapses — with removal and
identification admitted, any nonempty state reaches any nonempty state, so
no obstruction persists; persistence is bought by refusal/permission terms,
not by lift-and-forget alone, and colliding writing is not identification.
Beside normal-form existence: maximal is not greatest (incomparable maximal
separating congruences, DA-07), conditional uniqueness/routing (GBQNF/DHNF)
is not existence, and the gemini N1 RREF module neither elaborates on
4.33.0 (17 errors) nor excludes ragged matrices — certificate structure is
not an algorithm. A canonical kernel remains an observational quotient, not
a reconstruction: identical kernels coexist with different values,
operations, sum/product structure, literals, and authority. Physics
boundaries unchanged: CHSH ≤ 2 only under a positive joint law, PR box = 4,
no Tsirelson/Hilbert derivation without added Terms. Strongest results, and what they buy an IR below Lean: (1) unconditional
greatest stable kernel and heterogeneous joint law
(`One.Future.mergeable_greatest`, `futureReport_greatest_five`, `exists_coarsestWitness`,
`mergeable_hetFamily`) — a canonical quotient for a demand family with no
encoding into a common codomain; (2) shortest separating word with
minimality certificate and three distinct sharp quantities
(`extractSep_minimal`, `countdown_three_quantities`) — minimal witnesses,
with splitting steps, detection horizon, and distinguishing length not
conflated; (3) reachability collapse versus the weakest persistence
restriction (`unrestricted_reach_iff`, `weakest_restriction`,
`refusedReach_carries_apart`) — refusal terms are load-bearing and the
maximal permissive restriction is characterized, not guessed; (4) maximal
is not greatest and no equivariant representative exists
(`sep_no_common_upper_bound`, `maximal_vs_greatest_contract`, `no_largest`,
`no_natural_representative`) — canonicalization needs a stated demand and
family, it is not free; (5) certificate, admission, and authority are
separate layers (`verifyRREF_sound`, `admitted_id_iff_paid`,
`receipt_never_authority`) — a checker accepting a shape establishes neither
uniqueness, nor admission, nor authority. Open: repo CI replay of the
combined build (the receipt above is a local mirror; `pr-fast` failure from
stale `anomalon.omega_engine…pr_fast_gate` / `omega_engine/crates_rs` paths
is pre-existing and unrelated; verified only from workflow text in the
local mirror, absence on current main not re-verified), SG-AIR-03 pinned
replay, RREF uniqueness under the full contract — the truncated
row-space invariant is now proved (`spanW_rowEquivalent`); the exact
remaining obligation is the pure shape lemma
`RREFUniquenessObligation`, and checker completeness, certificate
existence and production remain separate unproved obligations —
fm/lean owner aliasing if that package becomes a dependency, the
11 `One/Future.lean` linter warnings,
per-mechanism sub-Mark independence models.

## Part V. Structural admission: what the historical systems became

The historical PREGEN, Genesis, MSS-N, and Eschaton material is not a
second foundation beside MinusOne, One, and Aleph, and it is not preserved
as one. What survives of it is mathematics, stated here in the current
architecture; the full disposition of the seventeen source files is in
`CONSOLIDATION_LEDGER.md`. Two of its results were already the kernel
obstruction: forced separation and replay necessity are
`One.Kernel.O_blocks_factors` and `One.Kernel.Factors`. Most of the rest
was not in the Lean estate at all, and this part says so rather than
renaming it into existence.

An admission is not a level. The MSS-N enumeration (Levels 00–100) is
eliminated as structure and replaced by demand-relative admission: a node
with a kind, the demands it answers, and the admissions it presupposes
(`One.StructuralAdmission.Admission`), available when its presuppositions
are done (`Available`). Availability is not a total order
(`availability_not_total`): incomparable presuppositions give
incomparable admissions, and no global container or rank is imposed.
Thirty-eight historical levels introduce genuinely independent structure
and survive as candidate admission nodes; thirty-seven are compositions
or examples; the remainder was apparatus. None is formalized yet, and the
ledger lists them as OPEN rather than absorbed.

Admission kinds remain distinct because their contracts differ. Datum,
form, and instance add structure; a uniform rule is a derivability
disjunction; a requirement records a demand and supplies nothing
(`requirement_not_supply`). The five kinds therefore do not collapse into
`LawfulLift`, and their operational semantics are still unowned.

Absence of a witness is not a witnessed negative. That distinction, which
the historical material repeatedly paid for, is now a type
(`One.StructuralAdmission.Verdict`): `absent`, `witnessedNegative`, and
`witnessedPositive` are distinct by construction, and no constant report
can carry both. Mirror transport likewise needs a law, not a shared
report: channels agreeing on every report can disagree on the receipt
(`shared_report_not_transport`), so receipts travel only under an explicit
per-type transport law, which remains to be formalized.

Minimality is grammar- and cost-relative. The tied minima of the
historical material survive in that form only: under a declared cost both
responses can be minimal with no unique minimum
(`tied_minimum_not_unique`), and uniqueness appears when the grammar is
restricted (`minimum_unique_on_singleton_grammar`). The μ₁ tie and μ₂
uniqueness are not yet formalized and are not claimed here. Refinement and
quotient are different directions (`refinement_not_quotient`); the
estate's three Lift owners and five Forget notions are not yet unified,
and the historical normal-form names, whose bodies are absent, are not
identified with Aleph normal forms.

MinusOne eliminates the ambient carrier, primitive equality,
irreflexivity-as-axiom, symmetric apartness, the transition primitive, and
the primitive observation quotient. It does not eliminate its own
Tok/verdict/Glue duality, tier contracts, or replay/provenance, and it
currently has two owners in two islands with no import edge into the main
component. PreMark — `Read`/`Natural` beneath the mark — exists twice and
is named nowhere. Those merges are the next mathematical obligations, in
that order, before any historical source file is retired.
