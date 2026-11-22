# OmegaOne · What can two parties establish from a mark?

A received `<>` supplies less than U0. On the repository's terms, the receiver can identify two different byte values in one frame. To call them two occupants of an intended carrier, the parties need an interpretation. To say those are **all** its occupants, they also need coverage. Even the weaker signal “a frame of length two arrived” fits both `<>` and `><`. Lean proves that a judge receiving just that length cannot reproduce the exact receiver. The two-party checker below makes mark, edge and roster judgments executable. [DER-9148 receiver](../../../lean4/WitnessedDifference/BoundaryReceipt.lean) · [Two licensed interpretations disagree at position zero](../../../dag/derivations/owe_05_occurrence_license/mark_byte_positions.md)

## Fugu’s proposal and its independent check

Fugu Ultra v2.0 proposed a local proposition: in a fixed scope, some distinct x and y stand in a symmetric relation E. The witnesses can be hidden in Lean’s `Prop` or by propositional truncation in Cubical Agda. Its comparison holds the intended carrier fixed, allows uniform interpretation of the observation, and tests strictness by finding a carrier on which the reverse expansion fails. The question was sent once. The terminal stream identifies response `resp-e3eca8b200ca`. Usage was 1,041 input and 11,966 output tokens, plus 17,625 orchestration input and 40,456 orchestration output tokens. At the campaign’s rates the estimate is **$1.665990**. [Exact question](fugu_prompt.md) · [Fugu’s returned answer](fugu_reply.json) · [Verified provider receipt](fugu_receipt.json)

Lean establishes the precise implication. From any repository U0, take the symmetric graph of its partner. The orbit term gives an endpoint inside a propositional proof, and freeness gives a distinct neighbor. **Decidable equality is unnecessary here.** It enters Fugu’s executable test of two supplied names. The three-point carrier with the sole undirected edge 0—1 satisfies the local proposition and has no possible U0 structure on that same carrier. For the symmetric graph of any given operation, the local proposition is equivalent to the existence of just one input moved by the operation. This last equivalence isolates exactly how little of a global partner’s behavior that observation can see. Cubical Agda independently maps an unpointed U0 into the truncated existence of a distinct edge of its partner graph and rejects every U0 expansion of the three-point carrier. Its orbit center stays truncated throughout. [Lean checks](../../../lean4/WitnessedDifference/OmegaOneHandoff.lean) · [Cubical Agda proof](TruncatedEdge.agda)

The local proposition says that an edge exists. Interpreting its relation as an actual handoff costs independently bound records of what occurred. Fugu suggested matching send/receive roles and report identities, with a separate binding adapter. That is a different wire format from the two-sheet prototype below. Its authenticated adapter and its proposed Alloy trial remain proposals. Both wordings leave open which parties or occupants the agreed record denotes.

## A smaller starting question

Fix the comparison class to structures with an undirected, irreflexive relation in which a vertex has at most one neighbor. The target is to classify the occupants reachable from a witnessed edge. The input supplies the relation, its laws, and an edge from a to b. A zero-length walk ends at a. In a longer walk the next edge must go from a to b or from b to a, by symmetry and uniqueness of the neighbor. Induction classifies every reachable endpoint, and both endpoints are reachable. This proof needs neither an operation defined on the whole carrier nor a term connecting every occupant to the starting edge.

The **local conclusion is strictly weaker** than classifying the entire carrier. A four-vertex system with two disjoint edges gives exactly the same walks and endpoint readings in the first component. Supplying a path from a to each occupant rules out that extension. The Agda proof then constructs inverse maps between the whole carrier and two bits. Its edge input contains the endpoints as ordered data, which pays for the bit names. OWE-203 instead has its orbit witness in Lean's `Prop`. The Agda result does not extract an orientation from that witness. No global minimality claim follows. [Agda proof and four-vertex control](OmegaOne.agda) · [U0 and its relation characterization](../../../lean4/research/unnamed_structure/C2/UnnamedStructure.lean) · [Existing apartness-first comparison](../../../lean4/research/unnamed_structure/C3/ApartFirst.lean)

## What the OmegaOne checker accepts

The object language has three claims. Each input contains two sheets. The finite names and scope identifiers are natural numbers. The two parties are presumed to use the same interpretation of a scope identifier. The checker compares their records.

| Claim | Required records |
| --- | --- |
| `mark` | Both sheets give the same scope and the exact frame [60,62]. |
| `edge` | In addition, both give the same two distinct endpoint names, in either order. |
| `whole` | In addition, both give a finite roster whose set of names is exactly those two endpoints. |

Run from the repository root. The command accepts a reversed handoff. Appending a third name to either roster makes `whole` refuse while `edge` still accepts. Removing both edge fields leaves only `mark` available.

```sh
python experiments/grade5_campaign/omegaone/omegaone.py <<'JSON'
{"claim":"whole","sheets":[{"scope":7,"frame":[60,62],"edge":[3,8],"roster":[3,8]},{"scope":7,"frame":[60,62],"edge":[8,3],"roster":[8,3]}]}
JSON
```

A third occupant **omitted by both parties** leaves this exact input intact. OmegaOne still accepts the finite roster claim in that case. Its interpretation as a statement about the actual carrier needs an independently total, faithful interpretation, on each sheet. Agreement on shared names is the additional term identifying which individual each name denotes across the sheets. The checker also consumes two records without authenticating their authors or performing a handoff. Python supplies parsing, integer equality and execution. Lean gives a separate typed definition of the judgments and checks the interpretation theorem. Adding an instruction that always asserts coverage would merely move coverage into the trusted rules. [Independent executable](omegaone.py) · [Lean semantics and interpretation theorem](../../../lean4/WitnessedDifference/OmegaOneHandoff.lean)

## What the other hosts check

- **Lean 4.33.0.** The three typed judgments can be inspected independently of the Python parser. Swapping the sheets or reversing a recorded edge preserves the decision. The whole-carrier conclusion exposes the required interpretation. The typed replay agreed on all 30,000 cases formed from three claims and two independently varied sets of 100 sheets. Of the 18 Lean declaration audits, eight report no axioms, one reports only `propext`, and nine report `propext` and `Quot.sound`. [Lean checker](../../../lean4/WitnessedDifference/OmegaOneHandoff.lean) · [Replay](replay.py)
- **Agda 2.8.0.1.** The constructive walk classification above checks in safe mode, without K, postulates, library imports or decidable carrier equality. The input supplying paths to every occupant appears explicitly in the whole-carrier result. [Agda module](OmegaOne.agda)
- **SMT-LIB with Z3 4.13.3.** An independent model test returns `sat, unsat, sat`. A named third occupant is consistent with the two edge readings, inconsistent after adding full support for that single edge, and full support itself is consistent. This tests model existence in a stated relational language. The host supplies domain identity and quantification. [Solver input](support.smt2)

The practical case for OmegaOne is a small rulebook two parties can replay without installing a theorem prover. This prototype interprets three judgments. Lean and Agda can already express the terms that matter here. A case for a larger kernel would need a specific additional judgment, an operational example that needs it, and a soundness comparison with the existing hosts. [OWE-01 and the cost of the host](../../../atlas/reconstruction_steps.tsv) · [Fugu question](fugu_prompt.md)

With the registered Lean module built, the following commands replay the three tracks. Run the Agda command from a temporary copy if the generated interface file should stay outside the checkout.

```sh
python experiments/grade5_campaign/omegaone/replay.py
(cd experiments/grade5_campaign/omegaone && agda --no-libraries --safe --without-K OmegaOne.agda)
(cd experiments/grade5_campaign/omegaone && agda --no-libraries --safe --cubical TruncatedEdge.agda)
z3 experiments/grade5_campaign/omegaone/support.smt2
```
