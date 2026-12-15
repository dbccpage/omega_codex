# 1. Strongest proposed compression, and the derivation that got there

The strongest compression I can extract from the supplied evidence is this: **the only irreducible datum is a witnessed irreflexive distinction between two readings of the same carrier, and everything else — lift, forget, repair, obstruction, normal form — is a posture taken by a demand relative to a repertoire of admissible comparisons, not a property of the carrier itself.**

Derivation, in the sense of reconstruction from the evidence, proceeds by stripping rather than by building:

1. The ship comparison is presented as clock comparisons, changes, comparisons between changes, and comparisons of comparisons. No geometry, no spacetime container, no absolute duration is required to state the contrast. What is required is a *pair of readings* on a carrier and a *rule for when two readings count as the same*. The moldy/fresh sandwich is a qualitative comparison, not a quantitative clock. So the first compression is: **a carrier plus a family of admissible equivalence relations on it, with no privileged one.**

2. The collision `O(p,q)(a,b) iff p(a)=p(b) and q(a)≠q(b)` shows that a single carrier can support two readouts whose kernels intersect non-trivially but whose joint report identifies some pairs and separates others. The four-case table shows that `b` and `c` are identified by `p` but separated by `q`, and the joint report `s=(p,q)` identifies `b` with `c` while preserving all distinctions of `p` and recovering `q`. The claim that a repair cannot shrink the carrier is false on this evidence: the joint report has image size 3 on a 4-case carrier. So the second compression is: **a repair is a choice of a coarser equivalence that preserves some demanded distinctions and forgets others; shrinking is possible when the demand permits it.**

3. The `K* = K_p ∩ K_q` statement is the coarsest equivalence preserving both readouts, *in a metatheory that already has kernels and intersection*. The prompt explicitly says that metatheory is not shown to be forced. So the third compression is: **the intersection kernel is a conditional construction, available only when the metatheory already supplies the machinery to form it. It is not a primitive.**

4. The Aleph IR example shows that two module paths flatten to the same display string but have different parents. Any function of the flattened string alone returns one answer; the component boundary is a demand the flat report cannot meet. So the fourth compression is: **a report can be faithful to one demand and blind to another; flatness is a forgetting that is lawful under some demands and obstructive under others.**

5. The two normal-form seats (`pdnf` and `lift_ledger`) are contract blurbs, not theorems. They say: one routes defects in a derivation regime; the other says a projection after a scale step recovers the coarse state on a supported subspace, and a lawful step changes the scale index by one. They are *postures* (at_rest, in_motion) on a family (derivation, transport). So the fifth compression is: **a normal form is a declared posture on a declared family, not a universal minimum description. It is a contract, not a derivation.**

Putting these together, the strongest compression is:

> **A situation is a carrier X, a family of admissible readouts (each a function from X to some value space), and a demand that selects which distinctions must be preserved. A repair is a new readout (or equivalence) that preserves the demanded distinctions and may forget others. Lift and forget are not two operations; they are two readings of the same act of choosing a coarser or finer equivalence relative to a demand. The only primitive is a witnessed irreflexive distinction between two readings on the same carrier, plus a declared demand that says which distinctions matter. Everything else is a posture, a contract, or a metatheoretic construction that may or may not be available.**

This is not a formal object named One. It is a compression of what the evidence refuses to let us smuggle in.

# 2. Strongest rival construction or impossibility

The strongest rival is that **lift and forget are not two readings of one operation; they are two genuinely distinct primitives that cannot be compressed into a single act without presupposing domains, maps, identity, order, or an external witness, and any attempt to compress them either smuggles in a decoder or collapses into a trivial constant.**

The rival construction runs as follows:

- A *lift* is a passage from a coarse reading to a finer one, or from a report to a state that supports more distinctions. It requires a notion of "more structure" and a direction.
- A *forget* is a passage from a fine reading to a coarse one, or from a state to a report that preserves only some distinctions. It requires a notion of "less structure" and a direction.
- If you try to say they are the same act read twice, you need a symmetry or an involution that exchanges coarse and fine. That symmetry is not given by a witnessed irreflexive distinction alone; it requires a pairing of readings that are inverses in some sense, or at least a common carrier on which both act and a rule that says when one is the "lift" of the other.
- The collision shows that `p` and `q` can be such that no decoder `d` satisfies `q = d ∘ p`. That is an obstruction, not a symmetry. The joint report `s` is not a lift of `p` or a forget of `q`; it is a third reading that preserves some distinctions of both and identifies `b` with `c`. It does not exhibit a direction from coarse to fine or fine to coarse; it exhibits a *choice of which distinctions to keep*.
- The Aleph IR example shows that the flattened string loses the parent distinction. Recovering the parent is not a forget; it is a lift that requires access to the component boundary, which the flat report does not carry. The flat report is not a coarser equivalence on the same carrier; it is a different carrier (the string) with a different admissible comparison.

The smallest counterexample that separates lift and forget as two readings of one operation:

Take a carrier `X = {a,b,c}`. Let `p` identify `a` and `b` (so `p(a)=p(b)≠p(c)`). Let `q` separate all three. Then:
- `p` is coarser than `q`. Forgetting from `q` to `p` is lawful if the demand only requires the distinction `c` vs `a,b`.
- Lifting from `p` to `q` is not possible without additional information: `p` does not carry enough to recover `q`. There is no decoder `d` with `q = d ∘ p` because `p(a)=p(b)` but `q(a)≠q(b)`.
- The joint report `s = (p,q)` is not a lift of `p` (it adds distinctions) and not a forget of `q` (it keeps all distinctions of `q`). It is a *third* reading that happens to identify `a` and `b` (because `p` does) and keep `c` separate. It is not symmetric in any sense that would make lift and forget two readings of the same act.

If you insist that lift and forget are one operation, you must either:
- Smuggle in a decoder (hidden decoder is not compression), or
- Declare that the operation is "change the equivalence relation" without direction, which loses the distinction between adding and removing distinctions, or
- Presuppose a total order on equivalences (fine to coarse) which is not forced by the evidence.

So the rival is: **lift and forget are not compressible into one primitive without loss; the collision and the Aleph IR example show that the direction of information flow (what is preserved, what is recovered, what is obstructed) matters, and that direction is not a mere reading.**

# 3. Primitive commitments that survive, and why

The following commitments survive the compression attempt, because the evidence repeatedly uses them and refuses to let them be eliminated:

1. **A carrier.** Not a "world of things" or an emptiness waiting for things, but a place where two readings can be compared. The ship comparison, the four-case table, the Aleph IR paths, all presuppose a carrier on which readings act. The carrier is not an ontological container; it is the site of comparison. It survives because without it there is no "same carrier" for the irreflexive distinction to be witnessed.

2. **A witnessed irreflexive distinction between two readings on the same carrier.** The collision is defined by `p(a)=p(b) and q(a)≠q(b)`. That is a witnessed distinction: the same pair `a,b` is identified by one reading and separated by another. The Aleph IR example witnesses the same flattened display with different parents. This distinction is irreflexive (a reading does not distinguish a from a) and witnessed (there is a pair that exhibits it). It survives because it is the minimal datum that generates the collision and the obstruction.

3. **A demand that selects which distinctions must be preserved.** The collision says "no decoder satisfies `q = d ∘ p`" — that is a demand failure. The joint report `s` preserves every distinction of `p` and recovers `q` — that is a demand success. The Aleph IR flat report cannot meet the parent-demand. The normal forms declare postures (at_rest, in_motion) on families (derivation, transport) — those are declared demands. The demand survives because without it, "repair", "obstruction", "lift", "forget" have no criterion.

4. **A repertoire of admissible comparisons (or operations) on the carrier.** The equivalence `x ~ y iff for every word w in G*, O(w(x)) = O(w(y))` uses a repertoire `G*` of total operations. The collision uses `p` and `q` as supplied reports. The Aleph IR example uses module paths and flattening as admissible operations. The repertoire survives because the coarsest stable partition is defined relative to it; change the repertoire, change the equivalence.

5. **A metatheory that can form kernels, intersections, and compositions, when needed.** The statement `K* = K_p ∩ K_q` is conditional on that metatheory. The collision uses composition `d ∘ p`. The Aleph IR example uses flattening and parent extraction. These are not forced primitives; they are available tools. They survive as *conditional* commitments: when the metatheory supplies them, certain constructions are possible; when it does not, they are not.

What does *not* survive:

- **A privileged comparison.** The evidence refuses to select one equivalence as the true one. The sandwich is a qualitative comparison, not a quantitative clock. The normal forms are contracts, not theorems. The coarsest stable partition is the coarsest *relative to a repertoire and a demand*, not an absolute minimum.
- **A global clock or absolute duration.** The ship comparison is stripped of geometry. The year and the hour are comparisons between clocks, not absolute times.
- **An agent who already has the whole construction.** The prompt refuses an inside/outside, a subject-predicate grammar as primitive, an agent who witnesses everything. The witnessed distinction is between readings, not between an agent and the world.
- **A hidden decoder.** The collision says no decoder satisfies `q = d ∘ p`. A hidden decoder is not compression; it is a refusal to admit the obstruction.
- **A universal collection of all mathematics, a fixed demand family, an absolute length measure.** These are explicitly refused as starting points.

So the surviving primitives are: carrier, witnessed irreflexive distinction between readings, demand, repertoire of admissible comparisons, and (conditionally) a metatheory that can form kernels, intersections, and compositions. Everything else is a posture, a contract, or a conditional construction.

# 4. Connection to the collision and to one different existing example (path-parent or a named normal form)

**Connection to the collision.** The collision `O(p,q)(a,b) iff p(a)=p(b) and q(a)≠q(b)` is the central evidence. It shows that:

- Two readouts on the same carrier can witness an irreflexive distinction: `b` and `c` are identified by `p` but separated by `q`.
- The joint report `s = (p,q)` takes three values, preserves every distinction of `p`, recovers `q`, and identifies `b` with `c`. This is a repair that shrinks the carrier (from 4 cases to 3 image values) while preserving the demanded distinctions. The claim that a repair cannot shrink the carrier is false.
- No decoder `d` satisfies `q = d ∘ p`. This is an obstruction: the demand that `q` be recoverable from `p` fails. The same identification (`b` with `c`) can be lawful forgetting under one demand (preserve `p` only) and obstruction under another (recover `q`).
- `K* = K_p ∩ K_q` is the coarsest equivalence preserving both readouts, but only in a metatheory that already has kernels and intersection. That metatheory is not forced.

The compression I propose treats the collision as the prototype of a *demand-relative repair*: a new readout that preserves some distinctions and forgets others, with no privileged direction. Lift and forget are not two operations; they are two readings of the same act of choosing a coarser or finer equivalence relative to a demand. The collision shows that this choice can shrink the carrier, can obstruct a decoder, and can be lawful under one demand and obstructive under another.

**Connection to the path-parent example.** The Aleph IR example shows that two module paths `[A, "B.C"]` and `[A, B, C]` flatten to the same display `A.B.C` but have different parents (`A` vs `A.B`). Any function of the flattened string alone returns one answer; the component boundary is a demand the flat report cannot meet.

This is a second example of the same structure:

- The carrier is the set of module paths (or the set of flattened strings, depending on the demand).
- The flattening operation is a readout that forgets the component boundary.
- The parent extraction is a demand that requires the component boundary.
- The flat report is faithful to the display-demand but obstructive to the parent-demand. It is not a coarser equivalence on the same carrier; it is a different carrier (the string) with a different admissible comparison.
- Recovering the parent from the flat string is a lift that requires access to the component boundary, which the flat report does not carry. There is no decoder from the flat string to the parent that works for both paths, because the flat string does not distinguish them.

The connection is: **both the collision and the path-parent example show that a report can be faithful to one demand and blind to another, and that a repair (or a lift) is a choice of which demand to serve. The flat report is not a universal coarsening; it is a demand-relative forgetting. The collision shows this on a finite carrier with two readouts; the path-parent example shows it on module paths with flattening and parent extraction.**

**Connection to a named normal form.** The `lift_ledger` normal form says: a projection after a scale step recovers the coarse state on a supported subspace, and a lawful step changes the scale index by one. This is a contract blurb, not a theorem. But it connects to the collision as follows:

- The "scale step" is a change of repertoire or demand. The "projection after a scale step" is a repair that recovers the coarse state on a supported subspace. That is exactly the structure of the joint report `s = (p,q)`: it recovers `q` (the coarse state?) on the subspace where `p` is constant? Not exactly, but the posture is similar: a projection after a change recovers a coarse state on a supported subspace.
- The "lawful step changes the scale index by one" is a declared demand on what counts as a lawful change. That is a posture, not a derivation. The collision shows that a repair can shrink the carrier by more than one step (from 4 cases to 3 values), so the "by one" is a contract, not a necessity.
- The `pdnf` normal form says it routes defects in a derivation regime. That is a posture on a family. The collision shows that a defect (the obstruction `q = d ∘ p`) can be routed by choosing a different demand (preserve `p` only, or use the joint report). The normal form is a declared way to route defects; the collision is the evidence that routing is demand-relative.

So the connection is: **the normal forms are contract blurbs that declare postures on families. The collision and the path-parent example are evidence that those postures are demand-relative and not universal. The normal forms do not derive from the collision; they are alternative compressions that may or may not be compatible with it.**

# 5. Smallest unresolved obstruction

The smallest unresolved obstruction is this: **the compression I propose still presupposes a carrier and a demand, and it does not explain where the first contrast comes from. The origin of the first distinction remains open.**

More concretely:

- The witnessed irreflexive distinction between two readings on the same carrier is the minimal datum. But what makes two readings "on the same carrier"? What makes them "readings" of the same thing? The evidence uses these notions without deriving them. The ship comparison presupposes two clocks on the same ship; the collision presupposes two readouts on the same carrier; the Aleph IR example presupposes two paths that flatten to the same string. In each case, the "same carrier" is already given. The compression does not explain how to get the first carrier or the first pair of readings without already having them.
- The demand that selects which distinctions must be preserved is also presupposed. The collision says "no decoder satisfies `q = d ∘ p`" — that is a demand failure. But what makes `q` a demand? What makes `p` a report? The evidence uses these roles without deriving them. The compression treats them as declared, not derived.
- The repertoire of admissible comparisons is presupposed. The equivalence `x ~ y iff for every word w in G*, O(w(x)) = O(w(y))` uses `G*`. The collision uses `p` and `q`. The Aleph IR example uses flattening and parent extraction. The compression does not explain how to get the first repertoire without already having it.
- The metatheory that can form kernels, intersections, and compositions is conditional. The compression does not force it; it only says that when it is available, certain constructions are possible. The obstruction is that the compression cannot proceed without some metatheory, and it does not explain which metatheory is forced.

So the smallest unresolved obstruction is: **the compression is a rearrangement of presuppositions, not a derivation of them. It compresses the language by refusing to name a formal object One, by refusing geometry, by refusing a hidden decoder, by treating normal forms as contracts. But it does not explain the origin of the carrier, the demand, the repertoire, or the metatheory. The first contrast remains open.**

A second unresolved obstruction: **the compression treats lift and forget as two readings of one operation, but the collision and the Aleph IR example show that the direction of information flow matters. The compression does not fully explain how to recover that direction without presupposing a total order on equivalences or a decoder. The rival construction (that lift and forget are two distinct primitives) is not fully refuted; it is only shown to be demand-relative. The compression does not settle whether the direction is an artifact of the description or a genuine primitive.**

# 6. One worked reconstruction: assumed, recovered, erased

I take the collision as the worked reconstruction. I assume, recover, and erase as follows.

**Assumed (what I start with, from the evidence):**

- A carrier `X = {a,b,c,d}`.
- Two supplied reports `p` and `q` on `X`, with values as in the four-case table:
  - `p(a)=0, p(b)=0, p(c)=0, p(d)=1`
  - `q(a)=0, q(b)=1, q(c)=1, q(d)=0`
- A demand that `q` be recoverable from `p` (i.e., there exists a decoder `d` with `q = d ∘ p`).
- A metatheory that can form kernels, intersections, and compositions.

**Recovered (what I can construct from the assumptions):**

- The obstruction: `(a,b)` witnesses `p(a)=p(b)` and `q(a)≠q(b)`, so no decoder `d` satisfies `q = d ∘ p`. The demand fails.
- The joint report `s = (p,q)` takes values:
  - `s(a) = (0,0)`
  - `s(b) = (0,1)`
  - `s(c) = (0,1)`
  - `s(d) = (1,0)`
  So `s` takes three values: `(0,0)`, `(0,1)`, `(1,0)`. It identifies `b` with `c`.
- `s` preserves every distinction of `p`: `p(a)=p(b)=p(c)≠p(d)`, and `s(a)≠s(d)`, `s(b)=s(c)≠s(a),s(d)`. So `s` does not collapse any pair that `p` separates.
- `s` recovers `q`: `q(a)=0, q(b)=1, q(c)=1, q(d)=0`, and `s` separates `a` from `b,c` and `d` from `a,b,c`. So `q` is recoverable from `s` (by projection).
- The image size of `s` is 3, the case-carrier size is 4. So the repair shrinks the carrier. The claim that a repair cannot shrink the carrier is false.
- `K_p` is the equivalence `{a,b,c} | {d}`. `K_q` is the equivalence `{a,d} | {b,c}`. `K* = K_p ∩ K_q` is the equivalence `{a} | {b,c} | {d}`. This is the coarsest equivalence preserving both readouts. It identifies `b` with `c` and separates `a` and `d`. It is available in the metatheory that has kernels and intersection.

**Erased (what I refuse to smuggle in):**

- I do not assume a geometry, a spacetime container, an absolute duration. The year and the hour are comparisons between clocks, not absolute times.
- I do not assume a hidden decoder. The obstruction is admitted: no decoder satisfies `q = d ∘ p`.
- I do not assume a privileged comparison. `K*` is the coarsest *relative to the demand that both `p` and `q` be preserved*. It is not an absolute minimum.
- I do not assume a universal collection of all mathematics, a fixed demand family, an absolute length measure. The repair is a choice relative to a declared demand.
- I do not name a formal object One. The carrier is a site of comparison, not an ontological container.

**What is forced and what is conditional:**

- Forced (given the assumptions): the obstruction `(a,b)`, the joint report `s` with image size 3, the recovery of `q` from `s`, the identification of `b` with `c`, the falsity of the claim that a repair cannot shrink the carrier.
- Conditional (given the metatheory): `K* = K_p ∩ K_q` as the coarsest equivalence preserving both readouts. If the metatheory does not have kernels and intersection, this construction is not available.
- Not forced: the demand that `q` be recoverable from `p`. That is a declared demand, not a necessity. Under a different demand (preserve `p` only), the identification of `b` with `c` is lawful forgetting, not obstruction.

# 7. One adversarial counterexample

The adversarial counterexample is the Aleph IR path-parent example, used to attack the compression's claim that lift and forget are two readings of one operation.

**Setup:**

- Carrier: module paths. Two paths: `P1 = [A, "B.C"]` and `P2 = [A, B, C]`.
- Flattening operation `F` maps both to the display string `A.B.C`.
- Parent extraction `Parent` maps `P1` to `A` and `P2` to `A.B`.
- Demand `D1`: preserve the display string. `F` is faithful to `D1`.
- Demand `D2`: preserve the parent. `F` is obstructive to `D2`.

**Attack on the compression:**

- The compression says lift and forget are two readings of one operation: choosing a coarser or finer equivalence relative to a demand.
- In this example, `F` is a forget (it forgets the component boundary). Recovering the parent from the flat string is a lift.
- But the flat string does not carry the component boundary. There is no decoder from the flat string to the parent that works for both paths, because the flat string does not distinguish them. The lift is not a reading of the same operation; it requires access to information that the flat report does not carry.
- The compression says the operation is "change the equivalence relation" without direction. But here the direction matters: forgetting the parent is lawful under `D1`, but recovering the parent is not a mere change of equivalence; it is a recovery of lost information. The flat report is not a coarser equivalence on the same carrier; it is a different carrier (the string) with a different admissible comparison.
- The compression says the only primitive is a witnessed irreflexive distinction between two readings on the same carrier. But here the two readings (`F` and `Parent`) are not on the same carrier: `F` is on the string, `Parent` is on the path. The witnessed distinction is between the string and the path, not between two readings on the same carrier.
- So the adversarial counterexample shows that the compression's claim that lift and forget are two readings of one operation on the same carrier is too strong. The path-parent example shows that a report can be on a different carrier than the demand requires, and that recovering the demand requires a lift that is not a reading of the same operation.

**Response to the attack (from the compression's perspective):**

- The compression can reply that the carrier is the set of module paths, and `F` and `Parent` are two readouts on that carrier. `F` is a readout that maps paths to strings; `Parent` is a readout that maps paths to parents. The witnessed irreflexive distinction is between `F(P1)=F(P2)` and `Parent(P1)≠Parent(P2)`. That is a witnessed distinction between two readings on the same carrier (the paths).
- The compression can reply that the flat string is a coarser equivalence on the paths: it identifies `P1` and `P2`. The parent extraction is a finer equivalence: it separates them. The lift from the flat string to the parent is not a decoder from the string to the parent; it is a choice of a finer equivalence on the paths that separates `P1` and `P2`. That choice is demand-relative: under `D2`, the finer equivalence is required; under `D1`, the coarser equivalence is sufficient.
- The compression can reply that the direction of information flow is not a primitive; it is a posture relative to a demand. The flat report is a forget under `D2` and a faithful report under `D1`. The lift is a repair under `D2` that recovers the parent by choosing a finer equivalence. The operation is the same: choose an equivalence relative to a demand. The direction is a reading of that choice.

**Assessment:** The adversarial counterexample does not refute the compression entirely, but it shows that the compression's claim that lift and forget are two readings of one operation on the same carrier is strained when the report is on a different carrier than the demand requires. The compression must either expand the notion of "same carrier" to include different carriers with different admissible comparisons, or admit that the direction of information flow is a genuine primitive in some cases. The smallest unresolved obstruction (the origin of the first contrast) is not resolved by this example; it is only relocated to the relation between the path and the string.

# 8. Self-attack

I attack my own compression as follows:

1. **The compression is a rearrangement of presuppositions, not a derivation.** It refuses to name a formal object One, refuses geometry, refuses a hidden decoder, treats normal forms as contracts. But it still presupposes a carrier, a demand, a repertoire of admissible comparisons, and a metatheory. It does not explain where these come from. The origin of the first contrast remains open. The compression is a compression of language, not a compression of the underlying structure. It may be that the underlying structure cannot be compressed further without loss, and the compression is just a more economical way to state the presuppositions.

2. **The compression's claim that lift and forget are two readings of one operation is not fully defended.** The collision shows that the joint report `s` is not a lift of `p` or a forget of `q`; it is a third reading. The Aleph IR example shows that the flat report is on a different carrier than the parent demand. The compression replies that the carrier is the set of paths and the readouts are on that carrier, but that reply strains the notion of "same carrier" when the readouts have different value spaces (strings vs parents). The compression does not fully explain how to recover the direction of information flow without presupposing a total order on equivalences or a decoder. The rival construction (that lift and forget are two distinct primitives) is not fully refuted.

3. **The compression's treatment of normal forms as contracts is correct but incomplete.** The normal forms are contract blurbs, not theorems. The compression says they are postures on families. But the compression does not explain how to choose between postures, or how to derive a posture from the evidence. The collision shows that a repair can shrink the carrier by more than one step, so the "by one" in `lift_ledger` is a contract, not a necessity. But the compression does not explain what makes a contract binding, or how to compare contracts. The normal forms are alternative compressions that may or may not be compatible with the collision; the compression does not settle this.

4. **The compression's conditional treatment of the metatheory is correct but weak.** The compression says `K* = K_p ∩ K_q` is conditional on a metatheory that has kernels and intersection. But the compression does not explain which metatheory is forced, or how to proceed when the metatheory is not available. The collision uses composition `d ∘ p`, which presupposes a metatheory that can form compositions. The compression does not explain how to state the obstruction without composition. The compression may be that the obstruction is a primitive witnessed distinction, and composition is a derived notion. But the compression does not derive composition from the witnessed distinction.

5. **The compression's refusal of a hidden decoder is correct but may be too strong.** The collision says no decoder satisfies `q = d ∘ p`. The compression admits this obstruction. But the compression also says that the joint report `s` recovers `q`. That is a decoder from `s` to `q` (by projection). The compression does not call this a hidden decoder because `s` is explicit. But the compression does not explain why `s` is available and `p` alone is not. The compression says `s` is a repair that preserves the demanded distinctions. But the demand that `q` be recoverable from `p` fails; the demand that `q` be recoverable from `s` succeeds. The compression does not explain why the second demand is more legitimate than the first. It may be that both are declared, and the compression is just a rearrangement of declarations.

6. **The compression's strongest claim is that the only irreducible datum is a witnessed irreflexive distinction between two readings on the same carrier, plus a declared demand.** But the compression does not show that this datum is irreducible. It shows that the evidence can be rearranged around this datum, but it does not show that the datum cannot be further compressed. For example, the witnessed distinction presupposes a carrier and two readings. Can the carrier be eliminated? Can the two readings be reduced to one reading with a parameter? The compression does not explore these possibilities. It may be that the compression is not the strongest possible, but only the strongest that the evidence allows without smuggling.

# 9. Status of each claim: proof, conditional construction, counterexample, conjecture, or failed investigation

1. **The ship comparison requires only clock comparisons, changes, comparisons between changes, and comparisons of comparisons, once geometry is stripped.** Status: *conditional construction*. The evidence presents the ship comparison as clock comparisons and changes. The compression strips geometry and spacetime. This is a reconstruction, not a proof that geometry is unnecessary. It is conditional on the demand that the comparison be qualitative, not quantitative. The moldy/fresh sandwich is a qualitative comparison; turning it into a quantitative clock is a refusal of the evidence.

2. **The claim that a repair cannot shrink the carrier is false.** Status: *counterexample*. The four-case table shows that the joint report `s` has image size 3 on a 4-case carrier. This is a direct counterexample to the claim. It is not a proof that all repairs can shrink the carrier; it is a proof that the claim is false as a universal statement.

3. **`K* = K_p ∩ K_q` is the coarsest equivalence preserving both readouts.** Status: *conditional construction*. This is true in a metatheory that has kernels and intersection. The evidence says that metatheory is not shown to be forced. So the construction is conditional on the metatheory. It is not a proof that the metatheory is forced, nor a proof that the construction is unavailable without it.

4. **No decoder `d` satisfies `q = d ∘ p`.** Status: *proof* (from the supplied table). The table shows `p(a)=p(b)=0` and `q(a)=0, q(b)=1`. Any decoder `d` would have to satisfy `d(0)=0` and `d(0)=1`, which is impossible. This is a direct proof from the supplied data. It is not a proof that no decoder exists in any metatheory; it is a proof that no decoder exists given the supplied values.

5. **Lift and forget are two readings of one operation (choosing a coarser or finer equivalence relative to a demand).** Status: *conjecture*. The compression proposes this as the strongest compression. The collision and the Aleph IR example are consistent with it, but do not force it. The adversarial counterexample shows that the claim is strained when the report is on a different carrier than the demand requires. The compression does not fully defend it. It is a conjecture, not a proof.

6. **The only irreducible datum is a witnessed irreflexive distinction between two readings on the same carrier, plus a declared demand.** Status: *conjecture*. The compression proposes this as the minimal primitive. The evidence is consistent with it, but does not force it. The compression does not show that the datum is irreducible; it only shows that the evidence can be rearranged around it. It is a conjecture, not a proof.

7. **The normal forms (`pdnf` and `lift_ledger`) are contract blurbs, not theorems.** Status: *conditional construction* (from the evidence). The evidence says they are contract blurbs already in `omega_engine_normal_forms`. They are not theorems proved in this prompt. The compression treats them as postures on families. This is a reconstruction from the evidence, not a proof that they are not theorems in some other context.

8. **The Aleph IR path-parent example shows that a report can be faithful to one demand and blind to another.** Status: *proof* (from the supplied example). The example shows that two paths flatten to the same display but have different parents. Any function of the flattened string alone returns one answer; the component boundary is a demand the flat report cannot meet. This is a direct proof from the supplied example. It is not a proof that all reports are demand-relative; it is a proof that this example is.

9. **The origin of the first contrast remains open.** Status: *failed investigation*. The compression does not explain where the carrier, the demand, the repertoire, or the metatheory come from. The evidence uses these notions without deriving them. The compression is a rearrangement of presuppositions, not a derivation. The investigation into the origin of the first contrast has failed to produce a derivation. This is not a proof that no derivation is possible; it is a report that the investigation has not succeeded.

10. **A checked host shadow would show only host mathematics, not an ontology of One.** Status: *conditional construction*. The evidence says that a checked host shadow would show only host mathematics. The compression agrees that naming a formal object One does not settle the ontology. This is a reconstruction from the evidence, not a proof that no ontology is possible. It is conditional on the refusal to take Lean's constructors as the permitted foundation.

11. **The cardinality argument is already false.** Status: *proof* (from the evidence). The evidence says the cardinality argument is false, and the four-case table shows a repair that shrinks the carrier. This is a direct proof from the supplied data. It is not a proof that all cardinality arguments are false; it is a proof that this one is.

12. **Certified emptiness is not incomplete search and not budget exhaustion.** Status: *conditional construction*. The evidence says this, and the compression treats it as a declared distinction. It is not a proof that certified emptiness is never incomplete search; it is a reconstruction from the evidence that treats it as a primitive distinction. The compression does not derive it from more primitive notions.

13. **`A ∨ (¬A ∧ B)` does not supply the extension `B` merely by writing the disjunction.** Status: *proof* (from logic). This is a logical truth: the disjunction does not entail `B`. The compression uses this to refuse the claim that a disjunction supplies an extension. This is a proof, not a conjecture.

14. **The joint report `s` preserves every distinction of `p` and recovers `q`.** Status: *proof* (from the supplied table). The table shows that `s` separates `a` from `d` and `b,c` from `a,d`, which preserves the distinctions of `p`. And `s` separates `a` from `b,c` and `d` from `a,b,c`, which recovers `q`. This is a direct proof from the supplied data.

15. **The compression's strongest claim is that the only irreducible datum is a witnessed irreflexive distinction between two readings on the same carrier, plus a declared demand.** Status: *conjecture*. As above, this is a conjecture, not a proof. The evidence is consistent with it, but does not force it. The compression does not show that the datum is irreducible.

A checked host shadow would show only host mathematics. It would not be an ontology of One. The compression is a rearrangement of the evidence around a minimal datum, with explicit admission of what is conditional, what is proved, what is conjectured, and what has failed. It does not claim to settle the origin of the first contrast, or to force the metatheory, or to refute the rival construction entirely. It claims only to be the strongest compression that the evidence allows without smuggling in a formal object One, a geometry, a hidden decoder, or a privileged comparison.