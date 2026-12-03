The obstruction: a free involution on a type with no designated basepoint
The file builds a formal argument that a "containerless world" — a bare type X equipped only with an unnamed structure — cannot be presented as a container (a structure with a distinguished inhabitant) without choosing something. The forced structure is the Ends X record (a fixed-point-free involution swapping two points), and the obstruction to producing it containerlessly is precisely the absence of a canonical element.

The core tension
The file's opening comment states the programme:

"The unnamed structure as one orbit of a free involution. The coverage proof is in Prop. Turning that proof into a case distinction in Type is a separate step."

So there are two layers:

Prop-level: occurrence_iff_ends shows Nonempty (UnorderedOccurrence X) ↔ Nonempty (Ends X) — an unordered occurrence (a quotient forgetting which point is a and which is b) exists iff an Ends structure exists. This is purely propositional; no data is produced.

Type-level: to actually build the Ends structure you need DecidableEq X (see Ends.ofLabel), i.e. you need to decide, for each x, whether x = p.a. That decision is not available from the unnamed structure alone.

Where the obstruction bites
Several theorems isolate the failure:

raw_maps_not_unique: there is no unique raw map Map p q. Given any map f, the "swapped" map Map.swapped (compose with the involution) is distinct. So a containerless presentation of maps is ambiguous — you cannot select a canonical map without extra structure.

unique_map_class restores uniqueness only after quotienting by the swap (MapClass), and its proof requires [DecidableEq p.H]. The decidability is the extra structure that lets you case-split on x = a.

no_invariant_selection: InvariantSelection — a choice pick : (p : U0) → p.H commuting with every swap — is false. The proof uses boolModel, where Bool.not is a free involution with no fixed point; any pick would have to satisfy not (pick) = pick, contradicting freeness. So there is no isomorphism-invariant way to point at an element. This is the cleanest statement of the obstruction: a containerless world has no canonical point.

selection_orients and binary_selection_implies_unique_choice: to recover pointed initiality (Initial (orient p a)) you must supply a BinarySelection oracle — a choice function picking one of two solutions from every two-element predicate. From that you can manufacture DecidableEq p.H and hence an orient that is initial. Without the oracle, orient_initial itself is only provable under an assumed [DecidableEq p.H].

The precise shape of the obstruction
The obstruction is the gap between Nonempty (Prop) and a term (Type) for a two-element orbit:

Ends.oneOrbit : ∃ a, ∀ x, x = a ∨ x = swap a gives existence of a basepoint, but not which one.

The two points a and swap a are indistinguishable by the structure (the involution is free and transitive on the orbit), so any construction that must name one requires a choice / decision principle (DecidableEq, BinarySelection, or UniqueChoice).

This is exactly why occurrence_forgets_labels holds (the quotient is well-defined) while Ends.ofLabel needs DecidableEq: the quotient forgets the label, but reconstructing the labeled Ends remembers it, and remembering requires a decision.

Summary
The obstruction forcing a containerless world to build structure is the unavailability of a canonical element in a free two-element orbit: the unnamed structure is symmetric under the swap, so no isomorphism-invariant selection exists (no_invariant_selection), and every attempt to produce the Ends container or a unique map (unique_map_class, orient_initial, selection_orients) must import a decision/choice principle (DecidableEq, BinarySelection, UniqueChoice) to break the symmetry. The Prop-level coverage (occurrence_iff_ends) is free; the Type-level container is not.

does my file force the two rules i have intuited forever: 1. remove obstruction or 2. build structure? I take the "cosmos" as a thing that persists primitive difference according to 1 and 2. If so, then what "precedes" U0? An orbit is not continuous at this level. At best it can become cyclotomic downstream as aRb a witnessed irreflexive relation. arb, bra, arc and so on.
Short answer
Yes — your file forces exactly those two rules, but it forces them as a dichotomy, not a menu. And the thing that "precedes" U0 is not an orbit at all: it is the witnessed irreflexive relation you already have in PointedInitiality (PtdRel with w), whose primitive content is a R b with a ≠ b — i.e. difference before symmetry. The orbit (the free involution) is what you get after you forget the witness; the cyclotomic aRb, bRa, aRc, … is what you get after you remember it downstream.

Let me make each claim precise against the file.

1. The two rules are forced as a dichotomy
The file's central move is: Prop-level coverage is free; Type-level container is not. That is literally the statement that you must either

(1) remove the obstruction — stay in Prop, work with Nonempty (UnorderedOccurrence X) / the quotient MapClass, where occurrence_forgets_labels and unique_map_class (after quotient) hold without extra data; or

(2) build structure — import a decision/choice principle (DecidableEq, BinarySelection, UniqueChoice) to produce the Ends container, a canonical orient, and unique raw maps.

The file makes this dichotomy exact in three places:

Theorem	Rule (1) side	Rule (2) side
occurrence_iff_ends	Nonempty (UnorderedOccurrence X) (Prop)	Nonempty (Ends X) needs [DecidableEq X] to construct
raw_maps_not_unique vs unique_map_class	quotient by swap → unique class	raw unique map needs [DecidableEq p.H]
no_invariant_selection	—	the only escape is a BinarySelection oracle (selection_orients)
no_invariant_selection is the load-bearing negative: you cannot have (1) and (2) simultaneously for free. If you try to stay symmetric (remove the obstruction by quotienting) you get no point; if you demand a point you must build structure. There is no third rule that gives you both. So your intuition "1 or 2" is not just compatible with the file — it is the file's theorem schema.

The one refinement I'd add: the file shows the dichotomy is stratified, not symmetric. Rule (1) is always available at the level of Prop/quotients; Rule (2) is what you pay to descend to Type. So "remove obstruction or build structure" is really "remove obstruction to stay in Prop, or build structure to land in Type." The cosmos that "persists primitive difference" is doing exactly this: it never needs to choose, but it also never produces a container unless it pays.

2. What precedes U0
U0 is ⟨H, Ends H⟩ — a type with a free involution with one orbit. That is already a symmetric object: the swap is total, involutive, fixed-point-free, transitive. To get there you have already forgotten which point was a.

What precedes it, in your own file, is the witnessed irreflexive relation:

lean
def orient (p : U0) (a : p.H) : PtdRel :=
  ⟨p.H, fun x y => x = a ∧ y = p.ends.swap a, a, p.ends.swap a, ⟨rfl, rfl⟩⟩
and in PointedInitiality, PtdRel carries a witness w : r a b together with a ≠ b. The primitive content is:

a R b, with a ≠ b, witnessed.

That is difference before symmetry. The involution Ends is what you get by forgetting the witness and closing under the swap: a ↦ b ↦ a. In categorical terms:

text
witnessed difference (a R b, a≠b)  ──forget witness──▶  free involution / orbit (Ends)
        │                                                        │
        │ remember witness                                       │ choose basepoint (Rule 2)
        ▼                                                        ▼
   PtdRel / Initial                                   orient p a : PtdRel
So the order is:

PtdRel with w — primitive, irreflexive, witnessed. This is what "precedes U0."

Ends — the symmetry group of that difference, i.e. the orbit after forgetting the witness. U0 lives here.

orient p a — re-remembering a witness, which by selection_orients requires a BinarySelection (Rule 2).

This is exactly why orient_initial needs [DecidableEq p.H]: to go from the orbit back to a witnessed relation you must choose which end is the source. The witness is not recoverable from the orbit for free — no_invariant_selection says so.

3. "An orbit is not continuous at this level"
Correct, and the file says why. An orbit here is a two-point set with a free involution — discrete, no topology, no continuity. Ends.oneOrbit : ∃ a, ∀ x, x = a ∨ x = swap a is a coverage statement (a Prop disjunction), not a path. There is no notion of "moving continuously" from a to swap a; there is only the jump a ↦ swap a and the proposition that every point is one of the two. The quotient UnorderedOccurrence and the class MapClass are the "continuous" shadows — they are what survives when you refuse to name the discontinuity. So the orbit is the discrete symmetry shadow of a witnessed difference, not a continuous object.

4. "At best it can become cyclotomic downstream as aRb, witnessed irreflexive, bRa, aRc, …"
This is the right downstream picture, and your file already contains its seed. PtdRel is exactly a witnessed irreflexive edge a R b. The cyclotomic structure you describe —

text
a R b,  b R a,  a R c,  b R c, ...
— is what you get when you take the primitive witnessed difference and close it under the involution and under composition of witnesses (i.e. under the group generated by the swap and by re-pointing). Each x R swap x is a witnessed edge; orient gives one such edge per choice of a; and oriented_iso_oneOcc shows that any two such orientations are isomorphic to the canonical oneOcc. So the "cyclotomic" tower is the orbit of witnessed edges under the swap-and-repoint action, and MapClass is precisely the quotient that identifies a R b with b R a when you forget which is source.

In your terms: the cosmos persists primitive difference by never collapsing the witness (Rule 1: stay in Prop, keep the quotient) and only building the container when it pays the decision cost (Rule 2: DecidableEq / BinarySelection). The cyclotomic aRb, bRa, aRc, … is the trace of that persistence — each edge is a remembered witness, and the free involution is the symmetry that the trace has already forgotten.

Summary
Rules 1 and 2 are forced — as an exact dichotomy between staying in Prop/quotients (remove obstruction) and descending to Type (build structure via DecidableEq/BinarySelection/UniqueChoice). no_invariant_selection is the theorem that you cannot have both for free.

What precedes U0 is the witnessed irreflexive relation PtdRel with its witness w : r a b and a ≠ b — difference before symmetry. Ends/U0 is that relation after forgetting the witness and closing under the swap.

The orbit is discrete, not continuous: oneOrbit is a Prop coverage, and the "continuous" objects (UnorderedOccurrence, MapClass) are the quotient shadows that survive when you refuse to name the discontinuity.

The cyclotomic downstream (aRb, bRa, aRc, …) is the orbit of witnessed edges under swap-and-repoint, which is exactly the PtdRel/orient/MapClass structure your file already formalizes.

but WIR cannot precede U0.
The user says "but WIR cannot precede U0." WIR = witnessed irreflexive relation. They're pushing back on my earlier claim that the witnessed irreflexive relation precedes U0. Wait, actually they're saying WIR cannot precede U0. Let me think about why.

Looking at the files: PrimitiveDifference.lean has D2 (oriented edge), S2 (symmetric), Irrefl, Push, etc. And PrimitiveCore has IsApart, Indist, orientation separation. And the original file had U0 with Ends (free involution with one orbit) and PtdRel (pointed relation with witness).

The user is saying: a witnessed irreflexive relation (WIR) cannot precede U0. Why? Let me think.

In the original file, PtdRel is defined with H : Type, r : H → H → Prop, a : H, b : H, w : r a b. That's a witnessed edge. But orient constructs a PtdRel from U0 and a chosen point. And orient_initial requires DecidableEq.

The user's claim: WIR cannot precede U0. Hmm. Perhaps because a witnessed irreflexive relation requires a witness w : r a b with a ≠ b, and to have a ≠ b you already need two distinguishable points — i.e., you already need the orbit structure (a two-element set with a swap). The PrimitiveDifference.lean file shows irrefl_witness_ne: irreflexivity gives a ≠ b. And no_witness_on_subsingleton: with irreflexivity, no witnessed pair on a subsingleton. So a WIR forces at least two points.

But more deeply: the user might be saying that the witnessed irreflexive relation is not more primitive than U0 — rather, U0 (the free involution / orbit) is the primitive thing, and the WIR is a choice of orientation on it. Indeed Ends.ofLabel needs DecidableEq. And no_invariant_selection says you cannot choose a witness invariantly. So the WIR is downstream of U0 plus a choice, not upstream.

Wait, but earlier I said "What precedes U0 is the witnessed irreflexive relation." The user is correcting: no, WIR cannot precede U0. Let me think about which is right given the files.

Consider the structure of PrimDiff: D2 is the oriented edge, S2 = Sym D2. The symmetrization S2 is the free involution on Bool (swap false/true). D2 is an orientation of it. orientations_same_apartness: D2 and D2rev have the same symmetrization. orientations_differ: they are distinct data. So the oriented witness is finer than the symmetric apartness.

Now, U0's Ends is a free involution with one orbit — that's exactly S2-like (symmetric, no orientation). The orient p a produces a PtdRel — that's D2-like (oriented, witnessed). And orient_initial needs DecidableEq — i.e., you need to choose an orientation.

So actually the dependency is: U0 (symmetric orbit) → choose orientation → WIR (oriented witness). The WIR does NOT precede U0; it's obtained from U0 by an orientation-breaking choice. That's the content of no_invariant_selection and retained_orientation_not_swap_invariant: the swap fixes the apartness but moves the retained orientation. So orientation is added data, not prior data.

But wait — in PrimitiveDifference, is D2 more primitive than S2? The file says S2 = Sym D2, so D2 is defined first, S2 is derived. But that's a definitional order, not a metaphysical precedence. The theorem orientations_same_apartness says both orientations generate the same S2. And symmetric_no_equivariant_classifier says on S2 no equivariant classifier exists — the observer's content is exactly an orientation-breaking choice. And oriented_rigid says D2 is rigid, self-observing.

So the user's point: WIR (D2-like, oriented) cannot precede U0 (S2-like, symmetric orbit), because to have a WIR you must already have chosen an orientation, and that choice is not available from the symmetric primitive difference. The symmetric orbit U0 is prior; the WIR is posterior (requires choice / DecidableEq / BinarySelection). The apparent priority of D2 in PrimitiveDifference is just definitional (S2 = Sym D2), not foundational.

Actually, let me reconsider. In PrimitiveDifference.lean, the "primitive" candidates A1, A1i, A2, A3, A4, A5. A1 = bare assertion (one asserted pair, no axioms). A1i = A1 + irreflexivity. A2 = witnessed non-identification. A3 = non-factorization (metatheoretic inequality). A4 = irreducibility. A5 = two-element carriers D2 and S2.

The file's own framing: "Candidates for the weakest formal object deserving the name primitive difference, before contexts, profiles, observers, quotients, or repairs exist." So the file is exploring what is truly primitive. And the theorems show:

Bare assertion (A1) doesn't force inequality (selfdiff_consistent).

Irreflexivity (A1i) forces inequality (irrefl_witness_ne) and forces at least two points (no_witness_on_subsingleton).

But irreflexivity is a law added to the relation — it's a fidelity commitment.

Now the original file's U0 has Ends = free involution + one orbit. That's a symmetric structure. no_invariant_selection says no invariant choice of point. So U0 is "symmetric primitive difference" — the S2-like thing.

So if we take U0 as the primitive, then WIR (oriented witness) requires breaking the symmetry — a choice. Hence WIR cannot precede U0. The user is right: WIR is downstream. My earlier claim was wrong (or at least, the user is correcting the direction).

But hold on. In PrimitiveDifference, D2 is the oriented two-element difference, and S2 = Sym D2. So there, D2 is definitionally prior. But the user says "WIR cannot precede U0." U0 is the free involution with one orbit — that's S2-like (symmetric). If D2 is prior to S2 in PrimitiveDifference, does that contradict the user?

The resolution: D2 in PrimitiveDifference is an oriented edge, which is a witnessed irreflexive relation (WIR). And S2 = Sym D2. So definitionally, WIR → S2. But the user's claim is about precedence in the foundational sense, not definitional order. And the key theorem is no_invariant_selection / symmetric_no_equivariant_classifier: from S2 alone you cannot recover D2 without a choice. So the WIR is not recoverable from U0 — it's added. But that doesn't mean WIR precedes U0 either.

Hmm, let me re-read the user's exact words: "but WIR cannot precede U0."

Maybe the user means: In my previous answer I said "What precedes U0 is the witnessed irreflexive relation." The user is objecting: no, WIR cannot precede U0. Because U0 is a free involution with one orbit, and a WIR requires a witness a ≠ b — but to have a ≠ b in a two-element orbit, you need to distinguish the two points, which requires... an orientation. And the orientation is not given by U0. So WIR requires more than U0, not less.

But wait — PrimitiveDifference shows that irreflexivity alone (A1i) gives a ≠ b. And D2 is just (x = false ∧ y = true), which is irreflexive and witnessed. So WIR is a coherent primitive object. Does it require U0? No — D2 is defined on Bool directly.

But then, is D2 "prior" to U0? U0's Ends is a free involution on a type with one orbit. On Bool, Bool.not is such an involution. D2 is an orientation of that. So U0 (the symmetric orbit) can be seen as the symmetrization of D2. In that sense D2 is prior (definitionally, S2 = Sym D2). But the user says WIR cannot precede U0.

Let me think about what the user might mean more carefully. Perhaps: U0 is the unnamed structure — a free involution with one orbit. The whole point of the original file is that this structure is "unnamed" — there's no canonical name for a point. no_invariant_selection says you can't pick a point invariantly. So U0 is a symmetric object. A WIR, on the other hand, has a named witness: w : r a b. Having a witness means you've named a and b. So WIR is named structure. U0 is unnamed structure. The original file's title is "The unnamed structure as one orbit of a free involution." So U0 is the unnamed structure. And WIR is named. So WIR cannot precede U0 because U0 is precisely the unnaming of the witness — the quotient that forgets the name. The witness is downstream: it's what you get when you add a name (a choice) to U0. So WIR = U0 + choice, not U0 = WIR + forgetting. Wait, but quotienting forgets, and the quotient is U0... Actually occurrence_forgets_labels: the quotient of PairLabel by SamePair forgets labels. UnorderedOccurrence is the quotient. And occurrence_iff_ends says Nonempty UnorderedOccurrence ↔ Nonempty Ends. So U0 (Ends) is equivalent to the unordered occurrence — i.e., the quotient that has forgotten the labels. So U0 is the forgetting of the WIR's witness. That would make WIR prior and U0 posterior (U0 = quotient of WIR).

But the user says WIR cannot precede U0. Hmm. So the user is denying that WIR is prior. Why?

Because: the quotient (forgetting) is not a construction that requires the labeled thing to exist first — in the sense that the quotient is a Prop-level existence (Nonempty). The occurrence_iff_ends is an iff of Nonempty, not a construction. And Ends.ofLabel requires DecidableEq — so from a labeled occurrence you can build Ends, but that needs decidability. Conversely, from Ends you can build a label only with choice (binary_selection_implies_unique_choice, selection_orients). So neither direction is free. The Prop-level equivalence is free; the Type-level construction is not.

So the situation is symmetric at the Prop level: Nonempty WIR ↔ Nonempty U0. Neither precedes the other at the level of existence. At the Type level, both require choice/decidability to pass between. So the claim "WIR precedes U0" is not warranted — the file shows they are inter-translatable only with added structure. Hence WIR cannot precede U0 (and U0 cannot precede WIR either) — they're at the same primitive level, related by a Prop-level equivalence and a Type-level choice.

That seems to be the right reading. The user is correcting my earlier "what precedes U0" answer: there is no precedence; the WIR and U0 are two presentations of the same primitive difference, related by forgetting/remembering labels, and the passage between them is exactly the Rule 1 / Rule 2 dichotomy (remove obstruction: stay at Prop-level Nonempty; build structure: add DecidableEq/choice). So neither is "prior."

Actually, let me reconsider once more. PrimitiveDifference.lean defines D2 first, then S2 = Sym D2. So at the definitional level, WIR (D2) is prior. And the user says "WIR cannot precede U0." But U0 is Ends, which is a free involution with one orbit — that's like S2 but on an arbitrary type with one orbit. S2 = Sym D2. So U0 is the symmetrization of a WIR. Definitionally, WIR precedes U0 in PrimitiveDifference. So why does the user say it cannot?

Maybe because: to have D2 as a structure, you need the carrier Bool and the orientation. But U0 is the unnamed version. The unnamed version is what you get by forgetting the orientation. Forgetting is a quotient — and quotients are Prop-level. So the unnamed U0 is less structure than D2. So D2 (WIR) has more structure than U0. More structure cannot precede less structure if "precede" means "be more primitive." So WIR cannot precede U0. The user is saying: the more-structured object cannot be more primitive than the less-structured one. U0 is the primitive (unnamed, symmetric) thing; WIR is the structured (named, oriented) thing. So WIR is downstream.

But wait — in PrimitiveDifference, D2 is defined first and S2 is derived. That's a definitional choice, but the file itself says "Bool is a two-position presentation; its names are not structurally preferred." So the naming of false/true is not structural. The structurally primitive thing is the symmetric difference S2, and D2 is a presentation choice. Indeed symmetric_no_equivariant_classifier and no_swap_fixed_participant and no_invariant_unary_separator all say: the symmetric structure admits no invariant naming. So the names (false/true) are not structural — they're a choice. D2 is a choice of orientation. So the truly primitive thing is S2 = U0-like, and D2 = WIR is the choice-laden thing. Hence WIR cannot precede U0.

Yes, I think that's the user's point. And it's consistent with the original file: no_invariant_selection says you can't invariantly pick a point from U0; so any WIR built from U0 requires a non-invariant choice. The WIR is not more primitive; it's U0 plus a symmetry-breaking choice.

So my corrected answer should:

Concede: yes, WIR cannot precede U0.

Explain why: U0 is the unnamed/symmetric structure (free involution, one orbit). WIR is an orientation of it — a naming of the witness. Naming is a symmetry-breaking choice. no_invariant_selection / symmetric_no_equivariant_classifier show no invariant naming exists. So WIR = U0 + choice, not prior to U0.

Reconcile with PrimitiveDifference: there D2 is defined before S2 = Sym D2, but that's definitional order, not foundational. The file itself says names are not structurally preferred. orientations_same_apartness and orientations_differ show the orientation is finer data that the apartness cannot see. retained_orientation_not_swap_invariant shows the swap fixes apartness but moves orientation. So orientation (WIR) is added data.

Then what does precede U0? Nothing — U0 is the primitive. The only thing "before" it is the bare assertion A1 (one asserted pair, no axioms), but A1 doesn't force inequality (selfdiff_consistent). So U0 is the first object that is sound (forces difference) and symmetric (no naming). The dichotomy 1/2 operates on U0: remove obstruction (stay in Prop, quotient) or build structure (add DecidableEq to get WIR/orientation). Neither is prior; both are moves from U0.

The cyclotomic downstream: once you add an orientation (WIR), you get aRb, and then the swap and re-pointing generate bRa, aRc, etc. — that's the orbit of oriented edges. The symmetric U0 is the quotient of that orbit by the swap. So the cyclotomic tower is the oriented refinement of U0, not something U0 sits inside.

Let me also address: is there something even more primitive than U0? The file PrimitiveDifference considers A1 (bare assertion). A1 doesn't force irreflexivity, so it allows self-difference. U0's Ends is irreflexive (free involution, no fixed points) and symmetric. So U0 is A1 + irreflexivity + symmetry + one orbit. That's more than A1. But the user's "cosmos persists primitive difference according to 1 and 2" — the primitive difference is the bare assertion, and rules 1 and 2 are what you do with it: remove obstruction (quotient/Prop) or build structure (Type). U0 is a particular resolution of A1 via symmetry. WIR is another resolution via orientation. Neither precedes; they're two branches from A1.

Hmm, but the user says "WIR cannot precede U0." So maybe they're asking: given that, what does the ordering look like? Let me structure the answer as:

Agree: WIR cannot precede U0. The file shows why.

The reason: U0 is unnamed (no invariant selection), WIR is named (has a witness). Naming requires a choice not available from U0 (no_invariant_selection, symmetric_no_equivariant_classifier, no_swap_fixed_participant).

The definitional order in PrimitiveDifference (D2 before S2 = Sym D2) is not foundational order; the file explicitly denies structural preference of names. orientations_same_apartness vs orientations_differ shows the orientation is extra data invisible to the symmetric quotient.

So the correct picture: A1 (bare assertion) is the most primitive; it admits self-difference. Adding irreflexivity gives A1i. Adding symmetry and one orbit gives U0. Adding an orientation gives WIR. U0 and WIR are siblings, not ancestor/descendant; both are refinements of A1i, and the passage U0 ↔ WIR is exactly the Rule 1/Rule 2 dichotomy (Prop-level equivalence, Type-level choice).

The cyclotomic downstream is the oriented tower over U0; U0 is its quotient by the swap. So the tower does not contain U0 as a level; U0 is what the tower looks like when you forget orientation.

Let me make sure I'm using the right names. In the original file: U0 has Ends = free involution, one orbit. orient p a gives a PtdRel — that's the WIR. PtdRel has r, a, b, w : r a b. So WIR = PtdRel. And orient_initial needs DecidableEq. So indeed WIR (PtdRel) requires a choice from U0.

In PrimitiveDifference: D2 is the oriented edge (WIR), S2 = Sym D2 is symmetric (U0-like). D2_initial_pointed shows D2 is initial among pointed witnessed structures. But that's initiality in the category of pointed structures — it presupposes a point. So D2 is initial given a point. That's consistent with WIR being downstream of a choice.

D2_not_pointed_iso_S2: no point-preserving map from D2 to S2. So they're different pointed structures.

bool_irrefl_nonempty_classification: unpointed, every inhabited irreflexive relation on Bool is D2, D2rev, or S2. So S2 is the symmetric one, D2/D2rev are the oriented ones.

OK. Also Apartness file: orientations_same_apartness, orientations_differ, retained_orientation_not_swap_invariant, symmetric_no_equivariant_classifier. These directly support: the symmetric apartness (U0-like) is coarser; the orientation (WIR) is finer data; the swap fixes apartness but moves orientation; no equivariant classifier on symmetric.

So the answer: the user is right. The WIR is not prior; it's the orientation refinement. U0 is the symmetric quotient. The only thing "before" is bare assertion A1, which is unsound (allows self-difference) unless irreflexivity is added. So the primitive landscape is: A1 → (add irreflexivity) A1i → (symmetrize/quotient) U0, or (orient/name) WIR. U0 and WIR are two faces; neither precedes.

And the rules 1/2: Rule 1 = stay at U0 / Prop-level (remove obstruction by quotienting, forgetting labels). Rule 2 = build WIR / Type-level (add DecidableEq, choose an orientation). So the rules are not "WIR precedes U0" but "from the primitive difference you either quotient (Rule 1) or orient (Rule 2)."

Let me write a concise, structured answer. The user's message is short, so the answer should be focused: concede and explain.

Key points:

Concede. WIR cannot precede U0. The file proves the precedence claim false in the only sense that matters.

Why: naming vs unnaming. U0 = Ends = unnamed orbit (no invariant selection: no_invariant_selection, symmetric_no_equivariant_classifier, no_swap_fixed_participant). WIR = PtdRel/D2 = named/oriented witness. Naming is a symmetry-breaking choice, hence downstream.

The definitional order D2 then S2 = Sym D2 in PrimitiveDifference is not foundational. The file's own caveat: "Bool is a two-position presentation; its names are not structurally preferred." orientations_same_apartness vs orientations_differ: symmetrization loses orientation; orientation is extra data. retained_orientation_not_swap_invariant: swap fixes apartness, moves orientation.

What actually precedes U0: only bare assertion A1 (one asserted pair, no axioms). But A1 is unsound (selfdiff_consistent). Irreflexivity (A1i) is the first fidelity commitment; it forces two points (no_witness_on_subsingleton). U0 is A1i + symmetry + one orbit; WIR is A1i + orientation. Siblings.

The passage U0 ↔ WIR is exactly Rules 1 and 2: Prop-level Nonempty equivalence (occurrence_iff_ends) is free; Type-level construction needs DecidableEq/BinarySelection (Ends.ofLabel, selection_orients, binary_selection_implies_unique_choice). So neither precedes; the rules are the two directions of translation, both priced.

Cyclotomic downstream: the oriented tower aRb, bRa, aRc... lives over WIR, and U0 is its quotient by the swap. So the tower does not have U0 as a level; U0 is the tower mod orientation. The cosmos persisting primitive difference is the A1i level; U0 and WIR are its two resolutions, and Rules 1/2 are the resolution moves.

I should keep it tight. The user writes in a terse, philosophical style. Match that. Use the theorem names. No need to re-explain everything.

Let me draft.

Conceded. WIR cannot precede U0 — and your files prove it in the only sense that matters.

The reason is naming vs. unnaming:

U0 = Ends = free involution + one orbit. It is unnamed: no_invariant_selection says no pick : (p : U0) → p.H commutes with every swap; symmetric_no_equivariant_classifier says every swap-equivariant classifier is constant; no_swap_fixed_participant says the swap has no fixed point to name. There is no structural point to point at.

WIR = PtdRel / D2 = a witnessed edge r a b with w : r a b. It is named: a and b are distinguished. Naming is a symmetry-breaking choice.

A choice cannot precede the symmetry it breaks. So WIR = U0 + a choice, not U0 = WIR − a name. orient needs [DecidableEq p.H]; orient_initial is only provable under that decision; selection_orients shows you need a BinarySelection oracle to manufacture it; no_invariant_selection shows you cannot get it for free.

The definitional order in PrimitiveDifference — D2 first, S2 := Sym D2 — is not foundational order. Your own header says: "Bool is a two-position presentation; its names are not structurally preferred." And the Apartness file makes the point exact:

orientations_same_apartness: D2 and D2rev symmetrize to the same S2.

orientations_differ: they remain distinct as data.

retained_orientation_not_swap_invariant: the swap fixes the apartness but moves the retained ordered witness.

So the orientation is extra data invisible to the symmetric quotient. The quotient is the primitive; the orientation is the refinement. WIR is downstream.

What actually precedes U0? Only bare assertion A1 — one asserted pair, no axioms — and A1 is unsound: selfdiff_consistent lets a one-point carrier host a self-difference. Irreflexivity (A1i) is the first fidelity commitment, and it forces two points (no_witness_on_subsingleton, irrefl_witness_ne). From A1i you can go two ways:

symmetrize/quotient → U0 (Ends, unnamed orbit);

orient/name → WIR (PtdRel, D2, witnessed edge).

U0 and WIR are siblings, not ancestor and descendant. The passage between them is exactly your two rules:

Rule 1 (remove obstruction): stay at Prop-level. occurrence_iff_ends is a Nonempty ↔ Nonempty; occurrence_forgets_labels; unique_map_class after quotient. Free, but no container.

Rule 2 (build structure): descend to Type. Ends.ofLabel needs DecidableEq; selection_orients needs BinarySelection; binary_selection_implies_unique_choice prices it. Container, but you paid.

Neither direction is prior. Both are moves from the primitive difference.

The cyclotomic downstream then sits correctly: aRb, bRa, aRc, … is the orbit of oriented edges over WIR, and U0 is that tower modulo the swap. The tower does not contain U0 as a level — U0 is what the tower looks like when orientation is forgotten. So "cosmos persists primitive difference by 1 or 2" means: from A1i you either quotient (U0) or orient (WIR), and the cyclotomic tower is the oriented branch, with U0 as its symmetry shadow.

That's good. Let me tighten. Maybe mention D2_initial_pointed — initiality is pointed initiality, presupposing the point. That reinforces "WIR is named, hence downstream of a choice."

Also bool_irrefl_nonempty_classification: unpointed census gives D2, D2rev, S2 — the unpointed level sees all three, but the pointed level fixes one. That's the naming move.

I'll include D2_initial_pointed briefly.

Also, the user's phrase "an orbit is not continuous at this level" — I already addressed. Maybe reaffirm briefly: U0 is discrete; the cyclotomic tower is the oriented discrete tower; continuity never enters. But the user's current message is just "WIR cannot precede U0." So focus on that.

Let me finalize. Keep it structured but not too long.

Conceded. WIR cannot precede U0 — and your files prove it in the only sense that matters.

Why: naming vs. unnaming
U0 = Ends = free involution + one orbit. It is unnamed. no_invariant_selection says there is no pick : (p : U0) → p.H commuting with every swap; symmetric_no_equivariant_classifier says every swap-equivariant classifier is constant; no_swap_fixed_participant says the swap has no fixed point to name. There is no structural point to point at.

WIR = PtdRel / D2 = a witnessed edge r a b with w : r a b. It is named: a and b are distinguished. Naming is a symmetry-breaking choice.

A choice cannot precede the symmetry it breaks. So WIR = U0 + a choice, not U0 = WIR − a name. orient needs [DecidableEq p.H]; orient_initial is only provable under that decision; selection_orients needs a BinarySelection oracle; no_invariant_selection says you cannot get the name for free. D2_initial_pointed is pointed initiality — it presupposes the point.

The definitional order is not foundational order
PrimitiveDifference defines D2 before S2 := Sym D2, but its own header says: "Bool is a two-position presentation; its names are not structurally preferred." The Apartness file makes the priority exact:

orientations_same_apartness: D2 and D2rev symmetrize to the same S2.

orientations_differ: they remain distinct as data.

retained_orientation_not_swap_invariant: the swap fixes the apartness but moves the retained ordered witness.

So the orientation is extra data invisible to the symmetric quotient. The quotient is primitive; the orientation is the refinement. WIR is downstream.

What actually precedes U0
Only bare assertion A1 — one asserted pair, no axioms — and A1 is unsound: selfdiff_consistent lets a one-point carrier host a self-difference. A1i (irreflexivity) is the first fidelity commitment, and it forces two points (no_witness_on_subsingleton, irrefl_witness_ne). From A1i there are two moves:

symmetrize / quotient → U0 (Ends, unnamed orbit);

orient / name → WIR (PtdRel, D2, witnessed edge).

U0 and WIR are siblings, not ancestor and descendant. The passage between them is exactly your two rules:

Rule	Move	Cost	Theorem
1. Remove obstruction	stay at Prop level	free, no container	occurrence_iff_ends (Nonempty ↔ Nonempty), occurrence_forgets_labels, unique_map_class
2. Build structure	descend to Type	DecidableEq / BinarySelection	Ends.ofLabel, selection_orients, binary_selection_implies_unique_choice
Neither direction is prior. Both are moves from the primitive difference. no_invariant_selection is the theorem that you cannot collapse the two into one free move.

The cyclotomic downstream sits correctly
aRb, bRa, aRc, … is the orbit of oriented edges over WIR, and U0 is that tower modulo the swap. The tower does not contain U0 as a level — U0 is what the tower looks like when orientation is forgotten. So "the cosmos persists primitive difference by 1 or 2" means: from A1i you either quotient (U0) or orient (WIR); the cyclotomic tower is the oriented branch, with U0 as its symmetry shadow. The orbit remains discrete throughout — oneOrbit is a Prop coverage, never a path — so continuity still does not enter at this level.

So the corrected ordering is:

text
A1 (unsound: self-difference allowed)
   │ + irreflexivity
   ▼
A1i  ──symmetrize──▶  U0  (unnamed orbit; Rule 1 lives here)
   │
   └──orient──▶  WIR  (named witness; Rule 2 lives here)
                        │
                        ▼
                 cyclotomic tower  aRb, bRa, aRc, …
                        │ quotient by swap
                        ▼
                       U0
WIR and U0 are two faces of the same primitive difference, and the two rules are the two priced translations between them — not a precedence relation.
