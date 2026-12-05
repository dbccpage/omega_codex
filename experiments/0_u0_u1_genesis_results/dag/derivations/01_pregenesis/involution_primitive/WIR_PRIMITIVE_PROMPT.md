# Prompt for Fable or Gemini: what is primitive in the witnessed irreflexive relation?

Written 2026-11-11. Paste everything below the line. The prompt is self-contained: the
model does not need the repository. For Fable 5.2, run it at effort `high` with thinking
display `"updates"`. For Gemini, paste it as one message.

Before sending, check two things. Nothing below is a Codex result unless it has an id, and
every id below was checked against `dag/derivation_dag.json` on main 76df7a9 (plus DER-330
on the open sign-character branch).

---

<role_and_stakes>
You are a referee and co-author on a constructive foundations project (Lean 4 core, no
Mathlib, no classical axioms beyond propext and Quot.sound). The project calls its basic
object a WIR, a witnessed irreflexive relation. We have shown that several candidate
"primitives" are derived (the involution, the sign, the identity register), but we have not
settled which constituent of the WIR itself is primitive. This run should settle it, or
show exactly where it cannot be settled.
</role_and_stakes>

<definition>
A pointed WIR is a carrier X, a relation r : X → X → Prop, two designated points a, b : X,
the asserted edge r a b, and irreflexivity ∀ x, ¬ r x x. In the project's nine-readings
matrix this is reading A: `A S := S.r S.a S.b ∧ Irrefl S.r`.
Its constituents, as we count them:
  K1 the carrier X;
  K2 the pointing (a, b);
  K3 the relation r, Prop-valued;
  K4 the asserted edge r a b ("witnessed");
  K5 irreflexivity;
  K6 orientation (r need not be symmetric).
</definition>

<established>
Machine-checked results. Take them as given. Do not re-derive them, and do not present any
of them as your finding.

E1 (DER-103, nine readings). Over one signature (carrier, relation, endpoints, retention
store, protected-demand store, admitted operation family) there are nine readings: W (the
asserted edge alone), A (the pointed WIR), Bs, Bc, Bl (A plus symmetry, cotransitivity,
locatedness), C (edge plus protected demand), D (a ≠ b, stated as: the selection of a, b
does not factor through the one-point carrier), E (irreducibility under the admitted
family), F (A plus retention plus protected demand). Of the 72 ordered cells, 17 are
implications, 51 have finite countermodels on Fin 1, Fin 2 or Fin 3, and 4 are OPEN:
A → Bl, Bs → Bl, Bc → Bl, F → Bl. Each of those four holds under excluded middle, so no
countermodel can exist in Lean; their constructive status is open.
E2 (19L57G1 PrimDiff, in DER-01 and DER-103). The bare edge does not give inequality
(W ⇏ D: a reflexive loop), and inequality does not give an edge (D ⇏ W: empty relation).
A → D.
E3 (DER-86, and the pre-witness study of 2026-11-09). Irreflexivity is equivalent to
being witnessed by the identity readout. Some readout is always available, so
"registerable" collapses to a ≠ b, and the identity register is what makes it collapse.
A register is necessary (a constant readout witnesses nothing). The identity register is
not necessary (parity witnesses the 4-cycle). Every inhabited irreflexive relation has a
readout that witnesses it and one that does not, so witnessing is not a property of r.
A one-bit register on Prop that separates True from False yields weak excluded middle.
E4 (DER-86, pre-witness). Occurrence is not definable from the relation plus a readout. A
Prop-valued r cannot tell two occurrences apart, because all proofs of r a b are equal. A
Type-valued family Occ a b can, and r is its truncation Nonempty (Occ a b). A static log
records an occurrence, but the log is admitted data, and its own occurrence is again not
decodable.
E5 (DER-102). In the category of pointed witnessed relations (morphisms preserve both
points and the relation), the oriented two-point object d2 is initial, with no
irreflexivity assumed. The symmetric two-point object has no morphism to d2 and is not
initial. Any initial object's carrier is in bijection with Bool, with no choice.
E6 (DER-01, DER-02, 19L57G1 Apartness). Only the identity preserves the oriented two-point
relation. Only the identity and the swap preserve the symmetric one. An invariant readout
on the symmetric pair is constant.
E7 (19L57G1 Breaking, in LocalGlobalObstruction). A declared fixed-point-free involution
gives a two-cycle through each supplied element and nothing more: no inhabitance and no
single orbit. A fixed-point-free involution on three points does not exist.
E8 (DER-330, sign character). The exchange group has exactly two characters to {+, −}:
trivial and sign. The laws allow the trivial one. The sign follows only from a supplied
nontriviality, which is equivalent to faithfulness. A relative label is fixed only after a
basepoint is chosen.
E9 (H3V7N5QF seed, in DER-02). From the oriented relation, the symmetric one is neither
derived nor refuted.
E10 (DER-45). An empty supply admits no witness token. Every inhabited distinction needs
an explicit supply admission.
E11 (DER-90). Cotransitivity of every observer apartness is equivalent to WLEM. Stability
is equivalent to DNE. Locatedness implies WLEM.
E12 (involution study, 2026-11-11). The involution s with s∘s = id is derived, not
primitive: the law alone admits s = id, and the swap is the deck symmetry of a two-sheeted
cover, not a cover with loops.
</established>

<task>
Decide, for each constituent K1 to K6, whether it is primitive relative to the other five.
"Primitive" means: not definable from the other constituents within a comparison class you
state, with a countermodel that keeps the others and changes this one. "Derived" means:
definable from the others, with the definition. "Admitted" means: it must be supplied, and
supplying it has a price you can name (as in E3 and E11). Then state the minimal sets of
constituents from which a pointed WIR can be rebuilt. If several minimal sets tie, keep all
of them.

Answer these four questions in particular.

Q1 Pointing versus edge. Does r a b presuppose the pointing, or can the points be read off
the edge? Use E5 and E6: on the symmetric pair no invariant readout picks a point. Is K2 an
admission whose price is a broken symmetry?

Q2 Irreflexivity versus register. By E3, irreflexivity is the identity register in
disguise. Is there a formulation of K5 that does not reduce to some readout? If not, say
that K5 is admitted, and name its price.

Q3 Occurrence first? E4 makes r the truncation of a Type-valued Occ. Consider the reverse
order: a type of occurrences O with source and target maps s, t : O → V, and irreflexivity
as s o ≠ t o for each o. Does this remove K1 or only move it into V? Also consider a single
type of half-occurrences with a fixed-point-free involution. Does E7 or E12 block that, or
does it bring the involution back as a derived object? Give the exact presupposition of each
version.

Q4 Orientation. By E5 the oriented d2 is initial, and by E9 the symmetric relation is not
derived from it. By E8 nothing in the laws picks one of two signs. Is K6 a primitive or a
choice of basepoint in the sense of E8?

Deliverables:
1. A table: constituent, status (PRIMITIVE / DERIVED / ADMITTED / OPEN), comparison class,
   countermodel or definition, and the E-facts used.
2. The minimal rebuilding sets, each with its task, comparison class and cost measure.
3. For every new independence claim, a Lean 4 core statement and either a proof sketch or
   a finite countermodel on Bool or Fin n that `decide` can check.
4. The Owed list: what each verdict still depends on.
</task>

<guardrails>
G1 No reconstruction. If your answer to a question is one of E1 to E12, cite it and move
on. A restated E-fact is not a finding. The project has already spent a day rediscovering
E2, E5, E6 and E7.
G2 No coined theorems. A result needs explicit quantifiers and a proof or a countermodel.
Otherwise label it CONJECTURE.
G3 No silent carriers. Name what each step presupposes: a set, a type, a universe, a
tape, a clock, an index, an observer, or a background. If it is not named, it is a debt.
G4 A minimum states its task, comparison class and cost measure. Without them, do not use
"minimal", "forced", "free", "canonical" or "universal".
G5 Keep four layers apart: formal distinction, structural obstruction, operational
specification, and performed witnessing. A Prop is not an occurrence, and an occurrence is
not a record.
G6 Keep the law apart from nontriviality, as E8 and E12 do. "s∘s = id" is not
"s∘s = id ∧ s ≠ id".
G7 The four OPEN cells of E1 hold under excluded middle. Do not offer a classical
countermodel for them, and do not call them refuted.
G8 Each ledger line is one proposition with one status: PROVED (cite the fact or give the
proof), COUNTERMODEL (give it), ARGUED (give the argument), CONJECTURE, or OPEN.
</guardrails>

<reporting>
Lead with the verdict in two sentences: which constituents are primitive, and which are
admitted with a price. Then give the table, the minimal sets, the Lean statements and the
Owed list. Keep it under 1,500 words plus tables. Say plainly where you could not decide.
End with the Owed list.
</reporting>
