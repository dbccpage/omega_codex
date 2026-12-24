# Crosswalk to the 19L57G1 finite core

AuthorityEffect: None. 2026-11-06.

This repository and [19L57G1](https://github.com/dbccpage/19L57G1) use eight
words for different objects. The table settles them. The rule adopted: **the
finite 19L57G1 definitions are the core, and each object here is read as a
declared lift**, which must name its finite carrier before it is used. The
table is a reading, not a derivation of either repository from the other and
not a proved bridge, except where a row names a theorem.

19L57G1 bars external citation inside its own files, so this table lives here
and 19L57G1 does not link back. Lean names below are declarations of
`research/institution_forces` (IF-*) and `research/actor_institution` (AI-*)
in 19L57G1.

| Term | 19L57G1 core (Lean) | Object here, read as a lift | Obligation and where it stands |
|---|---|---|---|
| carrier | a finite list `D : List Nat` of cases or states | the admitted latent state space and the compatible-model set, restricted to a finite listed set | each use here names its finite carrier; an unbounded state space is not admitted. Open on this side. |
| presentation | `p : Nat → Nat` read only on `D`, that is a finite table `D → Nat` | a context-indexed presentation map with a finite context set becomes the finite family of its sections, one table per context | none: a definition. `Nat → Nat` is metatheory; only the table on `D` is internal. |
| actor | one presentation | an actor with many presentations becomes a finite family `F` read through its joint presentation `pQ D F` | **L0, proved**: `Joint.knows_family_iff_joint` (IF-00). The two readings know the same. |
| institution | `Q : List (Nat → Nat)`, a finite list of seats | the ledger institution is `Q` together with correspondence admissions, a retention policy, lifecycle events and a mandate, which are not objects in 19L57G1 | consistent with "an institution is a kind of actor", because `pQ D Q` is a presentation (L0). The added fields are this repository's. |
| presentation family | the institution's seat list `Q` | this repository used the name for its model-uncertainty set, which is the carrier `D` (or its set of tables), not `Q` | **renamed here: presentation family (model-uncertainty set) → model family**, see [research core §10](research_core.md). "Presentation family" is kept for `Q`. |
| fiber | a signature class of `pQ D Q` in `D` | the preimage of a compression over arbitrary types | the two fiber theorems here use the choice principle over arbitrary types; they need a constructive restatement over lists before 19L57G1 can import them. Not done. |
| knowledge, information | `Knows` (factoring through `pQ`); `classCount` | prose definitions | none beyond the renaming above. Separation redundancy (IF-01) is the robustness count added in 19L57G1. |
| authorization | `Rule`, constrained by the admission `ScopedSound` (AI-13) | "evaluated and mandated", with the mandate supplied from outside | keep both, as separate fields: `ScopedSound` is a soundness admission and the mandate is a jurisdiction grant. `ScopedSound` is **unpriced** and recorded so (IF-17o). |

## A correction to an earlier summary

`pQ_exact` says the institution separates exactly the *pairs* that some seat
separates. It does not say the institution knows only what some seat knows:
`Inst.exceeds_iff` and `institution_exceeds_members` prove the opposite, and
lemma L3 (IF-13) shows that ballots can lose exactly that excess.
