# Aleph IR notes

AuthorityEffect: None.

On this branch, `docs/ir_0.md`, `docs/ir_1.md`, `docs/ir_2.md`, `docs/ideas.md`, and `docs/MUSE-IR-005.md` stay separate files. This note records the `_ow/one.md` disposition for the lift-and-forget checks.

## Disposition of `_ow/one.md`

Source: `_ow/one.md`, read as a research note. This section records which of its ideas fit the Aleph IR program. Each claim below has one status word. A finite check is FINITELY CHECKED.

### Governing sentence

The note's governing sentence is kept:

> Lift when compelled. Forget when permitted.

A forget is permitted only when every admitted continuation still agrees. No lift is performed when no witness compels one. The checks live in `fm/aleph_ir/aleph_ir/lift_forget.py`. Status: FINITELY CHECKED.

### Five fiber outcomes

For one report, the preimage under a forget-map is exactly one of these five outcomes.

| Fiber | Consequence | Status |
| --- | --- | --- |
| Empty | Lift obstructed | FINITELY CHECKED |
| Singleton | Unique lift | FINITELY CHECKED |
| Multiple elements | Selection required. The elements and the obstruction both remain, and no winner is selected | FINITELY CHECKED |
| Multiple equivalent elements | Unique modulo an admitted equivalence. The elements are retained | FINITELY CHECKED |
| Unknown | Insufficient evidence. This is not an empty fiber, and it does not select an element | FINITELY CHECKED |

### Fixed carrier

Partition refinement on a fixed carrier splits or merges classes already in that carrier. It does not create an object that was not in the carrier.

- One demand whose witness separates two elements of the carrier is discharged by refinement. The old report remains a coarser reading of the new classes. Status: FINITELY CHECKED.
- One demand whose required value is absent from the carrier needs a new carrier or a new operation. The old partition is not split in order to invent that value. Status: FINITELY CHECKED.

### Five-candidate ranking

The note ranks lift and forget, then obstruction and descent, composition and coherence, context and transport, and witness and distinction. That order is a research conjecture. Status: CONJECTURED.

### Not established here

- The suspicion that lift and forget, governed by witnessed obstruction, generate obstruction and descent, composition and coherence, and context and transport. Status: OPEN.
- The construction analogies (quotient, group, vector space, covering space, fiber bundle, homology, cohomology, type theory, probability, quantum mechanics, abstract interpretation, and compiler IR) are analogies. They are not equivalences. Status: OPEN.
- The \(S^0\)–\(S^6\) table. The note calls that table not a derivation. Status: OPEN.
- A reconstruction of algebra, types, categories, topology, or logic from lift and forget. Status: OPEN.
- The five names WITNESS, FORGET, LIFT, COMPOSE, and COMPARE. They are not implemented as a language, and none is claimed eliminated. Status: OPEN.

Literature pointers in the note are not fetched and are not vendored.
