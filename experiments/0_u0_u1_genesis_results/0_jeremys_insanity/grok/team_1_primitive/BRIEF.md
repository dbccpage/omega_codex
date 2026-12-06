# Team 1 — primitive comparison

Reader 1 writes prose and math for G01–G05, and opposition for G06–G10.
Reader 2 writes prose and math for G06–G10, and opposition for G01–G05.
Developer 1 writes Lean and Python for G01–G05.
Developer 2 writes Lean and Python for G06–G10.
The arbiter closes all ten.

Cone: `fm/lean/DifferenceVocabulary.lean` and the Pass 0–4 deposit. Do not import those files. Restate only the finite fact named here.

- G01. `Difference X R` is `X → X → R` and `ZeroRelation R` is `R → Prop`.
- G02. Sameness is `Z (D x y)`.
- G03. If `Z (D x x)` and not `Z (D x y)`, then `x ≠ y`.
- G04. On a two-point `Bool` carrier, symmetry and transitivity of the zero-relation force a nothingness witness to exclude a somethingness witness. Give the concrete relation.
- G05. A one-point carrier with `D x x` outside `Z` is not a sameness of that point with itself.
- G06. One fixed input can be related to zero while two alternatives remain separated. Use `Bool`.
- G07. A transcript that stores only the output bit cannot record both inputs of a colliding pair. Use `(false, false)` and `(false, true)` with `Prod.snd` if that is the collision you checked, or state the pair you actually use.
- G08. A bystander coordinate that both parties ignore blocks a difference that lives only on that coordinate.
- G09. Switching the right factor of `(false, false)` versus `(false, true)` changes a `Prod.snd` comparison and does not change a `Prod.fst` comparison.
- G10. Kill. No declaration in the packet is a black-wall theorem. Python asserts that two equal reports can sit beside unequal decisions. Lean states that finite separation only.
