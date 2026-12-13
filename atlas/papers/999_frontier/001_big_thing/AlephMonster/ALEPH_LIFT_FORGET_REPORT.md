# ALEPH-LIFT-FORGET — reviewed scope

AuthorityEffect: None.

- **Source:** PR #1285, original head `9743babd59398c57455b43dd72a8780b813dd0ec`; standalone `AlephMonster` package, Lean 4.35.0, core only.
- **Terms:** the displayed type signatures and structure fields; host Nat/Int/Rat are imported. Structured universal properties restrict their targets and morphisms explicitly.
- **Result:** conditional algebraic results, finite countermodels, closure and factoring interfaces. The all-functions `FreeLift` interface forces a bijection; it does not construct a proper free algebra extension.
- **Checks:** historical build/audit transcript preserved in `BUILD_RECEIPT.txt`; 26,649 independent bounded controls passed during review. The revised default import graph has not been replayed in Lean. See `AlephMonster/REVIEW_1285.md` relative to the paper directory.
- **Limits:** no derivation of analytic Euler identity, the Monster, or mathematics from an empty signature. No algorithm selecting the next invariant is established.

## Implemented results and boundaries

| Component | Result represented in the Lean source | Boundary |
|---|---|---|
| Genesis | Irreflexive witnessed relation yields distinct elements; constant reports lose that distinction. | Carrier, relation and witness are supplied. |
| Engine tier 1 | Collision blocks factorization; sections give constructive factoring; refining by a separating datum removes the exhibited collision. | The datum is supplied. General factoring converses need the stated section, surjectivity or nonempty/choice terms. |
| Engine tier 2 | Galois pairs give closure/interior laws; generated closure gives a predicate-level instance. | Equality-form idempotence requires antisymmetry. This is not a reconstruction inverse. |
| Engine tier 3 | `FreeLift` gives unique extension of every function and unique comparison isomorphisms. | The all-functions property forces the unit to be bijective. Proper structured free constructions need another interface. |
| Unit | Bare/zero-seeded/unital empty closures yield respectively the empty predicate, `{zero}`, and the scalar-line image; scalar-line multiplication is commutative and associative. | Ambient multiplication need not be either; the trivial algebra shows that the scalar-line map need not be faithful. |
| Arithmetic | NNO consequences; host Int group-completion and host Rat localization universal properties. | Host types are imported; quotient reconstructions remain open. Nat→Int and Int→Rat are injective inclusions with empty residual, not lossy forget maps. |
| EulerCore | Gaussian rational field operations, `i² = -1`, and a ring-hom universal property with a chosen square root in the target. A parity character witnesses consistency of `EulerTerm`. | No analytic exponential or π is constructed. The `euler_transport` theorem conjoins facts in two carriers; no homomorphism between those carriers is supplied. |
| ToyGriess | A rational three-dimensional commutative, unital, strictly non-associative model, invariant nondegenerate form, six permutation automorphisms and scalar-line fixed points. | Not the Griess algebra. Exhaustiveness of the automorphism group is open. |
| Rivals | Split/dual and toy/associative examples agree under `forgetMul` but are separated by nilpotent or associator data. | These supplied invariants separate the exhibited pairs, not every algebra in every fiber. |
| Moonshine | Equal graded-dimension reports can hide different products or different nontrivial Z/2 traces. | Restricted finite models; no Monster module or analytic moonshine theorem. `196884 = 196883 + 1` is arithmetic only. |
| RoundTrip | Typed composition, collision obstruction, and exact Sigma-fiber packing/unpacking. | Preserved existing public API and default-build coverage. The full fiber witness is exact recovery, not compression. |

## FreeLift correction

The `FreeLift` field quantifies over arbitrary functions `B → V` and
arbitrary extensions `U → V`. Its existing `existsUnique_forget` theorem
gives `forget ∘ η = id`. Applying its existing `endo_eq_id` to
`η ∘ forget` gives the other inverse law. Thus the unit is bijective.
The earlier comment that surjectivity may fail under these same Terms was
incorrect. The proof declarations are retained; their interpretation is
restricted to the actual all-functions interface. This argument is a
source-level derivation from those declarations, not a newly replayed
Lean theorem.

The arithmetic and quadratic-extension universal properties quantify over
additive maps or ring homomorphisms. They are separate structured results;
no adapter to this `FreeLift` is asserted.

## Registry coverage

`MetaSynthesis.stageRegistry` has six rows: Bool→Unit residual; scalar-line
factoring; split/dual refinement; toy/associative refinement; graded-product
loss; equivariant trace refinement. Its row numbers do not enumerate the
whole arithmetic tower. Arithmetic/EulerCore registry integration remains
explicitly OPEN in `openStages`. `stageRegistry_all_proved` projects the
proof field of each registered claim; it does not establish completeness
of the registry.

A residual records a lost distinction. It neither chooses a separating
datum nor proves that a particular datum is the unique or minimal repair.
Empty residuals on the arithmetic inclusions also do not discover the
missing inverse operations. Those obstructions are separate displayed
equations and separate universal properties.

## Census and evidence

Counting theorem declarations after removing Lean comments gives:

| Module | Theorems |
|---|---:|
| Arithmetic | 58 |
| Engine | 41 |
| EulerCore | 17 |
| Genesis | 11 |
| MetaSynthesis | 13 |
| Moonshine | 25 |
| Rivals | 51 |
| ToyGriess | 39 |
| Unit | 30 |
| **Core subtotal** | **285** |
| Preserved LiftForget / Scalars / RoundTrip | 7 / 10 / 12 |
| **Default-import total after repair** | **314** |

`Audit.lean` has 204 distinct `#print axioms` commands, a selected audit
rather than full theorem coverage. The historical transcript contains 90
axiom-free output rows, representing 45 distinct declarations printed
twice. Other recorded dependencies are subsets of `propext`,
`Classical.choice`, and `Quot.sound`; zero custom axioms does not mean zero
core logical dependencies. `RoundTrip` retains its own 12 audit commands.

The historical transcript reports a successful 13-job build and audit at
the submitted import graph. It is kept unchanged and does not certify the
restored compatibility imports. This review changed no theorem statements,
proof bodies or structure fields. The outstanding check is a scoped
`lake build AlephMonster` from the standalone package using its pinned
Lean toolchain. Hosted `pr-fast` failed before executing job steps; the
Vercel success status is not a Lean verification result.
