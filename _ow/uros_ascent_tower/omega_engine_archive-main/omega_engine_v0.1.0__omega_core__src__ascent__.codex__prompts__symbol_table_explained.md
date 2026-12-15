# Tower Symbol Table — Human Reference

> Same symbols as `symbol_table.md`, with plain English so you can context-switch fast.

## Arrows & Composition

| Symbol | English | Tower Example |
|--------|---------|---------------|
| `f: A → B` | A function from type A to type B | `pow_u: (f64, u32) → f64` |
| `g ∘ f` | Do f first, then g | `deriv ∘ integrate ≈ identity` |
| `id_A` | The do-nothing function on A | L000's `Composable::identity()` |
| `f: A → A` | A function from A back to itself (endomorphism) | L000's `Endomorphism<A>` |

## Functors

| Symbol | English | Tower Example |
|--------|---------|---------------|
| `F: C → D` | A structure-preserving map between two categories | L079's `Functor1` trait |
| `F(f ∘ g) = F(f) ∘ F(g)` | The functor respects composition — mapping a composed thing equals composing the mapped things | The law every functor must satisfy |
| `F(id) = id` | Mapping the identity gives you the identity | Second functor law |
| `F^{op}` | A functor that reverses arrows (contravariant) | Type constructors that flip input/output |

## Natural Transformations

| Symbol | English | Tower Example |
|--------|---------|---------------|
| `η: F ⇒ G` | A family of arrows that converts one functor into another, component by component | Changing representation without losing structure |
| `η_B ∘ F(f) = G(f) ∘ η_A` | "It doesn't matter whether you convert then map, or map then convert" — the naturality square | The compatibility condition |

## Adjunctions

| Symbol | English | Tower Example |
|--------|---------|---------------|
| `F ⊣ G` | F and G are adjoint — F freely constructs, G forgets | Free algebra ⊣ Forgetful functor |
| `Hom(FA, B) ≅ Hom(A, GB)` | "Mapping out of F's output is the same as mapping into G's output" | The adjunction isomorphism |
| `η: Id ⇒ GF` | The unit — embed A into G(F(A)) | "Wrap then forget" |
| `ε: FG ⇒ Id` | The counit — collapse F(G(B)) back to B | "Freely construct then evaluate" |

## Recursion Schemes

| Symbol | English | Tower Example |
|--------|---------|---------------|
| `μF` | The smallest thing F can build (initial algebra) | A recursive data type (e.g., a tree) |
| `νF` | The largest thing F can observe (terminal coalgebra) | An infinite stream |
| `φ: F(A) → A` | An F-algebra — a recipe for collapsing one layer of F into A | L020's `catamorphism` |
| `ψ: A → F(A)` | An F-coalgebra — a recipe for unfolding A into one layer of F | Anamorphism seed |
| `(│φ│): μF → A` | Catamorphism — recursively fold the entire structure using φ | Tree → single value |
| `[(ψ)]: A → νF` | Anamorphism — recursively unfold a seed into a structure using ψ | Seed → infinite stream |

## Limits & Colimits

| Symbol | English | Tower Example |
|--------|---------|---------------|
| `lim F` | The universal cone — the "best" way to combine everything F sees | Product, equalizer, pullback |
| `colim F` | The universal cocone — the "best" way to glue everything F sees | Coproduct, coequalizer, pushout |
| `A ×_C B` | Pullback — the pairs (a, b) that agree when mapped to C | L020_1's pullback |
| `A ⊔_C B` | Pushout — glue A and B together along their shared part C | L020_2's pushout |

## Algebraic Structures

| Symbol | English | Tower Example |
|--------|---------|---------------|
| `(G, ·, e)` | A group: a set with multiplication and inverse | Permutations, U(1) |
| `(R, +, ·, 0, 1)` | A ring: add and multiply, with identities | Integers, polynomials |
| `Z₂ = {+1, -1}` | The sign group — flip or don't flip | L004's `Sign` enum |
| `U(1) = {e^{iθ}}` | The circle group — phases | L172's holonomy |

## Analysis & Topology

| Symbol | English | Tower Example |
|--------|---------|---------------|
| `∂f/∂x` | Derivative: how fast f changes as x changes | L005's `deriv_central` |
| `∇f` | Gradient: which direction f increases fastest (vector of partials) | L005_1's `gradient` |
| `Df` | Jacobian: the matrix of all partial derivatives for a vector function | L005_1's `jacobian` |
| `∫_a^b f dx` | Integral: total area/accumulation | L002's `trapezoid`, `simpson` |
| `Σ aₖ` | Sum: add up terms | L010's `kahan_sum` |
| `‖v‖₁` | ℓ¹ norm: sum of absolute values — THE diagnostic norm from Paper 000 | L003_1's `l1_norm` |
| `H¹(X; G)` | First cohomology: measures gluing failures in the Tower | A tear = nonzero H¹ class |
| `δ: Cⁿ → Cⁿ⁺¹` | Coboundary: the operator that detects whether something can be glued | L028's coboundary |

## Tower-Specific

| Symbol | English | Tower Example |
|--------|---------|---------------|
| `Λ_n` | Lambda n — operator node in the Tower | `l005/diff.rs` |
| `Λ_n ∘ Λ_m` | Compose two Lambdas — apply m then n | Engine orchestration |
| `Λ_{n\_k}` | Interim Lambda k extracted from Lambda n during audit | `l005_1` from `l005` |
| `Ω(1)` | Bounded away from zero regardless of system size (persistence) | L006's `is_omega_one` |
