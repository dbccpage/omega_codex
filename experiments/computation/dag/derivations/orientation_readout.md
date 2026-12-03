# From a witnessed pair to a Boolean readout

AuthorityEffect None

## Statement

Suppose $R(a,b)$ and $R$ is irreflexive. If $a=b$, substitution gives $R(a,a)$, so $a\ne b$. In Lean this is enough to embed the host’s two-element type in the carrier: send false to $a$ and true to $b$. This map runs **from a bit to a point**. Reading a point as a bit runs in the opposite direction. The distinction matters to the projection paper’s question about what a report can recover. [Projection review](projection_obstruction.md) · [Relative binary naming](cmp-004.md)

## Holds On (Terms)

The first assertion consumes a host type, its equality, an irreflexive relation, a witnessed ordered pair and Lean’s existing Boolean constructors. A third point is allowed. The stronger partner presentation `Unnamed.U0` supplies a fixed-point-free exchange and an inhabited orbit that covers the carrier. The set of ordered representatives of an unordered pair and the quotient identifying their reversals are further host constructions. The witnesses in propositional existence statements do not in general yield a uniform executable decoder.

## Discharges / Extends

| Source in Omega Codex | What the proof keeps or recovers |
| --- | --- |
| `TwonessSupply` | Distinctness of two specified points is equivalent to separation by some predicate, by some typed readout, by a witnessed irreflexive relation, and by an injection of the host Bool with those endpoints. The identity can serve as the typed readout. Requiring a *Boolean* separator for every distinct pair on every carrier implies weak excluded middle; decidable equality suffices for an individual carrier. In the pointed relation category a map to the one-point reflexive object can merge both ends. |
| `C1.Yardstick` | Initiality among the declared pointed relations is equivalent to a local Boolean readout naming the two points, an inverse on the carrier, and exactly their directed edge. In the specified construction grammar a merged pointing stays merged. A two-point carrier with both designated points at the same place is a counterexample to the proposed least nontrivial model among all the grammar’s predicates. |
| `C2.Presentations` | Under exhaustive one-orbit coverage, a fixed-point-free partner already squares to the identity. With decidable equality the quotient by exchanging the two names recovers the partner. The unordered occurrence recovered from a partner is independent of the chosen starting point. A map class to the Boolean model exists exactly when decidable equality on this carrier exists, stated in `Prop`. |
| `C5.Reflective` | `Unit ⊕ Unit` and `Option Unit` each supply a Boolean presentation. On the subtype of propositions equal to true or false, negation supplies a partner. A Boolean isomorphism exists precisely when there is a readout sending the two named propositions to their specified Boolean values. |
| `C5.ReflectionBridges` | The proposition-pair readout is equivalent to the package’s `UniqueChoiceBool`. Separately, an actual word checker has both accepted and refused inputs. Its attained verdicts form a two-point image isomorphic to Bool. Both values occur even on syntactically encoded inputs: a valid move list can ask for the wrong target. |

The distinction can be tested on paper. Draw two points connected both ways. Erase their names. For either point handed to you, its partner is still determined. To answer “is this the point I called zero?” the recipient also needs the original reference or an equivalent record. Swapping the names leaves the unnamed pair unchanged and exchanges the required answer. Under a declared orientation both relative readouts round-trip. The Rust control enumerates them. [Finite control](../../code/src/primitive_controls.rs)

## Counterexamples / Excluded Scope

On three elements a single directed edge $a\to b$ is witnessed and irreflexive. Its two named ends miss the third element. A free involution on four elements can exchange two disjoint pairs, so choosing one orbit still misses two elements. Adding a fresh point via an injection can preserve every old relation while destroying full endpoint coverage. In the pointed construction grammar, permitting arbitrary constant output models would make every two satisfiable predicates mutually interpretable. Each limitation belongs to the stated class of maps.

The unnamed exchange, a named data representation and a performed observation are separate obligations. The quantum manuscript additionally supplies states, interactions, a preparation and a measurement. None of the five modules supplies those physical terms. [Carroll’s manuscript](../../../../atlas/archive/003_projection_obstruction/010_projection_obstruction/projection_obstruction.md)

## Lean / Rust / Receipt Pointers

The receipt binds the five complete source ranges at the guide revision, their direct imports, transitive source hashes and the archived theorem-by-theorem axiom reports. For the four relocated modules the dated 24 November replays match the reviewed source. The Rust replay enumerates all 531 binary relation tables on cardinalities zero through three, finds 66 nonempty irreflexive tables, and checks both oriented readouts on its explicit two-point carrier and the four-end counterexample. The general claims about propositions and choice come from the Lean statements. [Source and replay record](orientation_readout.json) · [Checker](../../code/claims/orientation_readout.py)
