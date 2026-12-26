# First things in Genesis and Omega Codex

Solve the whole problem below as an independent research reviewer. The deliverable is a complete proposed foundation, its strongest objections, and a checkable boundary where the proposal stops. Commit to your best reconstruction even if one requested bridge turns out to require a new assumption. Give enough detail for a Lean engineer and a Rust engineer to attempt the checks independently. Treat each proposed check as unexecuted unless you can actually execute it.

## The starting situation

Genesis starts from the inscription `<>` and the intention that difference can be primary while the identities of its participants remain secondary. The source discussion uses “what was this is now this and that” and “I witness you, and you witness me.” The second phrase leaves both sides unprivileged. Take these as constraints on a reconstruction. At the inscription itself the project has yet to license a carrier, objects, two labeled endpoints, an earlier and later state, an observer, a judgment, equality, or a semantics for the glyphs. The printed sequence can serve as a single metalinguistic tag even though it contains two characters. Introducing any of those notions is allowed once you name the assumption and explain the need for it. The open obligation OWE-05 is to connect the preformal inscription to a precise starting model.

The current directionless Lean floor (OWE-203 and DER-800) supplies the following data under a constructive type-theoretic host. The orbit witness is in Prop. It supplies no selected end as computational data.

```lean
structure Ends (X : Type) where
  swap : X → X
  invol : ∀ x, swap (swap x) = x
  free : ∀ x, swap x ≠ x
  oneOrbit : ∃ a, ∀ x, x = a ∨ x = swap a

structure Unpointed where
  H : Type
  ends : Ends H
```

Freeness and the one-orbit coverage proposition suffice for involution of this total partner map. Quotienting the two labels by exchange gives a unique occurrence. Raw equivariant maps can have the swap ambiguity. The Boolean model witnesses nonvacuity. An exchange-invariant deterministic distinguished end is refuted. The oriented comparison in DER-802 supplies a selected end. The local oriented bill is equivalent to decidable equality on the carrier. DER-800 prices a different task, uniform ordered extraction from supported symmetric single-pair relations on a fixed carrier, by binary selection on that carrier. Keep these comparison classes separate. No theorem so far recovers later incidences or the equality of their occupants from a single orbit.

The research aim is to justify the earliest step rigorously while keeping the supplied requirements visible. Two suggestive operations in later reports are “remove obstruction” and “create structure.” Determine where these can first receive an explicit definition and what they purchase. A formulation is weaker only relative to a specified formal comparison. Counting record fields, replacing a field with an equivalent encoding, or moving assumptions into a host does not demonstrate a reduction.

## Scenario A — The first checkable item

Reconstruct the best bridge from the uninterpreted inscription to the weakest useful candidate you can justify. Compare at least the existing free single orbit and one serious relation-only or incidence-only alternative. Specify the objects or presentations in your comparison class, allowed maps or observations, and what “weaker” means. Identify separately what is necessary for unordered occurrence, for a partner as data, for a chosen end, and for a Boolean-valued observation. Derive every eliminable assumption or provide a concrete countermodel showing why you retain it. If the bridge from the bare tag is semantic rather than mathematical, write the exact extra interpretation or construction rule, say how it would be checked, and show what fails when it is removed. The final proposal must allow the tag and the first mathematical model to have different statuses.

Give a minimal exact Lean 4 statement or a small candidate module, preferably with a constructive proof when you can provide one. Name the host principles used. Mark any missing proof steps rather than hiding them in a tactic, informal appeal to symmetry or an implicit excluded-middle or choice call. Then propose the strongest meaningful check of the same boundary without Lean. For instance, a small explicit grammar, finite model census, or independently checkable certificate may give separate evidence. Specify inputs, accepted and rejected cases, and how a wrong interpretation could survive the check. If the boundary admits no semantic test at that level, make the failure precise and give the best check of syntax, custody, or conditional semantics that remains.

## Scenario B — The first extension that can fail

Assume only the successful floor from Scenario A. Two occurrences each have a locally distinct pair of poles. All available local equality observations agree in two presentations. The first presentation reuses occupants across the occurrences and the second has fresh occupants. Explicit configurations on indices `i ∈ {0,1}` and local coordinates `b ∈ {0,1}` are `shared(i,b)=b` and `fresh(i,b)=(i,b)`. These are descriptions in a supplied comparison host. The actual project has a checked local-equality countermodel and a completion criterion for declared cross-incidence links: close the links under equivalence, and a locally distinct filling exists precisely when no incidence's own poles are identified. In three occurrences the links `0L~1L`, `1L~2L`, `2L~0R` collapse a local pair, while each two-link subfamily is satisfiable. The letters L and R are fixture labels only.

Derive what the accepted floor purchases in this scenario, what extra inputs are indispensable to state the comparison, and what additional observation or relation can make recurrence decidable under stated conditions. Draw the line between a counterexample to observational inference and a constructive method that builds a permissible completion. Give an independent finite check with concrete controls. Say what (if anything) your reconstruction licenses about the informal operations “remove obstruction” and “create structure.” Do not promote a local fixture to unrestricted persistence, causation, physical time, or a universe model.

## Required result

1. One recommended lowest mathematical floor and a ledger of every assumption it consumes.
2. A derivation, conditional interpretation, or open obligation at each link from the inscription through the first extension. Include a failed plausible alternative and the smallest countermodels you can justify within the named class.
3. One concrete Lean candidate and an independent Rust or other finite-check specification with inputs and negative controls. State the comparison class and the exact claims each checker covers.
4. The precise statements that the Atlas can print today and the ones it must leave owed. Give a minimal sequence of implementation steps. Resolve conflicts among these requirements explicitly and leave any genuinely undecidable design choice with its consequences.

## Deliverable for this run

Solve both scenarios in one answer. Start the visible answer with the conclusion, the exact assumptions to check, and the strongest countermodel. Use at most 1,800 words for the complete answer. Give direct proof sketches and an implementable finite check. Treat redundant implementations, citation searches, and a long comparison of alternative foundations as outside this run.
