# M1 §4 — Evidence, trust, compression

## Evidence belongs to a particular witness

Legacy taxonomy labels are preserved verbatim in a
`legacy_label` field on the crosswalk row; the reviewed kind is a
separate field, never an overwrite. Kinds (definition, assumption,
theorem assertion, conjecture, construction, obstruction,
counterexample, specification, empirical finding, design decision,
question) are orthogonal to editorial role and subject; a claim
revision may carry several mathematical features (separate
`claim_feature(claim_rev_id, feature)` relation in the candidate
DDL — packing features into one column would collapse
"obstruction + construction" with whichever label was written last;
Q04).

Recorded independently, per §4, each as its own relation/attribute
group so no two can collapse: evidence method + target revision +
exact scope + quantitative bounds + status + failure details
(`evidence_run`); binding fidelity + direction (`alternative_target.
fidelity/direction`: exact, stronger-with-checked-entailment,
specialization, finite_instance, integer_reformulation,
implementation_check, countermodel, unresolved_candidate; direction:
equivalent / target_implies_unit / unit_implies_target /
target_refutes_unit / unresolved). Registration additionally
requires `fidelity_admissible(fidelity, direction, required_scope)`
against the unit's `required_scope` (on `asserted_unit`, default
`exact`): exact/equivalent and stronger/target_implies_unit satisfy
every scope; weaker fidelities only their matching scope;
countermodel/unresolved_candidate and direction mismatches never
register (14 policy rows, absence = inadmissible); axiom/
trust footprint, discharged vs external assumptions, nonvacuity,
freshness, provenance, review (`route_obligation` + run metadata);
artifact custody — current / pinned-historical / external /
mirror-only / removed / unavailable (`artifact.custody`, Q09);
novelty/attribution incl. unassessed (`attribution` rows, shared
claims keep independent contributions); legacy bucket, current
policy result, pending challenges, retractions, affected uses.
Negative evidence (countermodels, failed runs, refutations) is
queryable in the same relations with negative status — deleting it
would collapse "refuted" with "never examined" (Q09/Q10).

## Route evaluation (no evidence laundering)

For target J, release s, policy π: support is accepted iff **one
complete witness** entails J in the required context, all necessary
premises are supported or explicitly allowed, local discharges are
valid, and the witness satisfies π. Consequences, each with its
collapsing pair:

1. **Routes are evaluated separately; attributes do not pool.**
   State A: route 1 = classical proof, universal scope, no
   computational witness; route 2 = finite trial, constructive,
   domain {0,…,n}. State B: one route that is universal *and*
   constructive. Pooling route attributes (max scope × max
   constructivity) collapses A into B and Q08/Q10 report "universal
   constructive support" that no witness provides. Any combination
   requires its own validated inference row. Finite check:
   `tests/check_m1_finite.py::evidence_noncombination`.
2. **Conditional ≠ applicable.** Γ ⊢ H → P valid with H unsupported
   or impossible: the route records H as an external obligation;
   Q07 returns H, not ∅. A contradiction as intended theorem is a
   normal target kind, not an error state.
3. **Finite exactness is exact, and only finite.** A proof over a
   finite domain (incl. finite universal) is accepted at that scope;
   extension to arbitrary domains is a new claim needing its own
   witness. Classical validity and "constructive version owed" are
   two fields, not a downgrade of the first.
4. **Countermodel vs failed run.** A countermodel is evaluated
   against the exact target's quantifiers/domain/premises; a failed
   verification run refutes nothing by itself. Both are stored;
   only the first changes status.
5. **Retraction recomputes routes, not claims.** {A,B} ⇒ C and
   {D} ⇒ C; retract B → C survives via route 2 only (Q10).
   `routes_surviving_retraction` evaluates the cycle-safe
   **transitive** dependency closure per candidate route (premise
   uses → inference conclusions → premise uses …, obligations at
   every level), not direct premises only — an intermediate
   inference depending on the retracted revision kills the route,
   while a clean sibling route survives. Fence: below the candidate
   route the closure unions all sub-supports (selected sub-support
   is not recorded per `premise_use`), so it can false-kill, never
   false-survive. Route status is derived per (release, policy);
   the claim row is not edited.
6. **Bounded search honesty.** Enumerating routes is bounded;
   budget exhaustion yields UNKNOWN/PARTIAL with the frontier
   recorded, never "no support". Nondominated assumption sets may be
   retained where useful. If a lattice of evidence states is
   proposed, its order and laws must be proved and joins shown
   unable to manufacture unavailable evidence — the pooling collapse
   in (1) is precisely an unjustified join, so the candidate design
   uses *sets of routes*, not a lattice, until that proof exists.
7. **Separate verdicts.** Diagram completeness, formal validity,
   prose fidelity, current replayability are four results per route,
   never one status. An independently checked proof is a witness
   without reconstructing its internal tree in SQL; its footprint
   and custody still are recorded.

## Three compression guarantees

Representation q : X → Q, protected observations D, permitted
operations G, parameters, context, refusal semantics, admissible
future queries, recovery requirements — all declared before any
guarantee is claimed. Deterministic partial operations include
definedness and observable refusal reason in each trace;
nondeterminism needs its own stated semantics.

1. **Fixed observations:** ker(q) ⊆ ⋂_{d∈D} ker(d); each d factors
   through im(q).
2. **Future observations:** q(x)=q(y) ⇒ indistinguishable outcomes
   under every admissible continuation, incl. empty continuation and
   observable failures. Evidence: proof, exhaustive finite
   certificate, or explicitly bounded check. Finite testing cannot
   grant an unbounded guarantee.
3. **Executable transitions:** for deterministic g, q(x)=q(y) ⇒
   g defined on x iff on y, and q(g(x)) = q(g(y)); supply the induced
   update on im(q), verify commutation, and for execution supply a
   computable implementation + tests. (2) alone can be weaker than
   (3) — AIR-C02 below.

Retained supplement κ refines q to (q, κ); guarantees are rechecked
on the pair and κ is charged to storage/provenance/replay cost.
Existence of a decoder ≠ runnable decoder. Demand-set expansion ⇒
revalidate or restore from retained original. Every consolidation
carries an explicit loss record; unsupported destructive
consolidation is refused. Compression is measured by preserved
queries/replayability, never by deletion counts (§1).

### AIR-C01 — flattening destroys parent (fixed-observation failure)

Paths p₁ = [A, "B.C"] and p₂ = [A, B, C] flatten (join with ".") to
the same display "A.B.C": q(p₁) = q(p₂). Protected observation
parent(·): parent(p₁) = [A], parent(p₂) = [A, B] — different.
Hence ker(q) ⊄ ker(parent): guarantee (1) fails for D ∋ parent, and
no function on flattened strings computes parent. This is the
quoted-identifier / dotted-component hazard of §7 (`0.0.0.0.0`
reading addresses, literal dotted components) and of any
path-string-as-identity scheme in Q01/Q11/Q16: identity must be the
structured component sequence; display flattening is a projection,
not a key. Finite check: `air_c01`.

### AIR-C02 — future-observation agreement without executable update

X = {a, b, c}, constant observations (every admissible observation
returns the same value on all states — so guarantee (2) holds
trivially: all observed futures agree), q(a) = q(b) ≠ q(c),
g(a) = a, g(b) = c. Then q(a) = q(b) but q(g(a)) = q(a) ≠ q(c) =
q(g(b)): no induced update ḡ on im(q) satisfies ḡ∘q = q∘g, since
ḡ(q(a)) would have to equal both q(a) and q(c). Guarantee (3)
fails while (2) holds. Moral: indistinguishability under a weak
observation set licenses *reading* compressed states, not *running*
transitions on them; an Aleph IR normal form / registry projection
that passes observational tests still owes the commuting-update
proof before it may replace the original in execution. Finite
check: `air_c02`. Distinguish from DA-07/DA-12: those are bare
prohibitions (a purported generalization refuted by countermodel,
§6 case), whereas AIR-C02 is a fixed deterministic experiment
separating two named guarantees — the countermodel is the triple
(q, g, observations), not a claim about a mathematical object.
Greatestness/uniqueness/termination/confluence are claimed only
where separately proved; a canonical form for a restricted
representation does not settle general theorem equivalence (Q11).
