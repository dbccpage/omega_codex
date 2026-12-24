# LGGR mathematical core — compression account (MUSE-001)

**AuthorityEffect:** None. MUSE-001 source-mining base commit `409c0936f06b174e10f0f8d6d0060e7fbccbe924`.
Holds_on: mining of Vol I–IV in full, Vol V ledger + chord examples, Aleph
listing/conventions; Vol VI–VIII and Aleph module bodies unfetched (GitHub
HTTP 429 hard stop) — every statement touching them is labelled.

## Answer in one paragraph

LGGR is not one theorem. It is a tower: an elementary set-level obstruction
(same report, different demand) at the bottom; an integer defect calculus
for Boolean evaluators above it; then, volume by volume, genuinely new
structure — signed aggregation, completion/derived limits, seminormed
linear fibers, norm geometry — each admitted because the layer below
cannot state the demand. Roughly: Vol I–III and the chords recover from
the obstruction pattern plus integer arithmetic; Vol IV onward does not,
and the points where it stops recovering are exactly the structure
escalations below. That boundary is the principal finding.

## The five expressions, related

- `π(a)=π(b) ∧ N(a)≠N(b)` — the obstruction. Set-level, no structure.
- `Δ_E = E_G − ∏E_i` — **failure of a specified decoding rule**
  (corrected MUSE-002, review P1): Δ(a)≠0 says the product prediction
  rule fails at `a`. It does not imply nonfactorization: singleton
  X={a}, E1=E2=1, EG=0 gives Δ=−1 while the constant decoder f=0
  recovers the global verdict. Hierarchy: nonzero defect = a specified
  decoder fails; equal report / unequal demand = every deterministic
  report-only decoder fails. A positive optimal reconstruction error
  excludes exact recovery. An infimum of zero gives a zero-error decoder
  only when the infimum is attained. Zero defect
  needs the pointwise/universal distinction (corrected MUSE-003): for the
  full local report π(x)=(E1(x),E2(x)), universal zero defect
  ∀x, Δ(x)=0 implies Factors(π, EG) via the product decoder, hence no
  obstructing pair (`EvaluatorGluingDefect.universal_zero_defect_factors`).
  The converse fails (singleton above). Five distinct conditions:
  Δ(a)=0 — specified decoder succeeds at a; ∀a, Δ(a)=0 — specified
  decoder succeeds everywhere; factorization — some decoder succeeds
  everywhere; no witnessed collision — does not alone construct an
  unrestricted total decoder; joint rejection (0,0,0) — zero defect
  without acceptance.
- `im(D) ∩ ker(Q)` — **conditional**: in Vol V, All-Green with nonzero
  inconsistency iff defects lie in watcher kernels; the intersection form
  needs linear fibers + contractivity + `hnorm_zero`. Not derivable from
  the set-level pattern; the pattern is its shadow (kernel membership =
  report collision along defect directions).
- `inf_r ‖ω−r‖` — **new structure**: norm + repair image; raw defect and
  repair distance are different quantities (controls 4–5). Analogy to
  obstruction only until a norm is admitted.
- Let `e_* = inf_f sup_x d(N(x), f(π(x)))` over total decoders. Assume
  a nonempty decoder class and a finite real infimum, and use zero worst-case
  error for an empty source. For tolerance ε, error ≤ ε is impossible when
  ε < e_*, attainable when ε > e_*, and equivalent to attainment of the
  infimum when ε = e_*. With the unit discrete metric the possible errors
  are 0 and 1, so e_* = 0 iff a total exact decoder exists. A collision
  forces e_* = 1 under decoder existence. Conversely, under classical
  choice and an inhabitant of the demand type for unrealized reports,
  fiber constancy extends to a total decoder, so e_* = 1 implies a collision.
  The empty-source example makes the decoder-existence boundary explicit.

## Three-patch witness on rational assignments

Use zero at each overlap, identity translations and `s(u_i) = a_i e_i`
at the three components. Exactly two interfaces end at each component.
Both have defect `a_i e_i`, which the receiving watcher's coordinate
deletion sends to zero. Thus `J = (0,0,0)` and
`I = 2 (|a_0| + |a_1| + |a_2|)`. The exact executable controls use
rational coefficients. The source theorem uses real coefficients.

## Core nodes (dependency order)

1. **Obstruction / factorization.** Already in Aleph, statement-verified
   MUSE-002: `Aleph.Obstruction.O/Factors/O_blocks_factors/RelWitness`
   (universe-polymorphic), `Aleph.Refinement.Joint/joint_adequate/
   joint_eq_iff/joint_least/adequate_preserves`, `Aleph.JointReports`,
   `LggrVIII.postprocessing_preserves_streaming_collision`,
   `LggrVIII.streaming_evalDefect_partition`, `LggrISignedBalance`,
   `LggrIZeroGate`. See the reconciliation report for the historical MUSE-001 draft.
   Joint refinement is the **least** distinguishing refinement
   (`joint_least`), not maximal; least separation is distinct from
   minimum encoding or acquisition cost.
2. **Defect calculus.** `EvaluatorGluingDefect` owns Boolean Δ trichotomy
   and count identities. Kernel composition under G1–G4 has separate
   hypotheses about slices, weights, and evaluators.
3. **Aggregation.** `abs_mass_zero_iff` formalizes zero-mass detection for
   arbitrary integer lists. For Boolean evaluator triples specifically,
   `abs_delta_mass_eq_egd` identifies absolute mass with the canonical
   nonzero count. Signed sums can cancel while both quantities are positive.
4. **Refinement / repair / witness.** Separating coordinate resolves a
   named collision; constant coordinate resolves nothing; joint report
   is least distinguishing (`joint_least`). Decoder levels are distinct
   (corrected MUSE-002): no witnessed collision / fiber constancy /
   descent onto realized reports / extension to all report values.
   Empty source (X=∅, R={*}, A=∅) has no pair and no decoder R→A;
   choice cannot help (`empty_source_no_pair`,
   `empty_source_no_factors`). Quotient descent machinery exists
   (`QuotientDescent.factors_iff_class_constant`, `ObsDescent`
   descend/deltaDescend iff theorems) and owns the middle levels.
5. **Completion / descent (Vol IV).** Inverse systems, 2-adic thread
   3x_n+1=(−2)^n with no integral global solution, R¹lim. Needs: directed
   systems, abelian groups, metric completion, derived limits (external
   tags 086J/07KV cited, not reproved). Correction MUSE-002: Aleph does
   own a dyadic-thread nonattainment witness —
   `1.2.0.0.17.DyadicThreadTopologyPrices` (DER-14703):
   `thirdThread_prefix_indistinguishable` (every finite prefix matched
   by an integer thread) with `not_isIntegerThread_thirdThread` (exact
   recovery fails). `dyadic_nonattainment` applies Aleph’s general
   common-lower-bound theorem to those imported declarations. R¹lim
   ownership remains unlocated.
6. **Seminormed fibers (Vol V).** J^a ≤ I, blind-spot characterization,
   no-recovery by scaling, finite-dim recovery constant (compactness —
   first analytic step, prose-only in source). Needs: linear + seminorm +
   contractivity; positivity c>0 for T5B.
7. **Norm geometry / repair distance (Vol V R1–R4, VII).** Minkowski
   distances, attainment, square roots. Needs: normed spaces over ℝ.
8. **Streaming / prefix (Vol VIII, unfetched).** Endpoint ≠ prefix
   admissibility is already a finite distinction (control 7); the volume's
   runtime gluing is uninventoried.

## Where new structure first becomes unavoidable

Additive: defect aggregation (I). Order: signed residual, mass (I/III).
Positivity: PoE normalization (I), recovery constant c>0 (V). Completion:
Vol IV thread. Linear: Vol V fibers. Metric/norm: Vol V repair distances.
Chain complex / derived limits: Vol IV R¹lim. Probability: nowhere in
fetched material — rates are rational counts, not measures. Each step has
a finite counterexample below it (cancellation, joint rejection,
invisible defect, non-descending thread) in the controls file.

## Composition survival

Survives: obstruction under report postprocessing, restriction (witness
inside), joint observers (iff both collide). Dies: obstruction under
demand postprocessing (hiding), signed defect under aggregation
(cancellation), prefix violation under endpoint evaluation. Needs fresh
witness: after completion (thread ≠ global solution), after repair
(descent back), after channel change (chords: report must separate
completions). Witness composition ≠ statement composition: two green
local witnesses compose to a red global statement exactly when the
defect lands in a blind spot.

## Repair vocabulary

Aleph refinement expresses: remove named collision, add coordinate,
construct decoder (joint). It does not yet express: repair cost
minimization (priced chords — order + cost), completion repair with
descent check (Vol IV), quotient repair distance (Vol V). Changing the
demand is not repair (demand postprocessing hides, control 9 note).
Successful completion ≠ successful descent (thread example).

## Self-application

Locally-green/globally-red integration = modules compile, names match,
hypotheses differ; ledger PENDING while copies exist (found: LEDGER.tsv
stale for LGGR); aggregate imports 408 of 709 files. Controls: claim
crosswalk with relationship classes, axiom footprints per theorem,
import-boundary checker, adversarial finite controls, and the rule that
a matching name never counts as equivalence.
