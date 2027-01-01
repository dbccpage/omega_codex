# Two Ships Walk — 30 step tasks (TS-001…TS-030)

AuthorityEffect: None. Format: `experiments/sg0/regge_walk/` Expedition I.
Every step is sent with the fixed Symbol Game HEADER (rules + RECORD
schema: selected_lift / alternative_lifts / claims with statuses PROVED,
CHECKED, ASSUMED, CONJECTURE, UNRESOLVED / countermodels / operads /
antibodies / move_class / ledger_line ≤300 chars / next_prompt ≤2500
chars), the compact ledger of all previous steps, and the step task
below. One call per step, no retries, no adjudicating model. The model's
own `next_prompt` may refine the *next* step's task but may not change
the phase goal, the fences, or the closing demand (TS-030); where a
model next_prompt conflicts with the phase goal below, the phase goal
governs and the conflict is itself recorded as an antibody instance.

**Seed record (given to TS-001 verbatim).** Two ships, HOME and TURNER.
One shared trial-ID schedule. Per trial, the combined record carries:
(i) clock readings — elapsed ticks on each ship between parting and
reunion, and the tick counts on each leg; (ii) transported spin — a spin
prepared at parting, carried on TURNER's itinerary, read against an
analyzer setting chosen per trial; (iii) Bell outcomes — paired ±1
outcomes at the two ships on the same trial ID, with analyzer settings
recorded. All values exact rationals or integers. No people, no qualia,
no ambient spacetime, no carrier — classical records only.

**Standing fences (every step).** No quantum carrier may be posited.
No Hilbert space as a place. Holonomy is not curvature. Imported
structure must be declared as a Term with its price, never named as
derived. A claim about all records needs a proof or an exhaustive finite
check on a stated finite class; a claim about one record is a witness,
not a theorem.

## Phase 1 — The combined record, exactly (TS-001…TS-005)

- **TS-001.** Write the combined record as one finite object: fields,
  types, join rule on trial IDs. State what a *record* is with no
  reference to ships, space, or time — marks, comparisons, and the
  comparisons of comparisons only. RECORD must list every field the
  later phases are allowed to use; anything not listed does not exist
  for this walk.
- **TS-002.** The clock component alone: elapsed-tick cochain on
  parting → turn → reunion. Recompute the known period obstruction
  (ANA-200 TS-V-05 form: period −(k−1)²j, not exact) in the walk's own
  notation and state precisely what the clock component, alone, fails
  to be: a potential. Antibody check: is anything here being called
  curvature? It is not.
- **TS-003.** The spin-transport component alone: transported spin as a
  word in the transport schedule, read against per-trial analyzer
  settings. State the transport class being assumed (this is a Term;
  price it). Give the smallest finite example where two transport
  schedules agree on every clock reading and differ on the spin record.
- **TS-004.** The Bell component alone: the joined ±1 table on trial
  IDs, the CHSH value as an exact rational for the walk's chosen
  fixture table, and the three bounds side by side — classical 2,
  quantum 2√2 (state it as a bound, not a rational), PR box 4. What in
  the record, as a classical record, is doing the work when S > 2?
  Answer without the words "carrier", "nonlocal", or "entanglement" as
  explanations; they may appear only as labels being refused.
- **TS-005.** Phase audit. List every Term imported so far, its price,
  and which later claim will depend on it. Refuse or re-derive any
  field, schedule, or class that entered without being declared.
  Ledger line must state the combined record's exact field count.

## Phase 2 — The two standing explanations, at full strength (TS-006…TS-010)

- **TS-006.** Flat-space explanation, strongest form: construct the
  flat realization of the *clock + film* part of the combined record
  (the ANA-200 TS-V-06/TS-V-09 position: frame closure from one
  reference, joined table blind to aging). State exactly which fields
  of the combined record this realization does *not* fix.
- **TS-007.** Fixed-circuit explanation, strongest form: the circuit
  that matches the clock experiment's scores (ANA-200 TS-C-07 position:
  same state on every protocol tested). State exactly which fields of
  the combined record the circuit does not fix, and what "fixed" costs
  as a Term (who chose the circuit, on what schedule).
- **TS-008.** Put the two explanations on the same terms: one table,
  rows = combined-record fields, columns = fixed by flat / fixed by
  circuit / fixed by neither. The third column is the walk's actual
  workspace. If the third column is empty, say so — the walk then
  pivots to outcome 2 (no separation) and Phases 3–5 become the proof
  attempt.
- **TS-009.** Adversarial step: the model must argue, as strongly as it
  can, that the third column is an artefact of a bad join — e.g. that
  the trial-ID join smuggles in the separation (cf. ANA-200 TS-V-08:
  breaking the join moves S from 12/5 to 2). Every such argument is
  recorded as a countermodel candidate, not dismissed.
- **TS-010.** Phase audit: for each countermodel candidate from TS-009,
  either exhibit the finite check that kills it or carry it forward as
  an open obligation with its exact scope. No candidate dies by prose.

## Phase 3 — The separation attempt (TS-011…TS-015)

- **TS-011.** Choose the separating demand: one indexed readout family
  over the combined record, stated as a demand list, finite and
  explicit. Apply the walk's own criterion form: a decoder on realized
  report values exists iff ker(q) ⊆ ≡_D. State q and D for this walk.
- **TS-012.** First define, explicitly and finitely, the set of joint
  records each competing explanation permits on the walk's terms:
  Permitted(flat), Permitted(circuit), Permitted(classical carrier) —
  each as a decidable predicate over combined records, stated in the
  RECORD. Then search for the witness: a combined record that (i) falls
  outside **each** of the three permitted sets, and (ii) shares its
  report with a second record from which a demanded readout separates
  it. A same-report pair alone is **not** a separation: both records of
  such a pair may still lie inside every permitted set, in which case
  each explanation reproduces both and nothing has been separated. The
  search is exhaustive on the smallest finite class that could carry
  such a witness; the class and its size are stated in the RECORD. A
  found witness is CHECKED, with the exact enumeration — including the
  permitted-set membership tests — as its evidence. This permitted-set
  test is the walk's reproducibility test for the separation: any later
  step (and any reader) re-runs the same three membership tests on the
  closing witness.
- **TS-013.** If a TS-012 witness exists: minimize it. Remove fields,
  trials, and settings until removing anything else either lets it back
  into one of the three permitted sets or kills the separating readout.
  The minimal witness, its report, its separating readout, and its
  three permitted-set failures are the walk's central object;
  everything after this step is about it. If none exists in the class,
  state the class boundary as the result and enlarge exactly once,
  with the enlargement priced.
- **TS-014.** Transport the witness: does the separation survive the
  spin-transport class of TS-003 being varied over its stated family?
  Does it survive retimestamping and reordering of either ship's log
  (cf. TS-V-08 invariance)? Each survival is a separate claim with a
  separate check; the compound claim inherits none of them.
- **TS-015.** Phase audit: the separation, if any, restated with
  holds_on terms, exact domain, one boundary check, and an explicit
  list of what it does not establish. If the separation has quietly
  become a claim about gravity, a carrier, or a continuum, this step
  must cut it back or refuse it.

## Phase 4 — No carrier: presentation + demand on trial (TS-016…TS-020)

- **TS-016.** State the operator's thesis as a formal demand set: a
  presentation (finite marks, comparisons, report map) plus a demand
  list, nothing else. Derive — do not assert — what report structures
  the demand set forces. First test: does it force any phase-like
  (cyclic, order-4) structure at all, and from which demand?
- **TS-017.** The CHSH forcing test, part 1: exhibit the strongest
  Bell-type bound the TS-016 demand set forces, by finite construction.
  If the forced bound is 2, the thesis as stated is classical
  bookkeeping and the RECORD must say so.
- **TS-018.** The CHSH forcing test, part 2: if the forced bound
  exceeds 2, find the single demand whose removal drops it back to 2,
  or show no single demand does. If the bound reaches 4, the demand set
  is too weak (it allows PR boxes) and the step must name the missing
  demand that excludes them — or record that none was found.
- **TS-019.** The 2√2 question, exactly: is there a demand, statable in
  the walk's own vocabulary (distinction, kernel, quotient, residual —
  no imported Hilbert-space vocabulary), whose addition forces the
  bound to exactly the quantum value and no higher? A positive answer
  needs the finite shadow of that forcing, checked. A negative answer
  is a result, and is recorded as one.
- **TS-020.** Phase audit: what, after TS-016…TS-019, produces the
  correlations — answered in presentation + demand terms only, with
  every step cited to a checked claim or marked CONJECTURE. The phrase
  "nothing produces anything" is acceptable as a conclusion only if
  the audit shows the demand set plus presentation *is* the complete
  producing account on the stated terms.

## Phase 5 — The gravity side, honestly fenced (TS-021…TS-025)

- **TS-021.** The BMV configuration in walk vocabulary: two small
  masses, each in a two-place superposition *as a presentation* (two
  report branches per mass), coupled by nothing but gravity *as a
  demand* (the joint report must be producible by a single classical
  channel / must not be — both readings stated). No carrier language.
- **TS-022.** The no-carrier prediction: on the operator's thesis, the
  BMV joint record shows zero entanglement-type residual — the
  Penrose/Diósi-shaped outcome. State the exact finite shadow of that
  prediction: which combined-record statistic is zero, on which
  fixture, and what nonzero value would refute the thesis.
- **TS-023.** The lattice response already in the repo (ANA-200
  TS-C-08/TS-C-09: linearized 4D Regge static response = lattice
  Laplacian; mixed branch-energy difference = −4πG ε_A ε_B
  G_lattice(R)) — restate in walk vocabulary and check the walk's
  combined record can carry it. What does the Regge/lattice account
  predict for the TS-022 statistic, and does it agree with the
  no-carrier prediction or fight it?
- **TS-024.** The battery control (ANA-200 TS-C-10: a battery beside
  either clock makes χ = 0): add the battery as a field of the combined
  record and rerun the TS-012 witness search on the enlarged record.
  A separation that a battery kills was an interaction artefact; the
  RECORD must say which.
- **TS-025.** Phase audit: the gravity content of the walk, if any,
  stated as one bounded claim with its terms, or as an explicit
  negative. "Gravity" may not appear in any claim whose evidence is
  only the clock or Bell components.

## Phase 6 — Cornering and close (TS-026…TS-030)

- **TS-026.** Hallucination audit: re-read every PROVED and CHECKED
  claim in the ledger. For each CHECKED claim, name the check; for
  each PROVED claim, name the proof object or demote it. Self-graded
  move classes are re-graded by this audit, not by the step that made
  them (antibody: Self-Graded-Move-Class, from the Regge Walk review).
- **TS-027.** Basin audit: list the points where the walk reached for a
  training-basin attractor (continuum geometry, Hilbert space as a
  place, "spacetime" as a container, a named formalism imported whole)
  and what was substituted or refused at each point. New antibodies
  are minted here, in the ABX format of `../regge_walk/`.
- **TS-028.** Countermodel sweep: for the walk's central claim (the
  TS-013 separation, or the no-separation position if Phase 2 pivoted),
  construct the strongest countermodel the walk's own terms allow and
  run it. The claim survives, is scoped down, or dies — the RECORD
  states which, with the countermodel kept either way.
- **TS-029.** Operad extraction: the reusable prompt/response operads
  the walk actually exercised, in the format of
  `../regge_walk/antibodies_and_operads.md`, each with scope and open
  obligations. No operad is universal; scope is part of the entry.
- **TS-030.** Closing RECORD, declaring `closing_outcome`, exactly
  one of: (a) `separating_record` — the minimal witness, its report,
  its separating readout, **and its three permitted-set failures from
  TS-012 re-run on the final witness**, plus terms, boundary check,
  and what it does not establish; (b) `no_separation` — the proof or
  exhaustive check, its finite class, and the exact terms on which
  flat + circuit + classical accounts jointly suffice; or (c)
  `unresolved` — naming the single step where the walk got stuck and
  the smallest next demand that would unstick it. The host validates
  the closing record against the stored TS-026 and TS-028 audit
  records before accepting any outcome; a closing RECORD without both
  audits is refused by the host and the walk stands UNRESOLVED.
