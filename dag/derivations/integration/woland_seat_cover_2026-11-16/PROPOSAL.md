# Woland seat-cover model v0: proposal

Status: proposed for agreement. AuthorityEffect: None. The classifications in the claim
table are proposed; the owner sets them. Nothing here is registered in the DAG, the Atlas or
any receipt (see "Registration" below).

Task source: anomalon sprint folder `omega_engine_ppo/plans/sprints/wo_001/` (used as a task
list) and the execution plan `reports/execution_plan_2026-11-17/plan.md`, Lane 1 item M2,
with the corrected semantics of the anomalon PR #1672 review: a seat no-glue is not an
instance obstruction, and the transfer lemma holds in one direction only.

## Source revisions

- anomalon `main` `34d7f0233b5d639a53f03caa13226485424bf756` (read only; the plan was
  written at `10089f17d`).
- omega_codex `main` `95c9e65034e3962721a8533c4866776630d9b122` (the plan was written at
  `e973e3db`; the cited modules are unchanged in between).
- 19L57G1 `main` `217130a61a1c591d42f746f7508ffa27b6f7b03b` (vocabulary only:
  `CLAUDE.md` "Assumption discipline", the twelve classes).

## Assumptions

1. A seat cover is finite and declared by the host: the carrier, the seats and every seat's
   context. A seat supplies values only; it never declares its own context.
2. Membership in a context is decidable. In Lean it is a `Nat → Nat → Bool` table read only
   inside the declared bounds.
3. F2 is `Bool` with `xor`. A gauge is one flip per seat.
4. The nerve edge list is declared by the caller; `NerveEdges` states what it must satisfy.
5. Lean 4.33 core only, no Mathlib; axioms within `{propext, Quot.sound}`.

## Intended result

A finite mathematical statement of Woland's seats with the lemmas that say when their
answers glue, every claim classified once, and the gaps named.

## The mathematics

- **Seat cover.** A finite carrier `X`, a finite set of seats `Σ`, a context `U_s ⊆ X` per
  seat, and a finite value alphabet `B`.
- **Seat section.** A total table `σ_s : U_s → B`. A *seat verdict section* is the case
  where `B` is a closed verdict alphabet (for example `{ACCEPT, REJECT, OPEN}`) and `X` is
  the set of items under review.
- **Compatibility.** `σ_s` and `σ_t` are compatible when they agree on `U_s ∩ U_t`.
- **Function lemma.** Pairwise compatibility is equivalent to one and only one global table
  on `⋃ U_s` restricting to every `σ_s`. The general form is
  `WitnessedDifference.ComponentReports.glue_exists_unique` (which assumes a cover-index
  selector) with the converse `compatible_of_restricts`. For finite seats with decidable
  contexts the selector is built by search, so no choice principle is used
  (`finite_seat_cover_glues_uniquely`). Plain verdict tables carry no obstruction beyond one
  disagreeing overlap point; there is no cohomology class to compute for them.
- **Gauge seat section.** `B = F2`, and `σ_s` is meaningful only up to one flip `g_s` per
  seat. A global section is `Λ : ⋃ U_s → F2` with `Λ = σ_s + g_s` on each `U_s`.
- **Overlap cochain and nerve.** The nerve has the seats as vertices and an edge `{s, t}`
  for each nonempty overlap. If `σ_s + σ_t` is constant on `U_s ∩ U_t`, that constant is
  `c(s, t)`. If it is not constant, the overlap conflicts and no gauge repairs it
  (`conflicting_overlap_forbids_glue`).
- **Gauge lemma.** Gauge sections glue exactly when one seat gauge explains every overlap
  difference (`gauge_glues_iff_overlap_coboundary`). On a declared nerve with constant
  differences `c`, that is `c = d0 g` (`gauge_glues_iff_nerve_exact`), and by F2 duality
  (`WitnessedDifference.F2WitnessTrichotomy.image_iff_no_separator`, used through
  `separator_exists` and `separator_not_exact`) glue fails exactly when an even subgraph `z`
  of the nerve has `<c, z> = 1` (`gauge_glue_fails_iff_nerve_separator`). In anomalon that
  `z` is what `GraphCohomologyF2::parity_certificate` returns; it is an element of the cycle
  space and may be a union of cycles.
- **Transfer lemma, one direction.** Let a sign instance be a graph on `X` with signs `a`.
  If every edge of the instance lies inside some `U_s` and every seat is locally valid
  (`σ_s(u) + σ_s(v) = a(u, v)` on each instance edge inside `U_s`), a gauge glue gives
  `d0 Λ = a`. So a separator for `a` forbids glue (`separator_forbids_seat_glue`). This is
  the statement wo_003's falsifier E2 may rest on.
- **The reverse direction is false as stated.** A seat no-glue is not an instance
  obstruction. On the path `0 - 1 - 2` with both signs `0`, seats `{0, 1}`, `{1, 2}` and
  `{0, 2}` answering `00`, `00` and `0 at 0, 1 at 2` cover both edges and are each locally
  valid (the third context holds no edge), the instance is a coboundary, and the seats do
  not glue: their nerve cocycle pairs to `1` with the triangle
  (`seat_no_glue_is_not_instance_obstruction`). The instance question is decided on the
  carrier, not on the seats.
- **Converse under connected contexts (WSC-11, not proved).** If `a` is a coboundary and
  every `U_s` induces a connected subgraph of the instance, locally valid seats glue. Paper
  argument: on a connected context a locally valid `σ_s` is determined by one value, so
  `σ_s = Λ0 + g_s` on `U_s` for a fixed solution `Λ0` of `d0 Λ0 = a` and some constant `g_s`;
  then `Λ0` with the flips `g_s` is a glue. Lean target, open (gap G4).
- **Ambiguity.** A glued function section is unique on `⋃ U_s`; points outside are
  undetermined. A glued gauge section is unique up to one flip per connected component of
  the nerve: with `k > 1` components, `2^(k-1)` global sections remain after one global
  flip is fixed. wo_002 reports both as `Ambiguous`. Not proved here.

## Lean module

`fm/lean/WitnessedDifference/SeatCoverGluing.lean`, one new root in the `WitnessedDifference`
library of `lakefile.toml`. It imports `WitnessedDifference.ComponentReports` and
`WitnessedDifference.F2WitnessTrichotomy` and edits neither. Statements:

```lean
theorem finite_seat_cover_glues_uniquely {X B : Type} (n : Nat)
    (U : Fin n → X → Prop) [∀ i x, Decidable (U i x)]
    (s : (i : Fin n) → {x // U i x} → B) (hc : Compatible U s) :
    ∃ g, Restricts U s g ∧ ∀ g', Restricts U s g' → g' = g

theorem gauge_glues_iff_overlap_coboundary (C : SeatCover) (σ : Nat → Nat → Bool) :
    GaugeGlues C σ ↔ ∃ g : Vec, OverlapCoboundary C σ g

theorem conflicting_overlap_forbids_glue (C : SeatCover) (σ : Nat → Nat → Bool)
    (s t x y : Nat) (hs : s < C.nS) (ht : t < C.nS) (hx : x < C.nX) (hy : y < C.nX)
    (hsx : C.mem s x = true) (htx : C.mem t x = true)
    (hsy : C.mem s y = true) (hty : C.mem t y = true)
    (hconf : xor (σ s x) (σ t x) ≠ xor (σ s y) (σ t y)) :
    ¬ GaugeGlues C σ

theorem gauge_glues_iff_nerve_exact (C : SeatCover) (σ : Nat → Nat → Bool)
    (nE : Nat) (p q : Nat → Nat) (c : Vec)
    (hedges : NerveEdges C nE p q) (hconst : OverlapConstant C σ nE p q c) :
    GaugeGlues C σ ↔ GaugeExact (graphBoard C.nS nE p q) c

theorem gauge_glue_fails_iff_nerve_separator (C : SeatCover) (σ : Nat → Nat → Bool)
    (nE : Nat) (p q : Nat → Nat) (c : Vec)
    (hedges : NerveEdges C nE p q) (hconst : OverlapConstant C σ nE p q c) :
    ¬ GaugeGlues C σ ↔ ∃ z, IsSeparator (graphBoard C.nS nE p q) c z

theorem separator_forbids_seat_glue (C : SeatCover) (σ : Nat → Nat → Bool)
    (nE : Nat) (u v : Nat → Nat) (a z : Vec)
    (hends : ∀ e, e < nE → u e < C.nX ∧ v e < C.nX ∧ u e ≠ v e)
    (hcover : ∀ e, e < nE → ∃ s, s < C.nS ∧ C.mem s (u e) = true ∧ C.mem s (v e) = true)
    (hvalid : ∀ s e, s < C.nS → e < nE → C.mem s (u e) = true → C.mem s (v e) = true →
      xor (σ s (u e)) (σ s (v e)) = a e)
    (hz : IsSeparator (graphBoard C.nX nE u v) a z) :
    ¬ GaugeGlues C σ

theorem seat_no_glue_is_not_instance_obstruction :
    (∀ e, e < 2 → pathU e < pathSeats.nX ∧ pathV e < pathSeats.nX ∧ pathU e ≠ pathV e) ∧
    (∀ e, e < 2 → ∃ s, s < pathSeats.nS ∧
      pathSeats.mem s (pathU e) = true ∧ pathSeats.mem s (pathV e) = true) ∧
    (∀ s e, s < pathSeats.nS → e < 2 → pathSeats.mem s (pathU e) = true →
      pathSeats.mem s (pathV e) = true →
      xor (pathSigns s (pathU e)) (pathSigns s (pathV e)) = pathInstance e) ∧
    GaugeExact (graphBoard pathSeats.nX 2 pathU pathV) pathInstance ∧
    ¬ GaugeGlues pathSeats pathSigns

theorem twisted_three_seat_nerve_separator :
    IsSeparator (graphBoard 3 3 tri0 tri1) twist (fun _ => true)
theorem twisted_three_seat_cover_does_not_glue : ¬ GaugeGlues threeSeats twistedSigns
theorem untwisted_three_seat_cover_glues : GaugeGlues threeSeats untwistedSigns
```

`GaugeGlues C σ` is `∃ g Λ : Vec, ∀ s x, s < C.nS → x < C.nX → C.mem s x = true →
Λ x = xor (σ s x) (g s)`. `graphBoard nV nE p q` is the gauge board with `d0 e v = (v = p e)
|| (v = q e)` and no faces. The separator fixture is closed by `decide`; the twisted fixture
goes through L2b with the declared nerve; the untwisted fixture uses explicit flips and an
explicit global section with nonzero signs.

Axiom census, `#print axioms` on the built module (Lean 4.33.0, 2026-11-17):

```text
'WitnessedDifference.SeatCoverGluing.finite_seat_cover_glues_uniquely' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.SeatCoverGluing.gauge_glues_iff_overlap_coboundary' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.SeatCoverGluing.conflicting_overlap_forbids_glue' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.SeatCoverGluing.gauge_glues_iff_nerve_exact' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.SeatCoverGluing.gauge_glue_fails_iff_nerve_separator' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.SeatCoverGluing.separator_forbids_seat_glue' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.SeatCoverGluing.seat_no_glue_is_not_instance_obstruction' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.SeatCoverGluing.twisted_three_seat_nerve_separator' does not depend on any axioms
'WitnessedDifference.SeatCoverGluing.twisted_three_seat_cover_does_not_glue' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.SeatCoverGluing.untwisted_three_seat_cover_glues' depends on axioms: [propext, Quot.sound]
```

## Claim table

Column order: id, claim, proposed status, evidence. Statuses are the twelve classes of
19L57G1 `CLAUDE.md` plus the two labels the owner asked for (`undefined host policy`,
`absent`). A `proved theorem` row names one Lean theorem as `Module.theorem`.

| Id | Claim | Proposed status | Evidence |
| -- | ----- | --------------- | -------- |
| WSC-01 | Finite carrier, finite seats, finite alphabet; membership is decidable | admitted primitive | Lean core `Nat`, `Bool`, `Fin` |
| WSC-02 | Seat cover `(X, Σ, U_s, B)`, contexts declared by the host | derived definition | this proposal; Lean `SeatCover` |
| WSC-03 | Seat section; seat verdict section with a closed verdict alphabet | derived definition | this proposal |
| WSC-04 | Finite seat covers glue uniquely without choice when compatible | proved theorem | `WitnessedDifference.SeatCoverGluing.finite_seat_cover_glues_uniquely` |
| WSC-05 | A global table forces pairwise compatibility | proved theorem | `WitnessedDifference.ComponentReports.compatible_of_restricts` |
| WSC-06 | Gauge seat section (F2, one flip per seat) | derived definition | this proposal; Lean `GaugeGlues` |
| WSC-07 | Overlap cochain `c` on the nerve; a non-constant difference is a conflicting overlap that forbids glue | derived definition | this proposal; Lean `OverlapConstant`, `conflicting_overlap_forbids_glue` |
| WSC-08 | Gauge glue iff one seat gauge explains every overlap difference, that is `c = d0 g` on the declared nerve | proved theorem | `WitnessedDifference.SeatCoverGluing.gauge_glues_iff_overlap_coboundary` |
| WSC-09 | `c` is a coboundary iff no separator `z` (`d0ᵀz = 0`, `<c,z> = 1`) | proved theorem | `WitnessedDifference.F2WitnessTrichotomy.image_iff_no_separator` |
| WSC-10 | Edge-covering, locally valid seats cannot glue when the instance has a separator (one direction only) | proved theorem | `WitnessedDifference.SeatCoverGluing.separator_forbids_seat_glue` |
| WSC-11 | Converse: coboundary instance and connected contexts imply glue; without connectedness it is false (`seat_no_glue_is_not_instance_obstruction`) | conjecture | paper argument above; finite check holds for three seats on three points over the path and triangle instances (`test_woland_seat_cover_proposal`); Lean OPEN (G4) |
| WSC-12 | Ambiguity: uncovered points; `2^(k-1)` sections for a nerve with `k` components | derived definition | this proposal; counted by wo_002 |
| WSC-13 | `solve_coboundary` / `parity_certificate` decide WSC-09 on a finite graph | deterministic computation | anomalon `omega_engine/crates_rs/omega_homology/src/graph_f2.rs` `solve_coboundary` (`:300`), `parity_certificate` (`:305`); no Lean correspondence |
| WSC-14 | Bulgakov's book as a cohomological optimizer of posets and presheaves | conjecture | analogy only; no source defines it (G9) |
| WSC-15 | "Optimizer": an objective with a descent step | absent | nearest object `minimum_hamming_residual` (`graph_f2.rs:320`); not an update rule (G5) |
| WSC-16 | Quorum (k of n seats) | undefined host policy | anomalon `omega_engine_woland/use_cases/teamwork_schedule.py` `until_quorum`; not a gluing condition (G10) |
| WSC-17 | Runtime-to-model correspondence | open obstruction | anomalon `omega_engine_woland/documentation/formal_operad_contract.md` ("remains open"); a correspondence table would be a map, not a proof (G7) |
| WSC-18 | Seat output to section map with a typed refusal for every malformed reply | deterministic computation | planned in wo_002; no lemma (G3) |

The supporting Lean theorems `gauge_glues_iff_nerve_exact`,
`gauge_glue_fails_iff_nerve_separator` and `conflicting_overlap_forbids_glue` back WSC-07
and WSC-08 with WSC-09; they are cited here, not given rows of their own, so the table keeps
the eighteen rows the task list fixed.

## Gaps

| Id | Name | After this slice |
| -- | ---- | ---------------- |
| G1 | Seat site | defined for finite covers (WSC-02); a poset of scenes is not defined |
| G2 | Verdict presheaf | defined for function sections and F2 gauge sections only (WSC-03, WSC-06); general presheaves stay with anomalon `finite_report_gluing::classify_presheaf_gluing` |
| G3 | Seat output to section | wo_002 implements the parser; no lemma |
| G4 | Pairwise agreement versus global section for the swarm instance | WSC-08 and WSC-10 proved; WSC-11 open; the reverse without connectedness refuted by a countermodel |
| G5 | Optimizer | absent (WSC-15) |
| G6 | Detector adequacy for seat disagreement | open; anomalon `adequacy.rs` never returns `Adequate` |
| G7 | Runtime-to-model correspondence | open (WSC-17); the anomalon correspondence table (wo_001 STORY-003) is not in this slice |
| G8 | DDC operand semantics | open; no map from operand choice to a change in verdicts |
| G9 | Analogy versus derivation | the Bulgakov framing stays a conjecture (WSC-14) |
| G10 | Quorum | undefined host policy (WSC-16) |

## Registration

Nothing is registered. On the owner's go, in a later slice: `proved theorem` and `derived
definition` rows become `DERIVED` nodes, `conjecture` and `open obstruction` rows become
`OWED`, and `absent` and `undefined host policy` rows get no node. `dag/derivation_dag.json`,
`dag/README.md` and `atlas/` are unchanged by this slice.

## Checks

- `lake build WitnessedDifference.SeatCoverGluing` and the full `lake build` (the REQUIRED
  `lean_build` gate).
- `#print axioms` as pasted above; no `sorry`, `admit`, `axiom`, `unsafe`, `partial` or
  `native_decide` token in the module.
- `cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g09 --test
  test_woland_seat_cover_proposal`: the table shape, the owner's three classifications, the
  gap list, that every `proved theorem` row names a Lean theorem that exists, and an
  exhaustive finite cross-check written apart from the Lean (every seat cover with three
  seats on three points and every sign table: brute-force glue against overlap constancy
  plus a nerve-separator search; the one-direction transfer on the path and triangle
  instances; and that converse failures without connectedness exist).

## Unresolved questions

1. WSC-11 in Lean (connected contexts), gap G4.
2. The ambiguity count WSC-12.
3. Whether the owner agrees the classifications, and when to register (DAG nodes).
4. The anomalon correspondence table (wo_001 STORY-003) and the wo_002 parser (WSC-18).
