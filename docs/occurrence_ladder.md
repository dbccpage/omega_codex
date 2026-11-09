# Occurrence ladder: possible, occurred, witnessed, retained

Module: [`lean/OccurrenceLadder.lean`](../lean/OccurrenceLadder.lean), namespace
`OmegaCodex.OccurrenceLadder`. It imports `PrimitiveDifference` and `TorsorAndOperations` and uses core Lean only.
Receipt: [`occurrence_ladder_verification.json`](occurrence_ladder_verification.json).
The module has 77 declarations, 46 of them theorems. The axioms are within `{propext, Quot.sound}`: 28 theorems use none, 16 use `propext` only, and 2 use both. Nothing uses `Classical.choice`.

## Question

What is the minimum admission that turns a *possible* distinction into an
*occurring* witness?

Every arrow in the ladder below is a separate obligation. Each one is stated as forced, admitted, or underivable, and every failure has a countermodel.

```
asserted difference -> irreflexive difference -> readout separation
  -> recorded occurrence -> retained observable consequence
```

## Answer in one table

| Arrow | Status | Key theorems | Countermodel / limit |
|---|---|---|---|
| asserted → irreflexive | **Admitted** | `W_irrefl`, `self_event_not_a_difference` | Omega `local_pair_does_not_force_irrefl`; an occurred self-event yields no `W`. |
| irreflexive → readout separation | **Forced** for *possible* witnessing (via `id`); **admitted** for a bounded or cotransitive readout | `irrefl_iff_possibly_witnessed`, `registerable_iff_ne`, `apart_isApart_of_ne_dec`, `id_readout_on_prop_isApart_iff_wem`, `bit_register_on_prop_gives_wem` | `constant_readout_witnesses_nothing`; `no_readout_uniform_criterion`; `triangle_needs_three`; `bit_cuts_incomparable`; `oriented_not_a_readout`; `gap_not_a_readout` |
| readout separation → recorded occurrence | **Underivable** | `occurrence_not_decodable_from_W_Q`, `readout_only_run_records_nothing`, `possible_not_witnessed` | Separating readout, no occurrence (`possible`); occurrence, blind readout (`occurred_not_witnessed`) |
| recorded → retained observable consequence | Record persists **by grammar**; witnessing persists only under an **admitted guard** | `log_mem_persists`, `witness_retained_under_reread_iff`, `guarded_run_retains_witness` | `record_persists_witness_lost`; `absorbing_stable_retains_nothing` |

The minimum witness therefore needs three admissions. None of them is derivable from `<>`:

1. **A register** with at least as many values as the task's colouring needs. A subsingleton register witnesses nothing. One bit does not cover a triangle. A bit register on `Prop` costs weak excluded middle.
2. **A readout into the register.** The identity readout is always available. That availability is why possible witnessing reduces to irreflexivity, and it is where the observer was smuggled in.
3. **An occurrence.** This is a supplied `Occurred` predicate on event identities, or a `record` step. No readout-only run produces it, and `(W, Q)` cannot decode it.

Retention is a fourth admission: a guard on later rereads. The single-step guard is exactly separation-monotonicity on the logged pairs.

## Model

```lean
structure EvModel (P : Type u) (R : Type v) where
  Event : Type w
  src dst : Event → P
  Occurred : Event → Prop
  Q : P → R

def EvModel.W (M) (a b) : Prop :=
  ∃ e, M.Occurred e ∧ M.src e = a ∧ M.dst e = b ∧ M.Q a ≠ M.Q b
```

The model keeps three things apart: event identity (`e : Event`), the proposition that an event happened (`Occurred e`), and its witnessing (`Q a ≠ Q b`). `W_is_truncation` shows that `W` is the propositional truncation of the witnessed occurrences, so `W` forgets which occurrence and how many. No occurrence count is built into any definition.

Negative fixtures (`EvModel Bool _`):

| Fixture | Event | Occurred | Q | Shows |
|---|---|---|---|---|
| `noEvents` | `Empty` | n/a | `id` | `false ≠ true` is statable while nothing is witnessed (`ne_statable_without_events`) |
| `possible` | `Unit` | `False` | `id` | A separating readout without occurrence is not witnessing |
| `blind` | `Unit` | `True` | constant | An occurrence without a separating readout is not witnessing |
| `oneEvent` | `Unit` | `True` | `id` | The positive case (`occurred_witnessed`) |
| `selfEvent` | `Unit` | `True` | `id`, loop | An occurred self-event is not a difference |
| `twoEvents` | `Bool` | `True` | `id` | Two distinct occurrences, the same `W` (`multiplicity_invisible_event`) |
| `blindAt o` | `Unit` | `o` | constant | Occurrence is not decodable from `(W, Q)` |

`orientation_lost_in_readout`: the event fixes `W false true ∧ ¬ W true false`, while `Apart Q` is symmetric. The readout discards the orientation that the record retained.

## Constructive cotransitivity

Omega's `TorsorAndOperations.IsApart` requires irreflexivity, symmetry and cotransitivity. For a readout apartness `Apart Q a b := Q a ≠ Q b`:

- `apart_isApart_of_ne_dec`: per-pair weak decidability of `Apart Q` suffices.
- `apart_isApart_of_decEq`: `DecidableEq` on the register suffices, but it is stronger than needed.
- `apart_isApart_of_located`: locatedness suffices.
- `id_readout_on_prop_isApart_iff_wem`: on `Prop` with the identity readout, cotransitivity is *exactly* weak excluded middle. This closes the cell that legacy `ContactBridge` left open for the readout-only schema.
- `bit_register_on_prop_gives_isApart`: a one-bit register on `Prop` buys it.

## Retention after a subsequent transition

The state is a log plus the current readout (`LogState`). Its events are `record e` and `reread Q'`.

- `log_mem_persists`: a recorded event stays in the log. This holds only because no event deletes anything, so it says nothing more.
- `record_persists_witness_lost`: an accepted reread keeps the event in the log but erases `Q a ≠ Q b`.
- `witness_retained_under_reread_iff`: a single reread retains every witnessed pair iff the new readout separates each logged pair the old one separated.
- `guarded_run_retains_witness`: a run under that guard retains witnessing.
- `absorbing_stable_retains_nothing`: an absorbing step is stable for every property and witnesses nothing, so stability is not retention.
- `repetition_new_record_same_witness`: recording the same event twice changes the state and not `W`.

## Provenance

The legacy source is 19L57G1 at `45bb09864f9b52ed5ecf66e977ca81f0ed623de7`, `lean4/Derivation`. It is read-only and was checked byte-identical to `research/recovered_sources/external_sources/19L57G1/lean4/Derivation`. Everything here is reconstructed; nothing was copied in bulk.

| Omega declaration | Legacy source |
|---|---|
| `apart_isApart_of_ne_dec`, `prop_ne_cotrans_iff_wem` | `ContactBridge:obsApart_cotrans`, `cotrans_schema_iff_wlem` (weakened, restated on `IsApart`) |
| `Located`, `apart_isApart_of_located` | `PrimitiveCore:Located`, `ContactBridge:located_schema_implies_wlem` |
| `oriented_not_a_readout` | `ContactBridge:d2_not_obs_complement` |
| `orientation_lost_in_readout` | `Apartness:orientations_same_apartness`, `orientations_differ` |
| `multiplicity_invisible_event` | `PrimDiff:multiplicity_invisible_to_presence`, `ObserverInventory:witnesses_are_data` (no `Nat` weights) |
| `repetition_new_record_same_witness` | `PrimDiff:repetition_no_new_content`, `repetition_new_occurrence` |
| `possible_not_witnessed`, `occurred_not_witnessed` | `Completion:separation_not_witness`, `witness_not_separation`; `Refusal:markers_invisible` |
| `mergeA`, `mergeB`, `bit_cuts_incomparable` | `PrimitiveCats:mergeA`, `mergeB`, `no_phom_mergeA_mergeB`, `no_phom_mergeB_mergeA` |
| `invariant_run`, `log_mem_persists` | `TraceAlgebra:refusal_persists_replay`; `PrimitivePassage:retention_persists` |
| `proj_preserved_run`, `readout_only_run_records_nothing` | `GraphGenesis:replay_fixes_graph_of_all`, `family_never_grows_carrier` |
| `Accepted`, `record_accepted`, `reread_same_inert` | `TransitionAlphabet:Accepted`, `accepted_true_iff` (Prop form; the Bool form needs `DecidableEq S`, which is the identity register) |
| `record_persists_witness_lost` | `TransitionAlphabet:obstEffect_colS`; Omega instance `MinimalSeparation.rt09_*` |
| `guarded_run_retains_witness`, `invariant_run_of_allowed` | `StableContent:protSep_trace_stable`; `PrimitivePassage:refineOk` |
| `absorbing_stable_retains_nothing` | `StableContent:halted_stable_not_protected` |
| `witness_retained_under_reread_iff`, `EvModel`, `W_is_truncation`, the fixtures | new |
| `WitnessedBy`, `irrefl_iff_witnessed_by_id`, `registerable_iff_ne`, `triangle_needs_three`, `Apart`, `Gap`, `bit_register_on_prop_gives_wem`, `forgotten_not_decodable` | exploratory pre-witness files (2026-11-09), revised |

### Corrections relative to the exploratory files

- `Occ` with a built-in `Fin 2` is retired. It supplied two occurrence tokens instead of admitting them, and constructing a token does not show that an event happened.
- `no_observer_free_criterion` is renamed `no_readout_uniform_criterion`. An observer-free criterion for *possible* witnessing exists (`irrefl_iff_possibly_witnessed`). What cannot be derived is that a readout *operated*.
- "Difference is forced by the host logic" is withdrawn. Being able to state `a ≠ b` supplies no inhabitants (`ne_statable_without_events`).
- "Bool is the universal minimal register" becomes "every single-pair separation factors through *some* bit, given decidable register equality". That bit is not canonical (`bit_cuts_incomparable`), and one bit does not cover a triangle.

## Notes recorded, not changed

- `RetentionAndRefusal.lean:44` appends `s.data.length` for `.reifyUntagged`, where legacy `Refusal.lean:74` appends `tok`. Omega's allocator supplies a fresh name. Legacy `reifyUntagged_eq_occurrence` and `occurrence_state_swap_invariant` do not transfer. No code change.
- The legacy `StableContent.openExactStabilityCharacterization` (l.504), marked OPEN, is false as stated. It is refuted by the reviewers' `sRev` fixture (`prot = [(1,0)]`): `protSep` checks only `(i,j) ∈ prot`, while `sepP` is symmetric. A symmetric restatement remains open. The guard here is pair-symmetric, so this artifact cannot arise.
- The "two" used here is the carrier two, admitted as `Event := Bool` or `P := Bool`. It is not the cost-two of `Minimality` / `MinimalSeparation`, which is a different notion and was deliberately left out.

## Deferred (named future slices)

- MinimalSeparation: `mu1` ties, `Mention`.
- Kernel: `nonzero_repr_iff`, `WitnessedKernel`, `value_orientation_survives`.
- Refinement: `QuotientRetention`.
- Readout capacity: `bit_adequacy_iff_injective`, `CapacityBound`.
- Admission of two: `Breaking`.
- Multiplicity measure: `WeightProfile`.

## Open

- A run-level retention iff under guards that refer to the current `Q`. Only the single-step iff is proved; for runs, only sufficiency.
- The symmetric `openExactStabilityCharacterization`.
- `Located ⇐ WLEM` (legacy `open_bridge_located`).
- What makes an `Occurred` proof evidence of an actual event rather than a description of one. Inside the formal system this is supplied, and the module only marks where it enters.

## Checks

```text
lake build OccurrenceLadder
python scripts/check_primitive_difference.py --module OccurrenceLadder --verify-receipt
OMEGA_TEST_LEAN_MUTATIONS=1 python -m unittest discover -s tests -p test_occurrence_ladder_mutations.py -v
```

The mutation test compiles 13 statement mutations. All 13 must fail. Examples: `∃ O Q` → `∀ O Q`; dropping the weak-decidability hypothesis; weak excluded middle → excluded middle; the guarded step → the unguarded step; and dropping the separation antecedent in the retention iff.

## Review

The ten-reviewer pass, the debate, and the arbiter decision are summarized in the pull request. This slice does not claim that any physical or performed witnessing occurs.
