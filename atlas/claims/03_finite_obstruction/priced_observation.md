# DER-340 · Finite priced observation

Supply a finite set of states, a free report and a required answer for each
state, and a finite shelf of deterministic measurements. Measurements leave
the state unchanged. Each instrument has a natural-number price numerator in
a common unit. A positive common denominator interprets these prices as
rationals.

A fixed suite is sufficient exactly when it contains a separating instrument
for every pair with the same free report and different required answers.
The fixed optimum minimizes the sum of instrument prices over sufficient
suites, counting each instrument once.

An adaptive strategy can choose a finite deterministic decision tree after
seeing the report. Each leaf must have a common answer among its remaining
states. The cost is the largest sum of prices along any state's path.
On each report fiber the Bellman recursion gives this minimum and constructs
an attaining tree when the value is finite. The adaptive optimum is the
maximum of the fiber optima and is at most the fixed optimum. Both are
feasible exactly when every equal-report, different-answer pair can be
separated. The Lean results allow zero numerators. Positive rescaling of the
numerators and denominator preserves rational costs and optimal choices.

- [DAG JSON, node DER-340](../../../dag/derivation_dag.json) and [written derivation](../../../dag/derivations/03_finite_obstruction/der_340_priced_observation.md).
- Lean [`PricedObservation`](../../../lean4/PricedObservation.lean), namespace `OmegaCodex.PricedObservation`. The principal declarations include `sufficient_iff_hits`, `fixedOpt_spec`, `V_bellman`, `adaptiveOpt_spec`, `feasibility_iff`, and `same_rational_prices`. The [receipt](../../../docs/priced_observation_verification.json) records 99 theorems with axioms within `propext` and `Quot.sound`.
- Rust [source receipt checker](../../../code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs), [statement digest check](../../../code/rust/checks/checks_g09/src/bin/priced_observation_digests.rs), [digest coverage test](../../../code/rust/checks/checks_g09/tests/priced_observation_digests.rs), and [Lean mutation tests](../../../code/rust/checks/checks_g09/tests/test_priced_observation_mutations.rs) check the formal artifacts. [DER-339](priced_hidden_chord_square.md) has its own bounded Rust policy search.
- Anomalon ran the Lean evaluator against its independently enumerated Rust implementation for OBL-04. The [archived execution record](../../../dag/derivations/03_finite_obstruction/der_340_priced_observation/evidence/anomalon/observation_cost_pilot.obl04_record.json) reports agreement on all 376,306 declared instances. The Fano instance covers fixed suites only. The [derivation](../../../dag/derivations/03_finite_obstruction/der_340_priced_observation.md#external-obl-04-execution-record) gives the source pin, checks and coverage. Acceptance of this external run for OBL-04 is open.
- [Archived WDP source, §14.6 and GEN-WDP-47](../../finite_obstruction_calculus/witnessed_difference_programme/witnessed_difference_programme.md) and [original formalization report](../../../docs/priced_observation.md).
