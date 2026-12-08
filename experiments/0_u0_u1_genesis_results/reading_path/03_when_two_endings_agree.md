# 03 · When two endings agree (`DER-9150` / `DER-52` Gluing & WDP Anchor Transport)

<!-- markdownlint-configure-file { "MD013": false } -->

Draw a square labelled 0, 1, 2, 3. Cut its edges into four slips. Each slip must keep its two ends distinct. Rejoin slips at equal labels. Color even labels light and odd labels dark. Now put a finger on vertex 0 and follow the **other end** of either slip that reaches it. Can you give vertex 0 a single answer?

## Transition 3A: From Single-Receiver `U1` to Multi-Chart Gluing (`ANA-003-GEN` Ch.5)

| Transition Field | Specification |
| --- | --- |
| **Old report** | Local two-ended charts (`U1` single-receiver warrant from `02_whose_answer_reached_me.md`), each locally distinct and locally oriented. |
| **Failed demand** | Glue a family of supplied charts along shared boundary labels into (1) a common distinct filling, (2) a shared bit coloring, and (3) a single shared opposite-partner map. |
| **Counterexample exposing failure** | **Triangle** (`3` charts, `3` overlaps): supports a distinct filling, **fails** shared 2-coloring (parity flips 3 times around the loop) and **fails** a shared partner. **Square** (`4` charts, `4` overlaps): supports both a distinct filling **and** a shared 2-coloring (even/odd parity), yet **fails** a shared partner (vertex `0` sees opposite ends `1` and `3`). |
| **Proposed change (`Terms`)** | Supply explicit chart poles `Pole I`, generating equivalence links `links : Pole I -> Pole I -> Prop`, and check the three independent gluing criteria (`NoLocalCollapse`, `RespectsLinks` for chart orientation bits, and `CompatiblePartners` sending linked poles to equivalent opposite poles). |
| **Argument that the change works** | `completion_iff_no_local_collapse`, `coloring_iff_chart_bits`, and `unique_partner_iff_compatible` (`OccurrenceChartGluing.lean`) characterize each question separately on the equivalence closure without conflating filling, parity, and partner gluing. |

## Transition 3B: Transporting `(x, y)` into `ANA-004-WDP` (`question_preserving_encoding` -> `presheaf`, `DER-52`)

| Transition Field | Specification |
| --- | --- |
| **Old report** | Unanchored `C^1` edge differences `edges = [b - a, c - b, a - c]` on a 3-vertex triangle (`question_preserving_encoding::CochainReport` without `anchor`, or local `U_i` sections without overlap compatibility). |
| **Failed demand** | Recover `Task::ValueAtZero` (`f(0) = v`) from unanchored edge differences alone, or glue 3 local window sections on a cycle into a global section. |
| **Counterexample exposing failure** | **Running pair `(x, y)` (Stage 3, WDP):** Transport `(hist_x, hist_y)` via `(has_datum |-> constant term c)` onto the `C^0` polynomial carrier: `x = [0, 0, 0]` (`f_x(t) = 0`) vs `y = [1, 1, 1]` (`f_y(t) = 1`). Both share identical unanchored `C^1` differences `R(x) = R(y) = edges([0, 0, 0])`, while `Task { derivative: [0, 0], value_at_zero: 0 }` requires `A(x) = true != false = A(y)` (`verify_cochain` accepts `x` and rejects `y`). Separately, in `DER-52` (`three_window_frustrated_parity_obstruction`), three windows around a triangle satisfy every pairwise overlap while admitting no global assignment (`SheafGluingObstruction` in `presheaf.rs`). |
| **Proposed change (`Terms`)** | (1) **Anchor repair:** Adjoin the `C^0` vertex datum `anchor = f(0)` (`CochainReport.anchor`) checked against `Task.value_at_zero` and `Gamma2Functional::checked_face(edges) = 0`; (2) **Gluing check (`presheaf::solve_observer_descent`):** Verify a `CoveringSieve` and `LocalReportSection` family across all pairwise overlaps `U_i \cap U_j`, lifting to `C^1`+ cochain certificates whenever global gluing fails. |
| **Argument that the change works** | Anchoring `f(0)` separates `x` (`anchor = 0`) from `y` (`anchor = 1`) cleanly (`audit_cochain_carrier` confirms `anchored` factorizes while `unanchored` and `closure_only` collide). On covers, `solve_observer_descent` (`presheaf.rs`) constructs the unique `global_section` when all overlaps agree and emits an exact `SheafGluingObstruction` witness when any overlap disagrees. |

## Claim Card (Multi-Chart Gluing & Presheaf Descent)

**Statement.** Supplied links between the ends of two-ended charts give three separate questions. Each has its own criterion. On a finite covering sieve of a discrete carrier, local sections glue to a unique global section if and only if they agree on every pairwise overlap (`presheaf::solve_observer_descent`), whereas cyclic parity constraints (`DER-52`) can satisfy every pairwise overlap while obstructing any global assignment (`three_window_frustrated_parity_obstruction`).

| Question | Exact criterion |
| --- | --- |
| Can all the charts share a filling that keeps each chart's ends distinct? | No chart's ends are identified by the links and their equivalence closure. |
| Can every end receive a shared bit that differs across each chart? | Choose a bit for the first end of each chart and its complement for the other. Every link must join equal bits. |
| Can every end have one shared partner given by all its local opposites? | For each generating link, the opposite ends must lie in the same equivalence class. With distinct ends, the resulting partner is fixed-point-free. |

**Holds on.** Label the poles within each supplied chart by 0 and 1. The declared links generate an equivalence on the disjoint union of labelled poles. A common filling respects all the links. When the charts come from DER-9150, each supplies its own licensed report and endpoints. For `WDP` transport, `Task` bounds `[-BOUND, BOUND]`, `Gamma2Functional::checked_face`, `CoveringSieve`, and `LocalReportSection` are explicitly supplied. [Receipt and partner](../../../dag/derivations/01_pregenesis/owe_05/der_9150_receipt_partner_incidence.md) · [DER-52](../../../dag/derivations/06_wdp/der_52_wdp_local_compatibility_and_overlap_frustration.md)

**Extends.** The [grip exercise](02_whose_answer_reached_me.md) tests an answer at one receiver. Here the question is whether the ends and the answers supplied by several charts agree on the identifications made between charts, and how `(x, y)` transports from `genesis_report_runtime` into `question_preserving_encoding` and `presheaf`.

**Counterexamples.**

| Slips and links | Distinct filling | Shared bit | Shared partner preserving distinct ends |
| --- | --- | --- | --- |
| One edge, with no links | Yes | Yes | Yes |
| Triangle, joined at equal vertex labels | Yes | No. Three flips would change the bit on returning to 0. | No. The two slips at 0 name different partners. |
| Square, joined at equal vertex labels | Yes | Yes, by parity | No. At 0 the candidate partners are 1 and 3. |
| One edge with its own ends linked | No | No | No. The induced partner fixes the only class. |

countermodel: On `C^0` carriers, `x = [0, 0, 0]` and `y = [1, 1, 1]` produce identical unanchored edge cochains `[0, 0, 0]` while differing at `Task.value_at_zero` (`0 != 1`); on a 3-window triangle (`DER-52`), each pair of windows has a joint assignment while all three together admit none.
obstructs: Reading a global section, a `Task.value_at_zero` answer, or a unique partner off unanchored `C^1` differences or pairwise-only consistency checks.

**Proof and receipt.** Use equivalence classes as the filled ends. Every filling constant on the links is constant on their equivalence closure. Thus a collapse in the quotient obstructs every filling, and in the absence of a collapse the quotient itself works. A shared bit assigns each chart its initial bit and the opposite bit. Conversely, the link agreement makes these local values constant on classes. For the partner, the map on poles that takes each pole to the *class of its opposite* descends exactly when it agrees on the links. Following it twice returns the initial class. A fixed class would identify two ends of a chart. The current Lean proofs are `completion_iff_no_local_collapse`, `coloring_iff_chart_bits`, `unique_partner_iff_compatible`, `descended_partner_involutive`, and `descended_partner_free_iff` (axioms: `propext` and `Quot.sound` for color, partner compatibility, and fixed-point criteria; empty for involutivity), plus `three_window_frustrated_parity_obstruction` (`LocalCompatibility.lean`, `Ch05_ObstructionAndGluing.lean`). Rust executes `question_preserving_encoding::verify_cochain` and `presheaf::solve_observer_descent`. [Incidence proof](../../../fm/lean/AnomalonCosmos/loose_files/IncidenceIdentity.lean) · [Current partner and color proofs](../../../fm/lean/AnomalonCosmos/WitnessedDifference/OccurrenceChartGluing.lean#L109) · [LocalCompatibility.lean](../../../fm/lean/AnomalonCosmos/loose_files/LocalCompatibility.lean) · [Ch05_ObstructionAndGluing.lean](../../../atlas/papers/000_anomalon_cosmos/ANA-003-GEN/lean4/GenesisAtlas/Ch05_ObstructionAndGluing.lean) · [question_preserving_encoding.rs](../../../code/rust/wdp/question_preserving_encoding.rs) · [presheaf.rs](../../../code/rust/wdp/presheaf.rs) · [Recorded checks](../../../dag/derivations/owe_05_occurrence_license/chart_gluing.md#replay-and-dependencies) · [Finite replay](check_slices.py)

The square pinpoints the additional terms: the parties would have to justify why the other ends 1 and 3 count as the same for this partner question. The charts and links are supplied throughout. Whether the physical grips supply those links remains the [open binding in chapter 02](02_whose_answer_reached_me.md).

## Status Summary (Stage 3)

- **Preserved:** Exact separation of filling, 2-coloring, and partner gluing (`OccurrenceChartGluing.lean`), `DER-52` pairwise-vs-global triangle frustration, and `C^0` anchor separation of `x = [0, 0, 0]` vs `y = [1, 1, 1]`.
- **Weakened / Scoped:** `presheaf::solve_observer_descent` applies to the function sheaf on finite discrete covers; general observer presheaves with partial transport maps (`WDP-CH11-O01`) remain explicitly scoped.
- **Refuted:** Recovering `Task::ValueAtZero` from unanchored `C^1` edge differences `[0, 0, 0]` alone, or inferring global sections from pairwise overlap agreement (`DER-52`).
- **Open:** General partial-transport presheaf gluing (`WDP-CH11-O01`) and physical-grip link supply (`02_whose_answer_reached_me.md`).

Next ask how `C^0` lifts to `C^1`+ only on exhibited obstructions, how `DualWitnessCertificate` certifies minimal repair, and what failed routes look like in [one repair for every completion](04_one_repair_for_every_completion.md).
