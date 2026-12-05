# 03 · When two endings agree

<!-- markdownlint-configure-file { "MD013": false } -->

Draw a square labelled 0, 1, 2, 3. Cut its edges into four slips. Each slip must keep its two ends distinct. Rejoin slips at equal labels. Color even labels light and odd labels dark. Now put a finger on vertex 0 and follow the **other end** of either slip that reaches it. Can you give vertex 0 a single answer?

**Statement.** Supplied links between the ends of two-ended charts give three separate questions. Each has its own criterion.

| Question | Exact criterion |
| --- | --- |
| Can all the charts share a filling that keeps each chart's ends distinct? | No chart's ends are identified by the links and their equivalence closure. |
| Can every end receive a shared bit that differs across each chart? | Choose a bit for the first end of each chart and its complement for the other. Every link must join equal bits. |
| Can every end have one shared partner given by all its local opposites? | For each generating link, the opposite ends must lie in the same equivalence class. With distinct ends, the resulting partner is fixed-point-free. |

**Holds on.** Label the poles within each supplied chart by 0 and 1. The declared links generate an equivalence on the disjoint union of labelled poles. A common filling respects all the links. When the charts come from DER-9150, each supplies its own licensed report and endpoints. [Receipt and partner](../../../dag/derivations/01_pregenesis/owe_05/der_9150_receipt_partner_incidence.md)

**Extends.** The [grip exercise](02_whose_answer_reached_me.md) tests an answer at one receiver. Here the question is whether the ends and the answers supplied by several charts agree on the identifications made between charts.

**Counterexamples.**

| Slips and links | Distinct filling | Shared bit | Shared partner preserving distinct ends |
| --- | --- | --- | --- |
| One edge, with no links | Yes | Yes | Yes |
| Triangle, joined at equal vertex labels | Yes | No. Three flips would change the bit on returning to 0. | No. The two slips at 0 name different partners. |
| Square, joined at equal vertex labels | Yes | Yes, by parity | No. At 0 the candidate partners are 1 and 3. |
| One edge with its own ends linked | No | No | No. The induced partner fixes the only class. |

**Proof and receipt.** Use equivalence classes as the filled ends. Every filling constant on the links is constant on their equivalence closure. Thus a collapse in the quotient obstructs every filling, and in the absence of a collapse the quotient itself works. A shared bit assigns each chart its initial bit and the opposite bit. Conversely, the link agreement makes these local values constant on classes. For the partner, the map on poles that takes each pole to the *class of its opposite* descends exactly when it agrees on the links. Following it twice returns the initial class. A fixed class would identify two ends of a chart. The current Lean proofs are `completion_iff_no_local_collapse`, `coloring_iff_chart_bits`, `unique_partner_iff_compatible`, `descended_partner_involutive`, and `descended_partner_free_iff`. The recorded dependencies are `propext` and `Quot.sound` for the color, partner compatibility and fixed-point criteria, and none for the involutivity result. [Incidence proof](../../../fm/lean/IncidenceIdentity.lean) · [Current partner and color proofs](../../../fm/lean/WitnessedDifference/OccurrenceChartGluing.lean#L109) · [Recorded checks](../../../dag/derivations/owe_05_occurrence_license/chart_gluing.md#replay-and-dependencies)

The square pinpoints the additional terms: the parties would have to justify why the other ends 1 and 3 count as the same for this partner question. The charts and links are supplied throughout. Whether the physical grips supply those links remains the [open binding in chapter 02](02_whose_answer_reached_me.md).

Next ask for [a single repair](04_one_repair_for_every_completion.md) across all the completions still in play.
