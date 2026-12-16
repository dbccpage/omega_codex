# What can an institutional audit establish?

## Abstract

Earlier studies give fixed-margin overlap bounds, a named-lookup lemma, and prices for ordered search, parity attribution and loss of signers or custodians. Here we apply them to one eight-case register. For an auditor with the named warranted cases, docket totals cut the worst-case cost of counting eligible cases from four grant lookups to two. Naming the eligible cases costs four. Reading two certified commits first reduces the count price to one. We also give a surviving-rectangle criterion for separate signer and custodian loss budgets. Two layouts with identical counts at every signer and archive survive nine and eight of the nine permitted loss pairs.

## One register, three returns

Consider a corrections board with a closed register of eight cases in two disjoint dockets. A reviewer records whether the proposed replacement has sufficient evidence. A registrar independently records whether a designated writer holds the applicable grant at the audit cutoff. An execution journal assigns a transaction identifier to each completed write. All three services use the case keys below. For this constructed example the journal is complete through the cutoff, and an eligible case can have at most one write. The full register is the reader's answer key. Each audit design exposes only the columns or totals specified for it.

| Case | Docket | Warrant | Grant | Execution evidence at cutoff |
|---|---|---:|---:|---|
| 01 | North | 1 | 1 | Committed, J01 |
| 02 | North | 1 | 1 | Submitted, stopped before commit |
| 03 | North | 1 | 0 | No submission |
| 04 | North | 0 | 1 | No submission |
| 05 | South | 1 | 1 | Committed, J05 |
| 06 | South | 0 | 0 | No submission |
| 07 | South | 0 | 0 | No submission |
| 08 | South | 0 | 0 | No submission |

Let A be the warranted set and G the granted set. The **eligible count** is the size of their intersection. If a return contains only N, a = |A| and g = |G|, this count can take every integer between max(0, a + g − N) and min(a, g). Indeed, for any integer t in the interval, place t cases in both sets, a − t and g − t in the two exclusive cells, and N − a − g + t in neither. This construction also proves sharpness. On the pooled return (8, 4, 4), the interval is [0, 4]. On North (4, 3, 3) it is [2, 3], and on South (4, 1, 1) it is [0, 1]. Adding the two intervals gives [2, 4] because the two placements can be chosen independently. These are classical fixed-margin cell bounds. [Dobra and Fienberg, *Bounds for cell entries in contingency tables*](https://pmc.ncbi.nlm.nih.gov/articles/PMC17264/)

## The price of learning the overlap

**Proposition.** Suppose the auditor has the named set A and the grant total g. Each paid lookup reveals the grant bit of a chosen case. With fixed records, reliable replies, and 0 < g < N, the minimum worst-case number of lookups for a deterministic auditor is min(a, N − a). If g is zero or N the answer is already determined.

**Proof.** Read every grant bit on the smaller side of the partition A, complement of A. If the complement is smaller, subtract its grant count from g. For the lower bound, while fewer than the proposed price have been read, at least one unread case remains on each side. An adversary preserves at least one grant and one nongrant among unread cases. Whenever a fresh query must be answered before reaching the proposed price, at least three cases remain before that answer. Return a bit whose remaining multiplicity is at least two. At a proposed early stop, put opposite bits on two unread cases on opposite sides and fill the remaining positions to the prescribed total. Exchanging those two bits preserves every reply, including those that guided the next query, and changes the intersection by one. Both completed registers are legal. On disjoint dockets with known grant totals, run these adversaries independently. Until every docket has incurred its local price, change the completion in one unresolved docket and hold the others fixed. The prices therefore add. Query complexity on fixed-weight bit strings supplies the broader setting for this lemma. [Byramji, *Query complexity of Boolean functions on slices*](https://arxiv.org/abs/2211.16402)

On the register above, North has three grants. Reading the grant of 04, its only case outside A, leaves two grants inside A. Reading 05, the only warranted case in South, adds one. The two replies establish **three eligible cases**. Each price below is a deterministic worst-case minimum over all grant placements compatible with the starting record. A lookup reads one named grant bit. The auditor knows the named warrant set throughout.

| Grant information available before the first lookup | Required answer | Lookups |
|---|---|---:|
| Pooled grant total | Eligible count | 4 |
| Both docket grant totals | Eligible count | 2 |
| Both docket grant totals | Eligible case identities | 4 |
| Both docket grant totals and certified commits J01 and J05 | Eligible count | 1 |

For identities, North's single missing grant can be at any of four addresses. Each location gives a distinct eligible set. A negative answer identifies the missing grant; an adversary can answer yes until only one candidate remains. Three queries are necessary and sufficient in North. South needs one query at 05. The two dockets can realize their worst cases independently.

For the journal-first row, assume each valid commit certifies a grant and warrant at this same cutoff. An eligible case can remain unwritten. J05 accounts for South's only grant. In North, J01 leaves 02, 03 and 04 as possible locations of the missing grant. Placing it at 02 or 04 gives different eligible counts with the same journal. Reading 04 distinguishes the two possible counts, which proves the price of one. Submission alone supplies no grant bit on these terms.

The lookup prices assume a common case key. If named lookups first require a validated crosswalk costing c, add c once to each design that needs it. Without an alignment promise, swapping the aliases of 02 and 03 preserves each service's own rows and changes eligibility by name. Swapping the aliases of a granted warranted case and an ungranted unwarranted case in the same docket can also change the count.

## What happened to case 02?

Even a fully joined eligibility register permits two histories for 02. In one, the writer submits and the commit service stops the request. In the other the transaction commits. Reading every warrant and grant bit gives the same answers in both histories. In the constructed register, the separate execution journal and submission record resolve the choice. Its total of two completed corrections relies on the journal's completeness through the cutoff. A journal with gaps would establish two witnessed writes and leave further writes possible. Dalal and colleagues measured a 78% acknowledgment rate for nonurgent, clinically significant test results. In a separate survey, 72 of 73 responding physicians reported taking action after reviewing such a result. Those denominators refer to results and respondents respectively. They cannot be joined to calculate how many individual acknowledged results received follow-up. The eight synthetic rows here show what a case-linked journal adds. [Dalal et al., *Linking acknowledgement to action*](https://pmc.ncbi.nlm.nih.gov/articles/PMC6283058/)

## Locating a failed handoff

Treat the seven serial desks as the complete route from submission to commit. A completed traversal either stops at its first disabled desk j or commits after passing all seven. A paid receipt from desk i answers whether i < j. Write j = 8 for a healthy run. The auditor's starting record determines the candidates.

| Starting observation | Possible j | One round | Two rounds | Three rounds |
|---|---|---:|---:|---:|
| Submission only, including the possibility of commit. The final passage receipt costs one if requested. | 1 through 8 | 7 | 4 | 3 |
| Completed traversal recorded as stopped before commit, as for case 02 | 1 through 7 | 6 | 4 | 3 |

In one round, a query at desk i is the only one separating stops i and i + 1. Every interior boundary must be queried. In the second row, querying desk seven would always give zero. In r rounds with batch sizes h₁ through hᵣ, the maximum number of distinguishable positions is the product of (hᵢ + 1). Each batch divides the remaining ordered interval into at most that many subintervals. Induction over the remaining budget bounds even adaptive batch sizes, and splitting the candidates into consecutive blocks attains the bound. For two rounds three questions can distinguish at most 2 × 3 = 6 positions, while four can distinguish nine. For three rounds two questions distinguish at most four positions and three binary taps can distinguish eight. Thus **case 02 costs 6, 4 or 3** once its terminal failure is available. In a live queue, an absent commit at cutoff could also mean a request is in flight. Excluding the healthy outcome here uses the completed traversal record. [Earlier passage-receipt model](../019_locating_a_stalled_correction/locating_a_stalled_correction.md) · [Brânzei, Paparas and Recker on searching in rounds](https://arxiv.org/abs/2012.00738)

Suppose the first three desks pass 02 and the fourth stops it. Every passage bit is then fixed, whether desk seven is enabled or disabled. Once all passage results are available, exactly three extra local inspections are needed in the worst case to recover all three downstream statuses. Each can vary independently. In general the price on a stopped run is 7 − j, and on a healthy run it is zero. A passage query costs one receipt. A local inspection requires direct access to a desk that may never have received the case.

A different attribution question can arise at review. Suppose three desks each translate the same binary judgment in two steps. On 02 they report the pairs (0,0), (1,1) and (0,1). The first two path parities agree. If at most one edge report was flipped, the third path is exceptional because the true path parities all equal the same endpoint parity. Its true pair could be (0,0) or (1,1). A separately maintained calibration record of the incoming comparison at desk three distinguishes them in one read. A panel selected before the six reports arrive needs one calibration read at each of the three desks, since an omitted desk permits both completions when it is exceptional. Copying the suspect desk's own incoming report into a second log would preserve the ambiguity. Two flips on one path can cancel. The inference to a faulty report depends on the single-flip term and on independent calibration. [Harary, *On the notion of balance of a signed graph*](https://doi.org/10.1307/mmj/1028989917)

## Can the council still exclude a proposed remedy?

For case 02 the council maintains a signed, versioned list of the remedies it is empowered to consider. Its rule excludes a listed remedy when at least one valid veto remains accessible. Under a one-veto-per-role rule, exclusion of every one of n remedies survives any f role withdrawals exactly when every remedy has f + 1 or more distinct vetoing roles. Presenting f + 1 per remedy suffices. With fewer, withdraw the represented roles for an underrepresented remedy. The resulting certificate costs n(f + 1) complete returns when only individual authenticated returns count. Whether the roster covers the council's jurisdiction is a separate claim requiring the charter and the roster version.

For one listed remedy, a valid copy has both a signer and a custodian. A signer withdrawal invalidates all that signer's copies. A custodian loss removes everything it holds. With a single budget covering either kind of loss, the smallest destructive set is a vertex cover of the bipartite copy graph. With separate budgets a and b on p signers and q custodians, where a < p and b < q, the finding survives exactly when **every** (p − a) by (q − b) submatrix contains a copy. A vacant rectangle gives the failed set by taking its complements. Conversely a successful destruction leaves precisely such a vacant rectangle after spending any unused budget. This connects copy placement to the classical forbidden-biclique problem in the graph of missing copies. [Goemans on bipartite matching and covers](https://math.mit.edu/~goemans/18433S07/matching-notes.pdf) · [Kővári, Sós and Turán on forbidden bicliques](https://doi.org/10.4064/cm-3-1-50-57)

| Placement | Signer A | Signer B | Signer C | Failure pairs survived out of 9 |
|---|---|---|---|---:|
| I | X, Y | X | Z | 9 |
| II | Y, Z | X | X | 8 |

Both placements use four copies. Each named signer holds the same number in either design, as does each named archive X, Y, Z. Placement I has three disjoint pairs A–Y, B–X and C–Z. One signer withdrawal and one archive loss leave at least one. In placement II, withdrawing A and losing X destroys all four. The eight surviving pairs have no probabilistic meaning here. A council promising survival of *every* permitted loss must disclose the joint placement or an adequate certificate for it.

## Scope and reproducibility

The practical design choice is which evidence to retain for which audit. Docket totals narrowed the eligibility range. Two grant lookups settled its size. A complete journal established execution. A local receipt localized a stop, and copy placement determined whether a recorded veto survived. A field study would have to establish the shared case keys, independent calibration, completeness cutoff, and actual failure domains in a participating institution.

The four source studies at revision `3007c12e592711caed4d98ea4362b483dd818e7a` contain the original lookup, search, parity and withdrawal proofs. The finite checks enumerate grant placements, adaptive lookup trees for both targets, and passage-query batches with each starting record. Separate checks enumerate all nine loss pairs for both layouts. [Warrant and mandate](../020_matching_warrant_to_mandate/matching_warrant_to_mandate.md) · [Stalled correction](../019_locating_a_stalled_correction/locating_a_stalled_correction.md) · [Assertion checks](../012_checking_a_chain_of_assertions/checking_a_chain_of_assertions.md) · [Council certificates](../014_when_a_council_can_rule_out_every_remedy/when_a_council_can_rule_out_every_remedy.md) · [Decision-tree checks](../../../../code/rust/cognitive_warfare/tests/institutional_interfaces.rs) · [Register and custody checks](../../../../code/rust/cognitive_warfare/tests/paper_synthesis.rs)
