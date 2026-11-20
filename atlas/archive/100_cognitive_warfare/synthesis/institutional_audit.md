# What can an institutional audit establish?

## Abstract

An audit office receives two accurate totals for eight cases. One counts files with sufficient evidence for a correction. The other counts files for which a writer has permission to act. The totals are compatible with anywhere from zero to four eligible corrections. Returning the totals by docket narrows that interval to two through four. Two named lookups then settle the eligible count at three. A separate execution journal records two completed writes. We use this single constructed register to derive the exact lookup price, locate a failed handoff, and compare two arrangements of supporting records that have identical copy counts and different resilience. Each result specifies what the auditor can read and what the institution must supply for the finding to hold.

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

On the register above, North has three grants. Case 04, its only case outside A, has a grant, leaving two grants inside A. In South the only warranted case, 05, has a grant. The auditor learns **three eligible cases in two lookups**. If only the pooled grant total survives, the same named warrant register costs four lookups in the worst case. Two lookups also suffice to learn the count here without identifying *which* two of 01, 02 and 03 qualify.

These prices assume a common key. Suppose the registrar instead uses case aliases and the board has to purchase a validated crosswalk for a fixed charge c before using named lookups. Under that tariff the two designs cost c + 2 and c + 4 whenever the crosswalk is required. Without a crosswalk or another alignment promise, swapping the aliases of 02 and 03 preserves each service's own rows and changes which case is eligible. Swapping the aliases of a granted warranted case and an ungranted unwarranted case can change the eligible count itself. Real linkage costs depend on the access rules of both services.

## What happened to case 02?

Even a fully joined eligibility register permits two histories for 02. In one, the writer submits and the commit service stops the request. In the other the transaction commits. Reading every warrant and grant bit gives the same answers in both histories. In the constructed register, the separate execution journal and submission record resolve the choice. Its total of two completed corrections relies on the journal's completeness through the cutoff. A journal with gaps would establish two witnessed writes and leave further writes possible. Dalal and colleagues measured a 78% acknowledgment rate for nonurgent, clinically significant test results. In a separate survey, 72 of 73 responding physicians reported taking action after reviewing such a result. Those denominators refer to results and respondents respectively. They cannot be joined to calculate how many individual acknowledged results received follow-up. The eight synthetic rows here show what a case-linked journal adds. [Dalal et al., *Linking acknowledgement to action*](https://pmc.ncbi.nlm.nih.gov/articles/PMC6283058/)

## Locating a failed handoff

Now allow the auditor to buy a truthful passage receipt at any of seven serial desks for case 02. A receipt from desk i reads one if i precedes the first stopped desk j. Set j = 8 for an entirely healthy run. With one batch of h queries there are at most h + 1 intervals of possible stops. Across r batches of sizes h₁ through hᵣ the capacity is their product of (hᵢ + 1). The bound extends to adaptive batch sizes because every branch after the first batch faces the same remaining budget. Induction gives the largest product over budget splits. Moving one question from a larger batch to a smaller one increases the product when their sizes differ by at least two. The bound is attained by dividing the ordered candidate stops into blocks small enough to resolve with the remaining batches. For eight possible stops, one, two and three rounds thus cost **seven, four and three** questions. [Brânzei, Paparas and Recker, *Searching, Sorting, and Cake Cutting in Rounds*](https://arxiv.org/abs/2012.00738)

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

The four source studies at revision `3007c12e592711caed4d98ea4362b483dd818e7a` contain the original lookup, search, parity and withdrawal proofs. This draft joins their terms on one constructed register and compares equal-degree custody layouts. [Warrant and mandate](../matching_warrant_to_mandate.md) · [Stalled correction](../locating_a_stalled_correction.md) · [Assertion checks](../checking_a_chain_of_assertions.md) · [Council certificates](../when_a_council_can_rule_out_every_remedy.md) · [Worked-example checks](../../../../code/rust/src/cognitive_warfare/tests/paper_synthesis.rs)
