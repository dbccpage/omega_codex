# Matching warrant to mandate in an institutional audit

A review board reports how many cases received a warranted answer and how many had an authorized writer. Even error-free totals can support opposite conclusions about the number of cases ready for correction. This paper asks what the totals identify and how many paid lookups can settle the remaining ambiguity. Both questions use the same case register. They call for different audit records.

## Bounds from unpaired returns

In a batch of N named cases, A contains those with the required answer evidence and G those with the applicable grant. The report initially publishes only a = |A| and g = |G|. Define readiness here as membership in both sets. No arrival, write, or receipt of execution is implicit. For fixed counts, the attainable readiness totals are exactly the integers from max(0, a + g − N) to min(a, g). For any proposed value t in this interval, assign t cases to both, a − t to answer only, g − t to grant only, and the remaining N − a − g + t to neither. Nonnegativity proves both directions. This is the finite overlap bound underlying familiar partial-identification arguments. [Manski on partial identification](https://www.sciencedirect.com/science/article/pii/S0888613X04001124)

If counts are returned separately for shared, exhaustive, disjoint dockets, add the respective lower and upper bounds. Independent choices within dockets attain every integer in the resulting interval. For example, two four-case dockets return counts (3,3) and (1,1). Pooled totals admit zero through four ready cases. Docket totals force at least two, while four is still possible. Conversely a docketing scheme that groups receipts from different populations supplies no such bound until case alignment is established.

## The exact price of resolving the count

Give the auditor the *named* answer set A, together with g, the number of grants. A lookup of one chosen case reveals its grant bit reliably. The register and both sets remain fixed during this audit. With 0 < g < N, the minimum worst-case number of lookups required by a deterministic adaptive auditor is min(a, N − a). For g = 0 or N the answer is known with zero lookups. The formula also gives zero for an empty or full A.

For the upper bound inspect every grant in the smaller of A and its complement. If this is the complement, subtract its confirmed grants from g. For the lower bound, consider any policy with fewer than min(a, N − a) queries. At least one unread case remains on each side. An adversary can answer successive fresh queries while leaving both a grant and a nongrant among unread cases. When the remaining number of grants is one, return a nongrant. When only one nongrant remains, return a grant. Otherwise either answer preserves the invariant. Before the final unanswered pair there is always a legal choice. Place opposite bits at one unread case on each side and distribute all other remaining grants consistently. Swapping those two bits leaves the returns and all audit answers fixed while changing readiness by one. Both completions are fixed registers compatible with the entire transcript.

The same argument works independently on disjoint dockets with known grant totals. Give each docket its own adversarial replies until its local ambiguity is exhausted. The worst-case prices add after excluding dockets with all or no grants. In the four-plus-four example the combined price is two lookups when named answer sets are known, compared with four if only the pooled grant count survives. This gain and the tighter lower bound come from the same retained docket distinction.

## What would establish a correction?

The source studies distinguish an accessible answer, a justified answer, a permitted write and a performed write. The extension asks exactly how much those first two reported margins tell an auditor about simultaneous warrant and permission. Even observing every intersection member cannot distinguish two runs with identical eligibility and different execution. To measure completed corrections, a case-linked transition record is an additional term. The replay enumerates grant placements and independently minimizes the lookup decision tree through six cases. Whether a particular board actually retains stable identifiers across its two ledgers remains open. [Knowledge transfer](../../../../../experiments/008_institutional_knowledge_transfer/research_report.md) · [Darkening study](../../../../../experiments/007_institutional_darkening/paper.md) · [Finite checks](../../../../code/rust/cognitive_warfare/tests/institutional_interfaces.rs)

## Companion reading

The car example gives a historical question for the formal distinction here. Having access to a technology and being able to decline its use are different entries in a decision record. [When a technical option becomes an obligation](../../../../../experiments/006_cogops_research_sorting/ANA-006-COGOPS/210_technological_choice_and_authority/paper.md)
