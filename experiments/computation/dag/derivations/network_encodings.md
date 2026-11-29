# What survives spelling a formula as a network?

AuthorityEffect None

## Statement

Use three named clauses \(A=(x), B=(\neg x\lor y), C=(y)\), with one cluster for each clause in tape order. Every spelling of the same set of clauses has exactly one satisfying assignment on its two variables, \(x=y=1\). Join consecutive occurrences of each variable in reading order. The first two spellings below put different loads on the cluster at tape position 2.

| Tape order | Occurrence equalities between positions | Incident tests at positions 1, 2, 3 |
| --- | --- | --- |
| A B C | \(x:1\leftrightarrow2,\; y:2\leftrightarrow3\) | 1, 2, 1 |
| B A C | \(x:1\leftrightarrow2,\; y:1\leftrightarrow3\) | 2, 1, 1 |

The formula as a set determines satisfiability and the assignment count on a declared domain. It loses the load on a particular *tape position*. Retaining the spelling suffices to reconstruct that load. The total directed cross-cluster capacity is four in both cases. An independent enumeration checks all six clause orders, both orders of the literals in \(B\), and every one of the 512 padded bit strings per spelling. [Local check and its inputs](../../code/claims/network_encodings.py) · [Source readings and numerical results](network_encodings.json)

## Holds On (Terms)

In Claude's ETH formalization for Anthropic, a printed setting stores one bit per occurrence. The machine layout reserves three positions per clause. For the three clauses above there are four occupied positions and five vacant ones. Forcing each vacant bit to zero gives one accepting padded word per spelling. Leaving those five bits free gives 32, with the same decoded variable assignment in every case. Variable names and signs must be retained so the two occurrences of \(x\) carry its same value even though one literal is negated. There are no free variables in this example. [Occurrence and padding definitions](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/networks/Coding/Defs.lean) · [General local padding calculation](edge_reports.md)

## Discharges / Extends

The occurrence proof matches ordered positions against the next occurrence of the same variable, preserves the crossing factors, and shows that a padded setting off the image has zero weight. Together these preserve the signed network value. On the paper's three-clause example with three literals in each clause, the middle cluster has six incident tests, attaining the stated capacity bound. This is a count of tests attached to a cluster. The time to prepare or answer its queries requires an algorithm. [Occurrence theorem](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/networks/Coding/OccMore.lean)

On a \(g\times g\) grid each row has \(g\) points. Each point's encoding inserts a block of \(\lambda\) zero bits for its edge to itself. Thus a row goes from \(g(g^2-1)\lambda\) to \(g^3\lambda\) bits, with all \(g\lambda\) inserted bits fixed. The proof identifies the precise positions for both grid orientations. With \(g=2,\lambda=1\), 64 distinct six-bit payloads occupy 64 of the 256 possible eight-bit spellings for each row or column. [External grid proof](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/networks/Coding/Grid.lean)

## Counterexamples / Excluded Scope

The source distinguishes three assertions. An integer interaction can be a sum over shared bit strings of products of two factors. A step machine can evaluate the required factors with a bound on its number of steps and on the size of its states. Those steps can themselves be implemented on a specified Turing machine in polynomial time. The last conversion uses an exponent margin from \(\delta/2\) to \(\delta>0\). A value-preserving re-encoding alone supplies none of the implementation costs. The infimum over achievable exponents at arbitrarily large clique sizes also leaves attainment at the infimum open. [Factor definition](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/networks/Paper/SecNetworks_DefFactor.lean) · [Time conversion](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/networks/Paper/SecNetworks_Model.lean)

## Lean / Rust / Receipt Pointers

All eight Lean sources in the external network package's Paper directory and all eleven in Coding have full-file readings, original Git blob identifiers, credited revision and direct imports in the receipt. The local replay checks the two formula presentations and grid sizes. The general Lean result for free padding and its Rust finite controls are already bound on this DAG. The ETH machine theorem retains its external proof scope. Compiling the imported evaluator to the local binary tape and charging its state manipulation remain open. [Evidence](network_encodings.json) · [Lean padding calculation](../../lean/ComputationReview/EdgeReports.lean) · [Rust finite checks](../../rust/src/edge_reports.rs) · [External ETH obligation](cmp-029.md)
