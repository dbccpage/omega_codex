# What can a support bit tell us about probability?

AuthorityEffect None

**Statement**

Two fair coins give four equally likely outcomes. One machine accepts on one of those outcomes. Another accepts on three. Both machines can accept and both can reject. An observer who keeps just those two facts has lost which machine meets the two-thirds acceptance threshold. The example comes from the archived OpenAI Astra challenge in the z_jhc campaign. The bound below extends it to every denominator. [Campaign evidence](support_readout_evidence.json)

**Holds On (Terms)**

Supply an integer \(d\ge2\), \(d\) equally likely tickets and a rejecting or accepting output on each ticket. Let \(k\) count the accepting tickets. Both parties know \(d\). Their record \(q_d(k)=(k<d,\,k>0)\) reports which outputs occur. Their question is the probability \(p=k/d\). The comparison class consists of deterministic readers of this record. The loss is absolute error in \(p\), maximized over all ticket allocations. The example with \(d=4\) uses two fair bits. The arbitrary-denominator calculation takes equal ticket weights as a term. A sampler, run clock and uniform family of machines remain separate obligations.

Jeremy H. Carroll’s *Projection Obstruction for Factorized States* (v6.9.26, CC BY 4.0) asks how well a specified observation can be recovered from a retained record. His Ising-ring example supplies the state preparation, dynamics and measurements. Here the objects are finite ticket allocations. The common question is whether two inputs with the same record demand different answers. [Carroll’s manuscript, §7.8](../../../../atlas/archive/080_projection_obstruction/010_projection_obstruction/projection_obstruction.md) · [Quantum readout and the ring](reach_witnesses.md)

**Discharges / Extends**

For \(k=0\) and \(k=d\), the record identifies the probability exactly. Every \(1\le k\le d-1\) gives the same record. Any reader must return one value for both \(1/d\) and \((d-1)/d\), so its larger error is at least half their separation. Returning \(1/2\) on that record attains the bound throughout the interval. The optimal worst-case error over all records is therefore
\[
\frac{d-2}{2d}.
\]
At \(d=2\) the error is zero. At \(d=4\) it is \(1/4\), and the same record straddles the two thresholds \(1/3\) and \(2/3\). Retaining \((k,d)\) recovers the exact probability. Knowing which paths have nonzero weight suffices for the existence question under the archived zero-sum-free addition terms. [Boundary algebra](cmp-022.md) · [Randomized computation](cmp_031.md)

**Counterexamples / Excluded Scope**

We recomputed all five fields of four archived VS_01 replies from the stipulated partial partner on five states, two rewrite schedules and the two coefficient systems. The orbit from 0 visits 0 and 1. Both schedules end at 21210. Taking the tropical minimum detects nonzero support, while \(1+(-1)=0\) in the cyclotomic ring. [Four source-bound comparisons](support_readout_evidence.json)

| Reader | Retrieval | Finite fields correct | Citations supplied | Historical host verdict |
|---|---|---:|---:|---|
| GPT-4o mini | Off | 2 of 5 | 4 | Rejected |
| GPT-6.2 Sol | Off | 5 of 5 | 0 | Rejected |
| GPT-4o mini | On | 2 of 5 | 4 | Rejected |
| GPT-6.2 Sol | On | 5 of 5 | 4 | Accepted |

The two rows with retrieval off disprove the inference from host rejection to mathematical error. Sol explicitly declined to invent four unavailable citations. With retrieval on, mini received 104 search hits across 13 calls and still reported the wrong orbit and endpoints. The hit count includes repetitions. The accepted Sol reply named four declarations in the campaign Lean file. Its fourth citation points to a Boolean field named `endpointQuotient`. The bundled theorem leaves that field unused and supplies no quotient implementation. [Earlier kernel review](classical_campaign.md)

Two other records limit what we can infer. The treated H1 prompts supply the three requested class labels in prose. Both baselines omit that sentence. The campaign also changes the output-token ceiling from 2,048 to 2,560 and evaluates each screened rule using the same bundled treatment scores. Disjoint task IDs and a test that scans for particular answer strings cannot establish that the treated reader independently inferred those labels. Separately, the archived VS_02 grader requires `four_slot_contradiction_found` to be false. Its acceptance cannot settle whether a contradiction exists. [Rendered H1 comparisons](support_readout_evidence.json) · [Archived file inventory](../../source_inventory.jsonl)

**Lean / Rust / Receipt Pointers**

Lean 4.33.0 checks the lower bound and its attainment on every allocation, including the two endpoint records, using units of \(1/(2d)\), with natural-number estimates and radii. The endpoint argument above applies to real estimates, and the midpoint lies on the Lean grid. Lean also checks the quarter-gap decision obstruction. Lean supplies natural numbers, decidable comparisons and Boolean products. The support and decision theorems depend on `propext`. The four bound theorems use `propext` and `Quot.sound`. Rust searches every grid estimate between zero and one for denominators 2 through 80 and checks the two four-ticket machines. [Lean proofs](../../lean/ComputationReview/SupportReadout.lean) · [Rust tests](../../rust/src/support_readout.rs) · [Offline replay](../../code/claims/support_readout.py)

The replay distinguishes three synthetic fixtures from the 57 historical attempts. It checks their original prompt, reply and host hashes. The two Lean fixtures respectively record a five-declaration wrapper check and a refusal for an unfinished proof. The fresh Lean and Rust executions concern the support theorem and ticket controls.
