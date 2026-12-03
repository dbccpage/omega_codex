# Which inversions can a threshold report see?

AuthorityEffect None

## Statement

Write one bit for each value: 1 if the value reaches the cut, 0 otherwise. At cuts 1 and 3, the two pairs (2,1) and (1,1) give identical reports, respectively (1,1) and (0,0) for both pairs. Only the first original pair is out of order. Reading at cut 2 separates them. This is a computation instance of Jeremy H. Carroll’s question about which predictions factor through a retained report. [Carroll’s paper and its computation connections](projection_obstruction.md)

For a finite alphabet of size \(q\), a *fixed* list of cuts detects the order of every pair exactly if and only if it contains each cut from 1 through \(q-1\). The minimum list length is \(\max(q-1,0)\). A different question has a different answer. To certify that a comparator network sorts **every** natural input, it suffices to prove that it sorts **every** Boolean input. The cut that explains a failure can depend on the failed input. [Local proof](../../lean/ComputationReview/SortingThresholds.lean) · [Omega Codex’s zero-one theorem](../../../../fm/lean/math/Computation/SortingNetworkObstructions.lean)

## Holds On (Terms)

The pair task uses the ordered alphabet \(\{0,\ldots,q-1\}\), includes every pair, and permits only lists of fixed natural threshold tests. Cost is the number of listed cuts. The answer asks whether the left value is at most the right one. The network task uses a fixed list of compare-exchanges: one output takes the minimum and the other takes the maximum. The designated output wires must be ordered. A finite exhaustive input checker must vary **every wire the network can read** and cover every output being judged. Neither task derives its supplied order or its test operations from U0.

## Discharges / Extends

For \(T_h(x)=[h\leq x]\), a projected pair passes if \(h\leq a\Rightarrow h\leq b\). An ordered pair passes every cut. If \(a>b\), cut \(a\) detects it. Conversely, the pair \((j+1,j)\) fails at exactly cut \(j+1\), so every one of the claimed cuts is necessary. Listing them once attains the lower bound, including the empty list for alphabets of size zero or one. This is a bound within the stated class of questions and readouts.

In the network, every threshold commutes with both minimum and maximum. If a natural output has a descent, a threshold between those two values produces a Boolean input whose output still has a descent. Conversely, embedding bits as naturals transports Boolean failures back. A fixed report on one execution can therefore hide information even when the full Boolean test space suffices to certify the network.

## Counterexamples / Excluded Scope

* **Untested wire.** Use gates (0,3), (0,1), (1,2) and judge wires 0,1,2. Testing the eight three-bit prefixes with wire 3 set to zero passes. Among all sixteen four-bit inputs exactly one fails, (1,1,0,1). Its output is (1,0,1,1). Fixing the scratch wire changed the allowed inputs.
* **Size.** With four wires, no scratch and an ordered pair of endpoints \(i<j\) for each comparator, the minimum number of comparators is five. Exhaustion gives 0 sorting lists at each length 0–4 and 12 at length 5. This cost counts gates. The threshold theorem counts cuts.
* **Orientation and reflection.** The Omega proof that (i,i+1) is necessary assumes oriented comparators and \(i+1<n\). Its reflection proof also bounds the network’s endpoints by \(n\). The source supplies separate counterexamples when these terms are dropped. The zero-one theorem itself needs neither restriction. These results concern ordered compare-exchanges. They supply no complexity separation or physical interpretation.

## Lean / Rust / Receipt Pointers

Omega Codex’s **DER-211** reconstructs PFP challenge C057 at revision `8050c66900899771766f33e8f5fdd200b7dd9120`. The challenge credits Knuth, *The Art of Computer Programming*, vol. 3, §5.3.4 for the zero-one principle. The 615-line Omega source covers the adjacent-comparator obstruction (lines 131–215), reflection (223–329), test coverage (337–421), the four-wire minimum (424–476), threshold commutation and the zero-one proof (482–569), and controls (572–615). Its pinned Lean 4.33 receipt checks 48 declarations. Its archived two-test mutation run used Python to exercise Lean. The fresh local Rust tests below are separate. [Guide and source record](sorting_thresholds.json)

The six local Lean declarations characterize which thresholds detect adjacent inversions, exactly which lists are complete, a sharp length bound and its attaining list, and the omitted-cut example. The receipt lists each declaration’s axiom dependencies. Rust enumerates every threshold subset through alphabet size eight, all 9,331 oriented four-wire networks of lengths zero through five, all four-symbol inputs of the stated five-gate sorter, and all Boolean inputs of the scratch counterexample. [Lean](../../lean/ComputationReview/SortingThresholds.lean) · [Rust](../../rust/src/sorting_thresholds.rs) · [Replay](../../code/claims/sorting_thresholds.py)

The three routes are [Boolean coupling](cmp-006.md), [completion and erasure](cmp-009.md), and [cost and encoding](cmp-013.md). Open work includes which comparison primitive a reconstruction from U0 can supply and what changes if the family of tests may adapt to observed values.
