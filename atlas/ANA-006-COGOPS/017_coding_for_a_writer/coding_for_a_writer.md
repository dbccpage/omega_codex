# What must a correction desk transmit?

A registrar receives a correction from a desk that can see the originating file but cannot see the registrar's docket. Different dockets assign different meanings to the same file label. How much must cross the desk for the registrar to issue the right disposition on every case? With three docket types, closing one writing mandate can cut the minimum from two bits to one. The cheaper task can leave more records uncorrected. Consequently message cost alone cannot rank two institutions by their ability to correct records.

## Two interfaces on the same cases

Take a finite, nonempty list of cases. Each specifies a sender observation, a receiver prior, a proposed corrected value and a write mandate. The reference disposition is **hold** if the mandate is absent, and **write the proposed value** otherwise. Hold is a separate disposition even if writing would leave the stored value unchanged. The sender emits one deterministic fixed-width message from its observation alone. The receiver knows its prior, the agreed codebook and the disposition rule. Neither timing nor sender choice varies. Cost counts forward bits on the worst case. Computing the disposition does not itself execute a ledger transition.

Make one vertex per attained sender observation. Join two observations whenever two cases sharing a receiver prior require different dispositions. Include a loop when even their sender observations coincide. A loop makes a correct decoder impossible. Otherwise the least alphabet size is the chromatic number. Indeed, a common message on an edge makes the receiver return the same disposition for an incompatible pair. Conversely, given a proper coloring, the pair of receiver prior and color fixes one disposition on every occupied cell. This is the standard characteristic-graph construction. Here the question supplied to it is the institution's disposition. The transfer experiment applied it to recovering the underlying answer. [Functional compression through graph coloring](https://devavrat.mit.edu/wp-content/uploads/2017/10/Functional-compression-through-graph-coloring.pdf) · [Transfer experiment](../../../../../experiments/008_institutional_knowledge_transfer/audit/protocol/Bound.md)

## A desk with three dockets

Give the sender one of three labels A, B and C. The receiver sees one ordered docket AB, BC or CA. The two endpoints of a docket require values 0 and 1 in their displayed order. Each docket occurs twice, once per endpoint. The grant schedule is fixed and public before the message is designed. A granted docket contributes its endpoint edge. A closed docket requires hold for both endpoints and contributes no edge.

| Granted dockets | Least alphabet | Fixed forward bits | Cases eligible for a write |
|---:|---:|---:|---:|
| 0 | 1 | 0 | 0 of 6 |
| 1 | 2 | 1 | 2 of 6 |
| 2 | 2 | 1 | 4 of 6 |
| 3 | 3 | 2 | 6 of 6 |

For AB and BC, give A and C one label and B the other. Each granted docket decodes both values. Reopen CA and the same code fails precisely because A and C now need different labels on CA. Three labels suffice. With at most two sender observations a loop-free graph can never require a third label. Thus three sender observations are minimal for this one-to-two-bit change in a feasible deterministic fixed-width protocol.

## When cheaper communication means less

Compare a task that requests the disposition with one that always requests the proposed value. Closing CA removes an edge only for the first task. The underlying answers still require all three edges. There is a second boundary. Let the same sender label and receiver docket occur once with a grant and once without, while neither participant can observe the grant. Hold and write are now required on identical inputs. Enlarging the message cannot help. Collecting a grant receipt or making the mandate part of the receiver's prior changes the model.

There is also a price for *when* the code is agreed. Suppose exactly one docket will be granted. The registrar sees which, while the desk must use one code agreed before that choice. Its single code must separate A from B in the AB-granted schedule, B from C in the BC-granted schedule, and C from A in the CA-granted schedule. It therefore needs three labels even though every realized schedule has a one-bit code of its own. Giving the grant schedule to the desk before code selection saves one worst-case forward bit on these terms. This comparison varies access to the schedule while keeping the number of granted cases fixed.

## How much context must the registrar send back?

For a general family of two-endpoint dockets there is an exact tradeoff. Each granted docket is an edge of a finite loop-free graph G on file labels. Its endpoints need distinct values on that docket. Closed dockets require hold. The registrar knows the docket and mandate before communication. It sends one of m public context labels to the desk. The desk sees its own file label and this feedback, then replies from a fixed alphabet of size k ≥ 2. Each party knows the agreed tables. The feedback cannot depend on the unknown endpoint. The task is feasible **exactly when the chromatic number of the granted graph is at most k to the power m**.

For necessity, record at each vertex its vector of m possible desk replies. Endpoints of a granted edge must differ in the coordinate sent by the registrar on that edge. These vectors properly color the graph with at most kᵐ colors. Conversely encode a proper vertex coloring using m base-k digits. For each granted docket agree on a coordinate in which its endpoints differ. The registrar sends that coordinate and the desk returns its digit, so the registrar can recover its required value. On a closed docket the registrar ignores the reply. The construction works on a public catalog including all potentially granted edges if the realized grant schedule changes after the code is fixed.

For binary replies the graph-cover identity is the biparticity result of Harary, Hsu and Miller. The institutional contribution is to identify what the cover counts in a grant-dependent protocol and to charge separately for choosing a coordinate and sending its value. [The Biparticity of a Graph](https://sites.miamioh.edu/millerz/files/2022/01/The-Biparticity-of-a-Graph.pdf)

For all pairwise dockets on five file labels, unassisted transfer needs five messages. With a binary forward alphabet, two context labels distinguish at most four vertex vectors. Three labels suffice, using five distinct three-bit vertex codes. These three feedback choices cost two fixed feedback bits and the forward reply costs one bit; the total equals the three bits of the unassisted fixed-width solution. The gain concerns the direction in which information must travel. For the triangle, two feedback choices and one forward bit suffice. A three-endpoint docket requiring three distinct values defeats binary replies even with an arbitrarily large feedback alphabet: its single selected coordinate would have to separate all three endpoints. The equivalence above uses the two-endpoint contract essentially.

The comparison extends Institutional Darkening's separation between recognition and permission. The computation enumerates encoders and tests the decoder cells directly for all eight grant schedules, including the invisible-grant counterexample. A field evaluation would need to establish which docket and mandate the actual receiver can read and whether the indicated write takes place. [Institutional Darkening](../../../../../experiments/007_institutional_darkening/paper.md) · [Finite checks](../../../../code/rust/cognitive_warfare/tests/institutional_interfaces.rs)
