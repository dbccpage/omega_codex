# Twenty targets

Use the [spine](000_mathematical_spine.md) and [obstructions](002_obstructions.md) definitions. Dependencies are required inputs for these particular deliverables. A negative result with a checked witness counts.

|ID|Target|Dependencies|Precise mathematical question|Required evidence|
|---|---|---|---|---|
|T01|Joint repair|None|For finite A and r, can one add generators preserving both N and B to realize r, with an explicit search bound avoiding a general arithmetic oracle?|Prove a finite bound on representatives per capped pattern and test W,U,V|
|T02|Faithful tables|None|Which kernels of lawful tables on U₂ and U₃ can be realized by a single EK table at either of the first two possible ambient sizes?|Classify at minimal capacity and one larger level with witnesses and exhaustive exclusions|
|T03|Source contexts|None|For the five AIR paths, which single added component operations expose a difference invisible to display?|Derive source and IR transition tables for parent, component count and last component, including empty path. Check all pairs|
|T04|Smallest extension|T01|For J of size three, A⊆{0,1}³ and r∈{0,1,2}³, what maximum finite number of new joint-safe generators is necessary?|Exhaustive minimum per reachable case with lower-bound certificates|
|T05|Protected refusals|T01|How must the joint cap change when every term must avoid each target in a supplied finite F?|Prove simultaneous decision and exhibit separate feasibility without joint feasibility or prove implication|
|T06|Translation of tests|T03|Which indicator weights on the five paths are denoted by Boolean combinations of the three source observations and display equality to realized values?|Enumerate denotations and compare to unions of source fibers|
|T07|Contextual repair|T05,T06|For the five-path indicator language, which allowed additions preserve the kernels after pullback along parent while avoiding F?|Derive a finite algorithm and classify singleton forbidden indicators|
|T08|EK spectrum|T02|For U₂ and U₃ does failure at both tested sizes imply impossibility at all larger sizes?|A bound by compression of extra levels or first delayed witness|
|T09|Partial composition|T02|For Q₃ at M=6 what maximum number of EK triples on old levels can survive?|Optimize over all 16 ranks and lawful tails with an upper certificate|
|T10|Tail uniqueness|T09|Among maximizers, which tails are distinguishable by one nested evaluation of old entries?|Exact equivalence classes and distinguishing triples|
|T11|Stable truncation|T08|Which realizable small kernels have a compatible pair of EK realizations at successive ambient sizes without unit?|Prove a restriction criterion, check first two viable sizes|
|T12|Symmetric selection|T02|For the minimal EK realizations in T02, when can a rank assignment commute with interval reflection?|Stabilizer criterion and orbit table for n=2,3|
|T13|Unit enumeration|T11|Can restriction of an upper unit EK table be described by a smaller table with a marked boundary, retaining exactly its possible extensions?|Bidirectional recurrence reproducing upper counts 1,1,2,9,76 with independently checked next value|
|T14|Arrow actions|T12|For the reflection cases, which functorial mod-two arrow assignments with natural naming are equivalent to the sum action?|Solve phase equations including empty Hom inputs, list gauge orbits|
|T15|Pointing|T14|After allowing all T14 actions, what replaces the Q08 flip counts for K-first models?|Compute pointed stabilizers and prove corrected orbit counts|
|T16|Scoped wiring|T03|For a source term representing two Boolean parity atoms with one private port each, which path operations preserve the difference between sharing and renaming?|Define a scoped toy source and IR, prove substitution or provide a capture witness|
|T17|Multiplicity|T16|For up to three distinct-argument parity atoms with four public and at most three private bits, which nonisomorphic wirings have equal count tables?|Enumerate up to private renaming, produce a minimal collision|
|T18|Reopening|T17|For each collision, what least number of private ports must be exposed to separate profiles under every private alignment?|Minimax table with witnesses or proof no alignment-independent experiment exists|
|T19|Cost of faithful repair|T04,T07,T18|For three-coordinate restrictions of the wiring profiles, can a minimum joint-safe repair be implemented with the same number of source tests using only the permitted openings?|Compare two finite optima per fixture, count new test generators and report infeasibility|
|T20|Bridge criterion|T10,T15,T19|Can each finite repaired observation algebra embed in a pointed chain model from T10 and T15 preserving and reflecting equality, designated nested uses and identity?|Specify sorts and mappings, decide finite instances by constraints and isolate a smallest inconsistent subset on failure|

```mermaid
graph LR
T01 --> T04 & T05
T02 --> T08 & T09 & T12
T03 --> T06 & T16
T05 --> T07
T06 --> T07
T08 --> T11
T09 --> T10
T11 --> T13
T12 --> T14
T14 --> T15
T16 --> T17
T17 --> T18
T04 --> T19
T07 --> T19
T18 --> T19
T10 --> T20
T15 --> T20
T19 --> T20
```

Start **T01, T02, T03** independently. T01 turns a support theorem into a joint decision. T02 may rule out whole composition policies. T03 is the shortest source check and starts the longest unit-duration path T03 → T16 → T17 → T18 → T19 → T20. T13 ends separately. T20 compares supplied models only. No successful embedding could supply a carrier from One.
