# Does agreement at every finite stage give you a world?

Give a partner a whole number m. They keep only its remainder modulo 2, 4, 8, 16, and so on. Now reverse the game. At each stage, show a number whose triple has remainder 1 at that stage. The first six readings are **1, 3, 3, 11, 11, 43**.

Cover the sixth reading. The number 11 accounts for all five visible readings. Uncover it. The number 43 accounts for all six. This works for **any finite prefix**: the last entry reproduces every earlier one when reduced to the smaller modulus. Does one ordinary integer produce the entire thread?

If it did, then every power of two would divide 3m−1. The only integer divisible by all those powers is zero, and 3m=1 has no integer solution. Lean proves both claims: every finite prefix has an ordinary representative, and the whole compatible thread has none. The source type here is explicitly the integers. The thread *is* an element of the supplied inverse limit. A different source type changes the realization question. Each of the three cited results uses `propext` and `Quot.sound`. [Compiler receipt](../../../../dag/derivations/08_finite_to_continuum/evidence/lean_receipts/ftc_dyadic_dual_threads_verification.json). [Dyadic thread proof](../../../../fm/lean/Math/FiniteToContinuum/DyadicDualThreads.lean)

| Terms supplied | What follows |
|---|---|
| Finite readings and restrictions between levels | You can check that later readings agree with earlier ones. |
| A specified source X and a map from each x to a thread | You can ask whether any x accounts for a given thread. Onto-ness is an additional proposition. |
| Ways to generate histories or compare nearby states | You can ask whether a thread is actually reachable, whether the readings converge, and in which topology. |

The archived `coherent_process_limits` distinguishes compatible prefixes from the orbits of a particular finite controller. The `endogenous_continuum` project supplies an interval move graph, contraction rules and dual bounds for allowed paths. A finite check at every level, a compatible thread, a point in a specified carrier and a realized run each answer a different question. Archive registers (`primitives__omega_codex_eschaton__research_readings__s6_4.json`, historical path, not in current tree)

### What Penrose’s crossover proposal supplies

**Meissner and Penrose (2025).** Their proposal joins the future conformal boundary of one aeon to the next aeon’s stretched big bang. They retain conformal geometry and propose a gravitational-wave-dominated epoch and a mass-energy relation across the crossover. There is physical and mathematical structure to test. Their argument for a scale-free limit invokes the behavior of physical fields. The absence of a spectator is not its mathematical premise. [Primary paper, §§ I, III, VI](https://arxiv.org/html/2503.24263v1). The repository reading copy is no longer in the tree.

**Stevens and Markwell (2023).** In the setup they analyze, imposing the scalar-curvature prescription gives a second-order hyperbolic equation for the conformal factor. Two pieces of initial data on the crossover surface still enter. They compare different prescriptions and exhibit a class of radiation-fluid solutions with a further relation among parameters. These are specific places to ask how the data are fixed. [Primary paper, Eq. (4) and §§ 6–7](https://arxiv.org/pdf/2212.06914). The repository reading copy is no longer in the tree.

**Tod (2015).** In §4, Tod proposes choosing boundary data by prescribing scalar curvature on the crossover surface. For a compact surface he discusses minimizing the three-dimensional Yamabe functional and the remaining multiplicative freedom. He flags difficulty with a noncompact surface. This boundary prescription is distinct from the four-dimensional evolution equation. [Primary paper, §4](https://arxiv.org/pdf/1309.7248). The repository PDF is no longer in the tree.

### Three questions your proposal can press

Write **P** for the class of candidate crossover presentations and **q : P → Q** for an explicitly specified map that forgets scale. The continuum types and maps below are **questions for a future model**.

1. **Which reports survive?** For a named observable R : P → A, does q(p)=q(p′) imply R(p)=R(p′)? A pair with the same q and unequal R defeats any decoder on that class. The finite cone example supplies exactly this test for a squared interval after dilation.
2. **What fixes a representative?** For a boundary class b : Q and supplied initial data d : D(b), define the candidate solutions Sol(b,d). Can you produce a solution? Are any two solutions equivalent under an explicitly allowed change? Can two values of d give different predictions while preserving all reports shared at the boundary? Each question needs an equation, its domain, a comparison of solutions and the relevant boundary conditions.
3. **Who can compare what?** For parties u and v with related reports, specify W(u,v,p), the comparison they can perform on a presentation p. Define which receipts that comparison can yield. Can those receipts determine the proposed observable on q’s classes? Can the parties carry a comparison across the crossover, or can they only compare later consequences? A map on presentations alone does not enact the comparison.

```mermaid
flowchart LR
    F["Compatible finite readings"] --> T["Thread in the specified limit"]
    X["Specified source state"] -->|"readings"| T
    P["Crossover presentation p"] -->|"forget scale q"| Q["Boundary class b"]
    Q --> S["Candidate solutions Sol(b,d)"]
    D["Initial data d and field equations"] --> S
    W["Two parties and a performed comparison"] --> R["Receipt for a named report"]
```

**Your objection in a form that can fail a test:** name the physical quantity a crossover model says is recoverable, state what two parties can share, and seek two solutions with all those reports equal and the proposed quantity different. That would disprove recovery on those terms. Showing that no world can exist without witnessing is a further ontological claim. The finite theorems here establish neither that claim nor an inconsistency in CCC.

### Where to find the finite constructions

| Source and theorem | What to look for |
|---|---|
| [C4ReachableLifts](../../../../fm/lean/Math/FiniteToContinuum/C4ReachableLifts.lean) · `no_factor_through_settings` | The local eight-valued phase on the constructed local states has no decoder from settings alone. |
| [CharacterOrthogonality](../../../../fm/lean/Math/FiniteToContinuum/CharacterOrthogonality.lean) · `group_ring_cancellation_fails` | A group-ring example exhibits failure of a cancellation step needed for character orthogonality. |
| [CochainSymmetry](../../../../fm/lean/Math/FiniteToContinuum/CochainSymmetry.lean) · `noncommuting_map_breaks_cocycle` | A map violating the coboundary compatibility can destroy a cocycle. |
| [CyclotomicCharts](../../../../fm/lean/Math/FiniteToContinuum/CyclotomicCharts.lean) · `galois_readouts` | Transports predicates between the stated cyclotomic charts under the given inverse conditions. |
| [DyadicCharacterStabilization](../../../../fm/lean/Math/FiniteToContinuum/DyadicCharacterStabilization.lean) · `dyadic_normalized_stabilization` | Gives stabilization at sufficiently high levels under the stated scalar and frequency conditions. |
| [DyadicDualThreads](../../../../fm/lean/Math/FiniteToContinuum/DyadicDualThreads.lean) · `third_not_integer` | The compatible inverse-of-three readings have no single integer representative. |
| [DyadicTower](../../../../fm/lean/Math/FiniteToContinuum/DyadicTower.lean) · `exact_tower` | Constructs compatible primitive dyadic roots in the specified exact scalar domain. |
| [EnclosureAlgebra](../../../../fm/lean/Math/FiniteToContinuum/EnclosureAlgebra.lean) · `neville_wrong_power` | Records how choosing the wrong extrapolation power affects an exact arithmetic law. |
| [FiniteCyclicDuality](../../../../fm/lean/Math/FiniteToContinuum/FiniteCyclicDuality.lean) · `index2_injective` | Distinct in-range pairs of indices induce distinguishable characters under the given period conditions. |
| [OriginalStateCriteria](../../../../fm/lean/Math/FiniteToContinuum/OriginalStateCriteria.lean) · `integer_discrete_metric` | Compares completeness, continuity of readings and shrinking fibers on the integer source for a second metric. |
| [Owe10FiniteTerms](../../../../fm/lean/Math/FiniteToContinuum/Owe10FiniteTerms.lean) · `finite_prefixes_do_not_select_integer` | Expresses the finite-prefix / single-integer quantifier distinction directly. |
| [Owe10TowerSelection](../../../../fm/lean/Math/FiniteToContinuum/Owe10TowerSelection.lean) · `stable_coordinates_have_limit` | Coordinate stabilization with a given time per coordinate produces a compatible limit. |
| [ReachableDyadicGrowth](../../../../fm/lean/Math/FiniteToContinuum/ReachableDyadicGrowth.lean) · `competing_bond_at_order_four` | Two candidate restriction rules at order four differ, even when elementary coverage checks agree. |
| [RetainedSourceRepair](../../../../fm/lean/Math/FiniteToContinuum/RetainedSourceRepair.lean) · `inverse_three_excludes_integer_repair` | The inverse-of-three limit obstructs a repair within the integer source. |
| [SourceRealizationBoundary](../../../../fm/lean/Math/FiniteToContinuum/SourceRealizationBoundary.lean) · `arc_fails_to_isolate_union` | An arc isolating zero at a finite stage fails to isolate it on the union. |
