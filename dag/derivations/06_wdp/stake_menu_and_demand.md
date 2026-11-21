# Stake readings, engine cost and demand transport

DER-16039 addresses OWE-23, OWE-25 and OWE-39. The source is the second stake menu at `19L57G1@217130a61a1c591d42f746f7508ffa27b6f7b03b`, especially `research/second_stake/rules.py` and the second-engine G-3 and G-6 questions. The terms are the existing finite `RungRegime`, its well-formed contexts, the isomorphisms of DER-106, and the engine declarations counted in DER-74.

| Rule | When the test holds | Otherwise |
| --- | --- | --- |
| E2, both profiles empty | Same | Apart |
| E5, equally large profiles | Same | Apart |
| E6, one orbit and equally large profiles | Same | Free |
| E7, exactly one empty profile | Apart | Free |
| E9, exactly one class | Same | Apart |

**OWE-23.** A profile lists the well-formed contexts in which the datum is marked. The induced bijection on profile members preserves its cardinality. Together with class-count and orbit invariance this proves `reading_carried rule` for every menu rule, including all five in the table. The two reading predicates test for Apart and Same. The orbit-sensitive case is a proposition, so the proof does not require a global decision procedure for orbit membership.

**OWE-25.** The refined list appends the actual function from observations to verdicts to the rule's observable list. Evaluating the two functions on the same empty-profile cell distinguishes E3 from E4 and E2 from E7. For the task of declaring an engine among the 144 members of `allEngines`, the cost is the old structural count plus one label-map capability. `refined_minimum` gives both a witness at seven and a lower bound of seven for every member.

**OWE-39.** Demand inspects increasing pairs. A stake constant on those pairs transports demand in both directions. The stake assigning Apart when `i < j` and Free otherwise meets this condition and violates uniformity on distinct ordered pairs. Thus the implication from transport for every isomorphism to full uniformity is false.

[Lean statements](../../../lean4/WitnessedDifference/StakeMenuTransport.lean) · [Lean receipt](evidence/lean_receipts/stake_menu_transport_verification.json) · [Rust controls](../../../code/rust/src/checks/checks_g07/src/bin/check_obligation_models.rs)
