# Epistemic observation contracts

Milestone m2 records the open obligation of the nf.epistemic family. The node is OWED with status OPEN_PROOF_OBLIGATION. No Lean module is built on this branch. The node sits on band B-INTAKE and takes the recovered-claim admission from OWE-3000. It stays off rungs R1 through R7.

A result that exists only on this branch was not on origin/main at b5b912bc70c2239dc96226c8404f0730475d2ff4.

| Node | Contract | Obligation |
| --- | --- | --- |
| OWE-7050 | nf.epistemic.nar_nf | narnf.boxed_law_two |

The yaml entry is id narnf.boxed_law_two, status upstream_theorem, ref 002_s_n, section sn.md. The declaration does not discharge the obligation. The upstream section is not evaluated on this branch.

Authority, CNF, EFNF, ENF, freshness, location, observer, ODNF, ONF, PVNF, replica, SNNF, and state do not pin an open obligation. Their receipt rows use node id none. EFNF and the observer contract have no proof_obligations key. The other eleven of those thirteen have an empty proof_obligations list.

src.observation.certified_does_not_authorize and src.observation.freshness_poset_not_declared are wording notes and are not nodes. The freshness note sits on the freshness files. The authorization note sits on every file in this milestone. Neither sentence is the boxed-law obligation.

The Rust check is code/rust/checks/checks_g03/tests/test_snf_retirement_m2.rs.