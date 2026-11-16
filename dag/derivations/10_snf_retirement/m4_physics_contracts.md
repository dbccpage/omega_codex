# Physics substrate contracts

Milestone m4 reads the nf.physics contract triples, including the CDT, Regge, fermion-sign, and constraint contracts. No yaml in this family has a proof_obligations key, and no yaml line names an obligation. This milestone adds no node and no ledger row. No Lean module is built on this branch. Spine band B-PHYS gains no assignment from this milestone. The id block OWE-7200 through OWE-7299 was empty before this milestone and stays empty. No result on this branch states a physics-contract obligation, so no ledger row carries the earlier branch sentence. The comparison base is b5b912bc70c2239dc96226c8404f0730475d2ff4.

The three wording notes stay off the node list. src.physics.bqnf_fsign_wiki_formal_statement is a wording note and is not a node. It sits on the nf.physics.bqnf_fsign files. src.physics.bqnf_regge_wiki_nonclaim is a wording note and is not a node. It sits on the nf.physics.bqnf_regge files. src.physics.lorentzian_cdt_wiki_nonclaim is a wording note and is not a node. It sits on the nf.physics.lorentzian_cdt files. The yaml family field of nf.physics.bqnf_fsign is representation. That field is not an obligation.

Markdown pages in this family describe a checker against declared witness obligations. That sentence is not a proof_obligations entry, so it does not allocate an id.

DER-47, DER-55, DER-155, DER-192, and TFQ-0546 are neighbours. None of these receipt rows names them. A contract file that does not declare a proof obligation is receipted as none.

| Contract | Short name | Node |
| --- | --- | --- |
| nf.physics.bianchi_regge | RBNF | none |
| nf.physics.bqnf_fsign | BQNF-FSIGN | none |
| nf.physics.bqnf_regge | BQNF-REGGE | none |
| nf.physics.cdt_fermion_sign | CDT-FSIGN-NF | none |
| nf.physics.cdt_kd_doubling | CDT-KD-DOUBLING-NF | none |
| nf.physics.cdt_matter_coupling | CDT-MATTER-NF | none |
| nf.physics.cdt_overlap_fermions | CDT-OVERLAP-NF | none |
| nf.physics.cdt_spectral_dimension | CDT-SPEC-NF | none |
| nf.physics.cdt_susy_witten | CDT-SUSY-WITTEN-NF | none |
| nf.physics.cdt_topological_charge | CDT-TOPO-CHARGE-NF | none |
| nf.physics.cdt_wick_mc | CDT-WMC-NF | none |
| nf.physics.cdt_zolotarev_overlap | CDT-ZOLOTAREV-NF | none |
| nf.physics.dfnf | DFNF | none |
| nf.physics.l1_constraint_closure | L1CCNF | none |
| nf.physics.lorentzian_cdt | LCNF | none |
| nf.physics.pachner_lp_scaling | L1PSNF | none |
| nf.physics.pwnf | PWNF | none |
| nf.physics.rcnf | RCNF | none |
| nf.physics.rpcnf | RPCNF | none |
| nf.physics.schlafli_nf | SIDNF | none |
| nf.physics.wdwnf | WDWNF | none |

The Rust check is code/rust/checks/checks_g03/tests/test_snf_retirement_m4.rs.
