# QC-H1-03 receipts

Command: `./run_checks.sh` (Lean 4.35.0 toolchain pinned in the script; Python 3.12.3).
AuthorityEffect: None. QC-H1-03 stays OPEN.

Historical receipt for original packet commit `25a5fd02ba1744b327e9196dbe48c6c6add367ea`. The output and hashes below refer to that snapshot, not subsequent review edits to the README and Python checker. No new Lean run is claimed.

Summary: 29 Lean theorems; 13 depend on no axioms; 16 depend on
`[propext, Quot.sound]`; none depends on `Classical.choice` or `sorryAx`.
Python mirror: 122 exact-Fraction checks, PASS.

## Run output

```text
Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
Python 3.12.3
== forbidden-token scan (Lean sources) ==
clean
== hype-word scan (all staged text) ==
clean
== Lean kernel check (core/Init only, no imports in QcH103.lean) ==
QcH103.lean: OK
== axiom audit ==
'QcH103.no_decoder_of_collision' does not depend on any axioms
'QcH103.local_collision' does not depend on any axioms
'QcH103.parity_separates' does not depend on any axioms
'QcH103.twist_separates' does not depend on any axioms
'QcH103.no_local_decoder' does not depend on any axioms
'QcH103.no_threshold_decoder' does not depend on any axioms
'QcH103.twist_decoder_recovers' does not depend on any axioms
'QcH103.joint_decoder_recovers' does not depend on any axioms
'QcH103.twist_injective' does not depend on any axioms
'QcH103.total_eq' depends on axioms: [propext, Quot.sound]
'QcH103.marginalX_eq' depends on axioms: [propext, Quot.sound]
'QcH103.marginalY_eq' depends on axioms: [propext, Quot.sound]
'QcH103.marginals_constant' depends on axioms: [propext, Quot.sound]
'QcH103.xorFlip_eq' depends on axioms: [propext, Quot.sound]
'QcH103.bothFlip_excess' depends on axioms: [propext, Quot.sound]
'QcH103.covarianceNumerator_eq' depends on axioms: [propext, Quot.sound]
'QcH103.factorizes_iff' depends on axioms: [propext, Quot.sound]
'QcH103.admissible_iff' depends on axioms: [propext, Quot.sound]
'QcH103.independent_case' depends on axioms: [propext, Quot.sound]
'QcH103.correlated_case' depends on axioms: [propext, Quot.sound]
'QcH103.anticorrelated_case' depends on axioms: [propext, Quot.sound]
'QcH103.inadmissible_outside' depends on axioms: [propext, Quot.sound]
'QcH103.undercount_of_pos' depends on axioms: [propext, Quot.sound]
'QcH103.no_undercount_of_nonpos' depends on axioms: [propext, Quot.sound]
'QcH103.bothFlip_le_of_le' depends on axioms: [propext, Quot.sound]
'QcH103.marginal_collision' does not depend on any axioms
'QcH103.bothFlip_separates' does not depend on any axioms
'QcH103.no_marginal_decoder' does not depend on any axioms
'QcH103.joint_weights_decoder_recovers' does not depend on any axioms
== Python exact-Fraction mirror ==
{
  "admissible_t": [
    -1,
    0,
    1,
    2,
    3
  ],
  "both_flip_probability_t0": "1/16",
  "both_flip_probability_t2": "3/16",
  "checks_run": 122,
  "covariance_t2": "1/8",
  "evidence_class": "finite exhaustive exact-Fraction mirror",
  "marginal_flip_probability": "1/4",
  "node": "QC-H1-03",
  "status": "PASS",
  "xor_flip_probability_t0": "3/8",
  "xor_flip_probability_t2": "1/8"
}
```

## SHA-256 (files other than this receipt)

```text
32ffd28ef3c09cf81019ae25bad22812848081297209df2e1885bc75835c4b4f  QcH103.lean
c7e8afef337b86767580c66b03b01b91ae1dbf5874a0702018afef2f0f85639a  Audit.lean
c337a058709d03bca24087e2b940ae6753d029742918ceb7c8371b7dd4007af1  check_qc_h1_03.py
11ebc33044d13596a1256fbc1e8198f0ba55e8e06fe9a5750cc2ab5a370c9f60  run_checks.sh
fd1fc530cab19e8e1c08aefa962c4aab9baaaf42c0bb8afc8b5658923ddf309c  README.md
```
