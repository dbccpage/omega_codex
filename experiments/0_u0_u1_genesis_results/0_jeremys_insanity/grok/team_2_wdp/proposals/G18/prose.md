# G18 — kill the identification of the two 151 counts

AuthorityEffect: None. This is a kill. The two censuses stay as written. Nothing here equates them, merges them, or treats either "0 Remaining" sentence as the closure of the live folder.

Two records use the numeral 151. They do not store the same labels.

The archive census is `atlas/archive/001_witnessed_difference_programme/docs/04_roadmap_and_gaps/WDP_DERIVATION_DAG.md`. Line 11 describes 68 core nodes plus 83 upstream nodes. Line 23 stores the core total as 68, with 50 `PROVED_LEAN`, 18 `DEFINITION`, and 0 Remaining. Line 36 stores a 151-node reading: 114 `PROVED_LEAN`, 33 `DEFINITION`, 2 `ADMITTED_PRIMITIVE`, 2 `SOURCE_RECORD`, and 0 Remaining. The master-package string on that note is `atlas/finite_obstruction_calculus/witnessed_difference_programme`.

The live folder census is `dag/derivations/06_wdp/README.md`. Line 6 and line 51 store 151 primary claims in that folder as 63 `DERIVED` and 88 `OWED`. The same sentence stores a status breakdown that includes 40 `OPEN_PROOF_OBLIGATION`. That breakdown sums to 151, and the bucket pair 63 and 88 also sums to 151. Neither presentation is the archive tuple \((114, 33, 2, 2)\) with remaining 0.

The parties can check that both totals are 151 and that the stored labels differ. Python is to keep both labels and assert that they are different records. Lean is not to equate them. A shared total is not an identity of records.

The kill does not support a new discharge, a new open-obligation proof, or an edit to either census. It does not say that "0 Remaining" closes `GEN-WDP-O01` through `O05`. It does not say that the live 88 `OWED` rows are the archive's upstream 83. Those are further identifications, and this packet does not make them. Membership of node identifiers was not compared. The obstruction is the pair of labels already printed.
