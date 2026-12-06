# G35 — five stored fields, standing unset

AuthorityEffect: None. This packet does not supersede a DAG row.

The parties share one stored record with five fields and one separate standing bit. The five fields are report `R`, jurisdiction `J`, permission `Perm`, procedure `Proc`, and appeal `Appeal`. Each field holds a Bool the parties wrote. The standing bit is stored `false`. Possession means the five fields are present in the record the parties hold. The parties can check that all five fields are readable and that the standing bit is still `false`.

Storing the record does not set standing. A receipt, a typed decision, and a source hash do not create recognized standing, appeal, or physical truth. `GEN-WDP-O05` stays open: `atlas/archive/001_witnessed_difference_programme/docs/04_roadmap_and_gaps/genesis_bridge_register.md:91`.

This check does not support institutional standing, an appeal right, or a CODA, Prime, DDC, or PFP execution mandate. The executor slot is not one of the five fields, and this packet does not fill it. It does not support reading `receipt_verification_independent_of_jurisdiction` as a hash-invariance law. The neighboring witness at `fm/lean/WitnessedDifference/WdpBatch6.lean:450-473` is two constant-true verifiers whose jurisdiction and appeal bits differ. It has no digest and no jurisdiction argument. This packet does not restate that witness as a cryptographic `Verify(R, J1) = Verify(R, J2)`.

These five names are the authority packet in `documentation/grok_passes/grok_passes_5_plus_results.md:17` and `:37`. They are not the five-ingredient exhibit of two admitted data, one binary form, an instance, and an irreflexivity law at `atlas/archive/001_witnessed_difference_programme/docs/04_roadmap_and_gaps/genesis_to_wdp_derivation_programme.md:35-36`. They are not item cost, glyph tally, carrier cardinality, demand, and homological degree.
