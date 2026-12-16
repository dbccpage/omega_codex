# CAND-02 · Archive custody and access

Queued for the second institutional-model promotion. `archive_three_way_separation` compares the internal desk, an aligned cumulative Cut-1 archive and a coarsened public archive. With the correct key and access to the intake row, both Boolean targets remain recoverable across all three cuts (IDA-A01).

The submitted Rust fixtures distinguish a missing row, broken key correspondence, denied access with zero debit and an integrity conflict (IDA-A02). These witnesses leave interactions between simultaneous faults open. `protected_root_catches_coherent_store_forgery` uses an independently supplied root and an injective three-band digest. Equality with that root constrains the row to the designated band (IDA-A03). External truth of the designated root is a supplied term.

The archive/root arguments disclose the band in this model. Multiple writers, deletion, reindexing, key rotation and external key management remain open. [Submitted institutional Lean source](../../../../../experiments/007_institutional_darkening/receipts/promotion/submitted_sources.zip)
