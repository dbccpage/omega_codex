# Deficiency LP and bounded loss

Side branch for the half-L1 loss gap, the erasure and garbling numerals, the prior-weight bound, and the composition and support numerals. The checked statements live in `CognitiveWarfare.DeficiencyLp` with an empty import closure. The fibre criterion stays at DER-117. Bell checks stay at DER-200. The query budget stays at DER-152. Report-only acceptance stays at DER-153.

- DER-10545 records the half-L1 gap and the attaining event.
- DER-10546 records the erasure kernels, the garbling rows, and the reverse channel.
- DER-10547 records the prior-weight bound and the uniform half.
- DER-10548 records the composition budget, the slacks, and the support numerals.
- OWE-8026 keeps pivot search order and named error enumerations unformalized.

No new axiom is declared. The Rust check is `code/rust/tests/cw_deficiency_lp.rs`.
