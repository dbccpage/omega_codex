---
id: "DER-703"
code: "SPINE-R7-CHECKER-INPUTS-ARE-WORDS"
title: "The Checker's Inputs Are Words over Marks: Rule Systems, Certificates and Whole Inputs Encoded with One Separator, Decoded Back, and Checked from One Word"
stage: "08_spine"
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "Computation.ReachCertificate"
lean_file: "../../../fm/lean/Math/Computation/ReachCertificate.lean"
receipt: "dag/derivations/08_spine/evidence/lean_receipts/computation_reach_certificate_verification.json"
parents:
  - "OWE-01"
  - "DER-702"
children:
  - "IMG-10"
rust_checks:
  - "code/rust/checks/checks_g02/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g08/tests/test_check_reach_certificate.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-703: The Checker's Inputs Are Words over Marks

Spine rung 7. The checker of DER-702 takes a rule system, two words and a certificate. This
node writes all four as one word over the same marks the rules rewrite, so the checker reads
the Codex's own syntax and nothing else.

## §1. Mathematical Statement

**Claim label: DERIVED.** Layer: operational specification.

1. Encoding: shift every mark up by one (`shift`), so `0` is free; a list of words is each
   shifted word followed by `0` (`encodeWords`). `readWord` reads up to the next `0`
   (`readWord_shift`), and decoding returns the list (`decode_encodeWords`, through
   `decodeWordsFuel_encode` and `length_encodeWords_cons`).
2. A rule system is the word list `l1, r1, l2, r2, ...` (`wordsToRules_rulesToWords`,
   `decode_encodeRules`). A certificate is the word list of its moves, each `[i, k]`
   (`wordsToCert_certToWords`, `decode_encodeCert`).
3. The whole input `(RL, s, t, c)` is one word, `encodeInput`, the encoded list of four
   words. `checkWord` reads one word. On encoded inputs it agrees with `check`
   (`checkWord_encodeInput`), so it is sound (`checkWord_sound`) and complete
   (`checkWord_complete`) there.
4. Fixtures: the swap input of DER-702 is the word
   `3 4 1 4 3 1 0 2 3 3 0 3 3 2 0 2 2 1 2 3 1 0` (`swap_input_word`) and `checkWord`
   accepts it (`swap_input_word_accepted`). The word `5 0` is not an encoded input and is
   refused (`malformed_input_refused`).

## §2. Lean Correspondence

Module `Computation.ReachCertificate`, receipt
`dag/derivations/08_spine/evidence/lean_receipts/computation_reach_certificate_verification.json`. This node's 14 theorems:
`readWord_shift`, `length_encodeWords_cons`, `decodeWordsFuel_encode`,
`decode_encodeWords`, `wordsToRules_rulesToWords`, `decode_encodeRules`,
`wordsToCert_certToWords`, `decode_encodeCert`, `checkWord_encodeInput`, `checkWord_sound`,
`checkWord_complete`, `swap_input_word` (no axioms), `swap_input_word_accepted`,
`malformed_input_refused`. Axioms: `propext`, `Quot.sound` at most.

## §3. Executable checks

`code/rust/math/information_theory/own_language.rs`: Lean's marks are `Nat`, the Rust marks are `u32`, so the
Rust encoders are checked. A mark above `u32::MAX - 1` in a word, or above `u32::MAX - 2` in a
rule or move (those are shifted twice in the whole input), is refused with an error instead of
wrapping into the separator; within those bounds every value round-trips, tested at the bounds
in debug and release. Round trips of words, rule systems and certificates;
the swap input word is the same word as in Lean; every certificate accepted in the census of
DER-702 is also accepted through `check_word` on its encoded input.

## §4. Admissions and limits

Admissions: Lean 4.33 core (S0); marks are `Nat`. Not here: the checker written as a rule
system of the Codex (so that checking is itself a reach), a checker that checks its own
encoding, or any part of the Omega engine. Those are the next steps toward IMG-10 and the
rung's exit test.
