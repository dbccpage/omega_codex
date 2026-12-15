# Classroom ideas for Track 900

**AuthorityEffect:** None.

One teaching sequence from the packets folder. Source notes stay in place.

## Class 1. Four fields, a fuzzer, and a seal

Lessons 01–03.

1. The packet on the board has four named fields. An extra field is not part of this envelope.
2. The fuzzer changes one field at a time. Each change is a separate case.
3. Canonical bytes plus a digest make a sealed packet. A changed verdict that keeps the old digest fails the check.
4. Sealing detects a byte change. It does not decide that the mathematical claim inside the packet is true.

Check: students tamper with one field, recompute the digest, and show the mismatch.
