# Native DDC demo compatibility input

AuthorityEffect: None.

This is the exact 18-demo fixture expected at this legacy path by the existing
DDC native verifier. No demo, expected lawful result, letter tape or receipt-head
commitment has been changed. The centralized source remains canonical:
omega_engine/crates_rs/tests/omega_symbol_game/fixtures/ddc_paper_demos.json.

Source commit: 093127e1041b087d1f3faeb931fd170699c517c1.
Git blob: 878ba5623e4a50bd4b320bdd716f5d68f3efe1c7.
SHA-256: cbf3bb479f4b7cb06d415cc73545ac8ad251053b17de36a36532d1e4afe47d7c.

This compatibility copy repairs an absent verifier input after test centralization;
it adds no gate and changes no evaluator, predicate, timeout or acceptance claim.
