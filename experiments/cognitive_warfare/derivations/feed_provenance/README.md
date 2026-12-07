# Feed provenance residual

Scope: one synthetic feed item whose claimed publisher cannot be separated from a spoof within budget. No real person, organization, brand, domain or persuasive text. The item text is not stored. `text_sha256` is the SHA-256 of the UTF-8 bytes of the fixed placeholder `synthetic feed item 0001`.

AuthorityEffect: None.

This is a defensive screening case. Neither case certifies an action. A Woland checker must not return `ACCEPTED` for these certificates.

Fixture: `fixtures/feed_item_provenance_residual_v1.json`. Schema: `omega.cogwar.feed-screen-case.v1`.
