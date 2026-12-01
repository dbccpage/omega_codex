MUB Artifact Manifest
=====================

This crate separates two lanes:

* `apache_verifier`: Apache-derived exact verifier surfaces and loaded
  certificate replay.

* `omega_native`: clean-room carrier declarations, primitive maps, and scope
  boundaries.

The local upper-bound replay target requires two heavy loaded artifacts that are
intentionally not present in the current tree:

* `public-export/evidence/global-wall-certificate-Q-exact.json.gz`
* `public-export/evidence/global-wall-certificate-psd-witness.json`

Historical receipts and run logs are preserved, but they do not substitute for
local replay. The non-ignored Rust target reports these missing artifacts as a
typed proof obligation instead of silently promoting the upper bound.

The deep-run CLI consumes the same manifest gate. If the two heavy artifacts are
absent, `mub_deep_run` reports the pinned upper bound as
`MissingProofObligation` and keeps full MUB(6), MUB(10), and MUB(n) outside the
authority boundary.
