# MUB JSONL inventory

The ten streams below have distinct uses. Each nonempty line parses as JSON. Nine streams retain their original bytes. The disposition ledger updates current file locations while preserving the original row identities and digests.

| Stream | Records | Purpose and reader |
| --- | ---: | --- |
| [Literature leads](../literature/web-leads.jsonl) | 70 | Search trail for the reference audit. Entries record sources to evaluate. [Reference audit](../verification/kits/five-seed-replay/mub-reference-audit/reference-audit.md) |
| [Fixed-cap children](seed-2312-fixed-cap/fixed-cap.jsonl) | 16 | Fixed-cap classifications and graph digests for the sixteen closed child boxes. [Graph replay](../verification/kits/seed-2312-fixed-cap/audit.py) |
| [Neighboring seeds](seed-2312-fixed-cap/neighbors.jsonl) | 3 | Original-cap records for seeds 2343, 2206 and 1912. [Graph replay](../verification/kits/seed-2312-fixed-cap/audit.py) |
| [Expanded caps](seed-2312-fixed-cap/neighbors-expanded.jsonl) | 3 | The same seeds with expanded caps, including the narrower seed 1912 comparison used in the coordinate-width check. [Seed 1912 replay](../verification/kits/seed-2312-fixed-cap/check_1912.py) |
| [Seed parent](seed-2312-fixed-cap/parent.jsonl) | 1 | Seed 2312 parent ball and base cap. Its graph is the reference for the child replay. [Graph replay](../verification/kits/seed-2312-fixed-cap/audit.py) |
| [Original seed 2312 children](seed-2312-fixed-cap/seed2312.jsonl) | 16 | Earlier child replay with the original leaf classifications. The fixed-cap revision is recorded in its own stream above. [Kit guide](../verification/kits/seed-2312-fixed-cap/README.md) |
| [Disposition ledger](monograph_disposition.jsonl) | 429 | Source identities and current paths for the M5 reconstruction, accounting for 607 earlier PIN rows. [Reconstruction checker](../provenance/inventory/check_decomposition_bijection.py) |
| [Mu-factor replacements](mub6/artifacts/mub6_mu_factor_replacements_20261011.jsonl) | 38 | Recorded factor substitutions, including 36 replacements, for the MUB(6) cancellation argument. [Research note](research/mu_factor_cancellation_20261011.md) |
| [Quadratic-lift coefficients](mub6/artifacts/quadratic_lift_coefficients_20261011.jsonl) | 650 | Header, 648 coefficient equations and a summary. The native Rust verifier embeds this stream at compile time. [Research note](research/quadratic_coefficients_20261011.md) · [Rust reader](../../../code/rust/sciences/physics/quantum_physics/mub/native/mub6_quadratic_lift.rs) |
| [TFQM derivation records](mub6/theory_of_finite_mub6.jsonl) | 86 | Historical derivation rows for the MUB(6) research collection. [Claim ledger](../manuscripts/mub6/mub6_claim_ledger.md) |

Replay commands and graph files remain in the [fixed-cap kit](../verification/kits/seed-2312-fixed-cap/README.md). The source archive retains the historical locators and the original reading-note bytes. [Archive instructions](../archive/README.md)
