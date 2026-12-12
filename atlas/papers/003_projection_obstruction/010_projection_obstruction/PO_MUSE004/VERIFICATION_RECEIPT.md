# Verification receipt MUSE-004
AuthorityEffect: None.
- Lean standalone Init-only: `lean CampaignA.lean`, `lean CampaignB.lean`, and `lean CampaignCD.lean` each exited 0 on 4.35.0 (campaign) and on the repository pin 4.33.0 (review). The printed dependencies are confined to `propext`, `Classical.choice`, and `Quot.sound`. The repository Lake build was outside this standalone check.
- Python exact arithmetic: `python3 finite_controls.py` (104/104), `python3 controls_b.py` (79 checks), and `python3 controls_cd.py` all exited 0 on review replay. Evidence scope is recorded in the campaign reports.
- External manuscripts A (sha256 46caabb4…) and B (a1d15871…) recovered via pdftotext; theorems SUPPLIED, proofs not verified. C/D/secondary external: catalog-claim level only.
- omega_codex fetches: no 429. PR statuses verified via pull_request_read.
- Canonical PO manuscript unmodified; records staged in PO_MUSE004/ only.
