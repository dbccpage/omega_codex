# Change Log for {{PAPER_TITLE}}

All notable changes to this monograph and its mechanized proofs are documented here.

The format is based on Keep a Changelog, and this project adheres to Semantic Versioning.

## [1.0.0] - {{PUBLICATION_DATE}}

### Added
- Initial public preprint of monograph and mechanized formal proofs.
- Four-line centered header adhering to `paper_frontmatter_specification.md`.
- Mechanized Lean 4 formalization under `lean4/Core.lean` with verified zero-sorry kernel pass.
- Python property-based tests in `code/tests/`.
- Companion walkthrough notebook `jupyter_notebooks/000_{{PAPER_SLUG}}_walkthrough.ipynb`.
- Deterministic deposit verification script `verify_deposit.py`.
- Release checksums and manifest in `SHA256SUMS` and `MANIFEST.sha256`.
