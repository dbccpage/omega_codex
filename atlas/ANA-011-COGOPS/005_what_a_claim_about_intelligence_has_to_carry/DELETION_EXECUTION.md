# Deletion execution — experiments/005 (2026-12-27)

Executes the 34 deletions ledgered in DELETION_LEDGER.md (PR #1737,
merged without the deletions applied). Each deletion was made with the
ledger's base blob SHA as an abort-if-differ check against current main.
Survivors are the byte-identical copies in this package's docs/ and the
assembled paper.md. The 81 held files are NOT touched.
