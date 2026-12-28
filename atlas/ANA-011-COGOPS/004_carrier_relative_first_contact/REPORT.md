# ANA-006-COGOPS/004 — three-task report (staged, NOT pushed)

Base: live main 6b30962e19e0fd469bd3244c7c9be15baca02255 ("Govt
classification tier8 (#1732)"). Toolchain Lean v4.35.0, core only.

## Pin divergences (verified against live main)

- Pin 2242c0fa folder listing == live main listing for this folder.
- At fdf99eb9 the folder used the old names
  (carrier_relative_first_contact_claim_ledger.md / _change_log.md) and
  had NO paper.md and NO paper_lean_reference_map.yaml; both were added
  later as EMPTY files (blob e69de29b) — at live main paper.md,
  paper_lean_reference_map.yaml and paper_rust_reference_map.yaml are
  all 0-byte placeholders.
- Pin 168d79a1 (Aleph target state) and 6b2ff29e (map) predate live
  main; all work below is at live main.

## Task 1 — paper.md

- paper.md source: EMPTY (0 bytes). It contributes nothing.
- first_contact_not_formula_transmission.pdf (2 pp., 197,839 B, sha256
  3952ed53… matches verification.json deposit): the sole content
  source. Staged paper.md (2,839 B) is its complete Markdown rendering:
  title/author/version, §1 Problem (7 carrier assumptions), §2 Claim
  (theorem statement verbatim, narrow-claim formula), §3 Protocol
  (6 stages, 8 terminalization classes), §4 What-this-does-not-claim
  (4 negations + narrow claim), §5 Citation and source files.
  Nothing from the PDF is omitted; nothing was added.
- PDF-only vs md-only: everything is PDF-only; the .md had no content.
- Conflicts: none between the two named sources. FENCES:
  (a) §5's pointers (CITATION.cff, paper/carrier_relative_first_contact_v0.1.0.md,
  lean/OmegaCore/WTFATA.lean) are stale — already recorded as claim C16
  (Refuted) in paper_claim_ledger.md. They are reproduced verbatim
  (frozen-deposit fidelity); fixing them is an edit decision, not done
  silently here.
  (b) The folder also contains carrier_relative_first_contact_v0.1.0.pdf
  (12 pp.), which the claim ledger calls "the paper" (the short PDF is
  "the short essay"). It was NOT a named source for this task and was
  NOT merged into paper.md. Its text is extracted and ready
  (work/v010.txt, 26,759 chars) if Jeremy wants paper.md built from it
  instead/as well.

## Task 2 — receipts condensation

Census (6 files, 8,562 B total): carrier_bridge_axioms.txt 696,
first_contact_lab_output.txt 1,570, first_contact_verdict_axioms.txt
429, verification.json 2,199, verification_2026-12-25.json 3,332,
wtfata_axioms.txt 335.
Condensed form: receipts/RECEIPTS.md (11,558 B — larger than the sum of
originals because it adds per-file SHA-256, git blob SHA, and attestation
lines; the gain is one canonical file + a verifiable manifest, not byte
savings). Coverage: every original is reproduced VERBATIM in a fenced
block (machine-checked containment for all 6) with byte size, content
SHA-256, and base blob SHA. Preservation is therefore proven, and the 6
originals are in DELETION_LEDGER.md (abort-if-differ). No file was
excluded from the deletion set; no fact exists only in an original.

## Task 3 — lean decomposition

Census (recomputed at base, assembled closure of 14 modules, exit 0
throughout; NOT an exact-tree lake build):
- WTFATA.lean (203 lines, no imports): 5 theorems, all zero-axiom —
  matches receipt. BUT its entire declaration content (15 declarations,
  statements and bodies, modulo comments/headers) is IDENTICAL to
  fm/lean/Aleph/1.2.0.0.11.CarrierDependentInterpretation.lean, the
  existing Aleph owner absorbed from the same WTFATA lineage.
  VERDICT: already decomposed. No move (a move would create a second
  owner). Atlas deposit copy stays; it is bound by the verification.json
  sha256 chain.
- CarrierBridge.lean (imports WTFATA + ObserverBridge): STAYS.
  Exact reason: CarrierBridge.interpTransport_iff_kerLE and
  CarrierBridge.interpTransport_of_kerLE depend on Classical.choice
  ([propext, Classical.choice, Quot.sound], recomputed this pass; the
  deposited receipt names only the first of the two). Fails the
  choice-free Aleph admission rule.
- FirstContactVerdict.lean: MOVED to
  fm/lean/Aleph/1.2.0.0.73.FirstContactVerdict.lean (next free address
  in the 1.2.0.0 series that owns CarrierDependentInterpretation;
  filing address per estate convention). Adjustments, complete list:
  (1) Aleph header block added; (2) `import ObserverBridge` ->
  `import Aleph.«0.2.3.0.0.ObserverBridge»`; (3) `import WTFATA` and
  `import ReportFiberDescent` dropped — unused by every proof
  (ReportFiberDescent appears only in comments). Declaration content
  identical modulo comments+imports (machine-checked). Compiles
  standalone core-only against the Aleph ObserverBridge owner under
  v4.35.0, exit 0; axiom footprints identical to the deposited receipt
  (5 zero-axiom, nonidentifiable_pair [propext]). No Lean importer of
  the atlas module exists (repo search: prose mentions only), so no
  rewire was needed; the atlas source is in DELETION_LEDGER.md.
  Lakefile: staged fm/lean/lakefile.toml adds
  "Aleph.«1.2.0.0.73.FirstContactVerdict»" to the CosmosCheckpoint lib
  roots (the lib that roots the other 1.2.0.0.* modules). The exact-tree
  lake build was NOT run — assembled-closure compile is the receipt,
  same scope the folder's own verification_2026-12-25.json claims.
- paper_lean_reference_map.yaml: created from empty. 5 module entries
  (WTFATA with its Aleph owner, CarrierBridge stayed-with-reason,
  FirstContactVerdict at its new Aleph path, ObserverBridge,
  ReportFiberDescent) and all 17 claims C1–C17 with the lean_refs the
  claim ledger/receipts actually bind. No entry points at a location
  absent from the staged tree. YAML parses.

## Fences

- Receipts condensation is consolidation, not byte compression
  (RECEIPTS.md is larger than the originals' sum).
- CarrierBridge choice set grew by one theorem vs the deposited receipt
  (interpTransport_of_kerLE) — the receipt lists headline theorems only.
- ReportFiberDescent.unique_decoder_iff itself uses Classical.choice;
  it lives in fm/lean/Math, is imported by the Aleph ObserverBridge
  owner as a loose module, and was not moved or touched.
- paper_rust_reference_map.yaml is also an empty placeholder; not in
  this commission's scope, untouched.
