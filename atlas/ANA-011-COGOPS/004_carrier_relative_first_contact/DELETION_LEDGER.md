# DELETION LEDGER — ANA-006-COGOPS/004 pass (base 6b30962e19e0fd469bd3244c7c9be15baca02255)

Apply each deletion ONLY if the file's current blob SHA equals the value
below (abort-if-differ). Not executed by the staging agent.

## Receipts originals (preserved verbatim in receipts/RECEIPTS.md, staged)

| Path | Blob SHA at base |
|---|---|
| atlas/ANA-006-COGOPS/004_carrier_relative_first_contact/receipts/carrier_bridge_axioms.txt | 6b69379dec65444255da5e2fd05a0424cbb69053 |
| atlas/ANA-006-COGOPS/004_carrier_relative_first_contact/receipts/first_contact_lab_output.txt | 2ccfbb74ee1846667587f7c3b3303fc969e41d1d |
| atlas/ANA-006-COGOPS/004_carrier_relative_first_contact/receipts/first_contact_verdict_axioms.txt | c7f0eb8f5553c73936251f3168c75591903877ea |
| atlas/ANA-006-COGOPS/004_carrier_relative_first_contact/receipts/verification.json | 16ce43ddf4f12c1c40731e33c8a4a6b5fb75c8be |
| atlas/ANA-006-COGOPS/004_carrier_relative_first_contact/receipts/verification_2026-12-25.json | dc3437082740c39a0cdc3fdc1797b997227bb65d |
| atlas/ANA-006-COGOPS/004_carrier_relative_first_contact/receipts/wtfata_axioms.txt | 9fdda38548e65fb80a6a293e29d78a611020a206 |

## Moved module source (single-owner transfer to fm/lean/Aleph/1.2.0.0.73.FirstContactVerdict.lean)

| Path | Blob SHA at base |
|---|---|
| atlas/ANA-006-COGOPS/004_carrier_relative_first_contact/lean/FirstContactVerdict.lean | 76f8b92019c01be1fa382f942d1d17d5220ccff2 |

## NOT in the deletion set

- lean/WTFATA.lean — deposit copy; its content is already owned in Aleph
  by 1.2.0.0.11.CarrierDependentInterpretation.lean, but the atlas file
  is the frozen deposit the receipts bind (verification.json sha256
  chain). Deleting it is a separate decision, not part of this pass.
- lean/CarrierBridge.lean — stays (Classical.choice, see REPORT.md).
- Both PDFs — frozen deposits, untouched.
- paper.md / paper_lean_reference_map.yaml — replaced in place (were
  empty blobs e69de29bb2d1d6434b8b29ae775ad8c2e48c5391), not deletions.
