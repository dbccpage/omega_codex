# DELETION LEDGER — Imported → Aleph/Discovery moves (Worker C, STAGED ONLY)

Base (live main HEAD at execution): `e542457b752848fd76822134d08961dd977583fa`
Repo: `dbccpage/omega_codex`

**The PR built from this stage must NOT merge until every deletion below is applied.**
Each deletion is abort-if-differ: if the blob SHA at the old path no longer equals the
base blob SHA recorded here, STOP — the file changed since census; do not delete.

| # | Old source path (DELETE in PR) | Base blob SHA (abort-if-differ) | Size (bytes) | Staged destination (byte-identical, blob-verified) |
|---|---|---|---|---|
| 1 | `fm/lean/Math/Imported/CoordinateWiseAdditivity/Gs003CoordinateL1.lean` | `a7c7eba92d7ae59dd802329f0e5bbb8d5b61574f` | 58289 | `fm/lean/Aleph/Discovery/CoordinateWiseAdditivity/Gs003CoordinateL1.lean` |
| 2 | `fm/lean/Math/Imported/CoordinateWiseAdditivity/PrimitiveDifference.lean` | `e4a18dc1ec802abfc74fe0d1220dbf169801e2aa` | 30073 | `fm/lean/Aleph/Discovery/CoordinateWiseAdditivity/PrimitiveDifference.lean` |
| 3 | `fm/lean/Math/Imported/L1ObstructionFramework/LpCochains.lean` | `8567d9cd25c3972f73df18037e76fb3702beb2bd` | 8484 | `fm/lean/Aleph/Discovery/L1ObstructionFramework/LpCochains.lean` |
| 4 | `fm/lean/Math/Imported/L1ObstructionFramework/LpGeneralCertificate.lean` | `6beddec672fe0f20cb26f495c5feb46999b54d77` | 6578 | `fm/lean/Aleph/Discovery/L1ObstructionFramework/LpGeneralCertificate.lean` |
| 5 | `fm/lean/Math/Imported/WitnessedDifference/WitnessedDifference/Core.lean` | `7fd6ba0d858215c2f7f38b55ed806536c847c74c` | 5423 | `fm/lean/Aleph/Discovery/WitnessedDifference/WitnessedDifference/Core.lean` |
| 6 | `fm/lean/Math/Imported/WitnessedDifference/WitnessedDifference/WdpBatch5.lean` | `54fd7599ee1edc4354ebc1b77c68877e6dd3923c` | 14985 | `fm/lean/Aleph/Discovery/WitnessedDifference/WitnessedDifference/WdpBatch5.lean` |

Notes:
- No license/credit files exist in the three source directories (census: 6 files, all `.lean`). Nothing held on that ground.
- No source file was found to be a declaration-level duplicate of an existing `fm/lean/Aleph` owner, so all 6 are staged. Two near-duplicate collisions with differing statements are documented in `workerC_imported.md` (PrimitiveDifference vs `fm/lean/Aleph/LGGRPrimitiveDifference.lean`; WdpBatch5 vs `fm/lean/Aleph/1.1.0.0.184.WdpBatch5.lean`) — they are NOT duplicates and both copies must survive unless Jeremy rules otherwise.
- Internal import lines inside the moved files still name the retired `Imported.*` modules in the staged byte-identical copies; the PR must rewire exactly these 3 lines (see report §5) together with the deletions above.
