# Historical Omega recovery evidence

These six records belong to the archive review: they preserve observed source/target commits, file hashes, native replay results and unresolved recovery obligations. They were absorbed from `docs/handoffs/` without changing their bytes. [disposition.json](disposition.json) binds each original path and hash and records retirement of the superseded Gemini execution script.

| Record | Derivation-review role |
|---|---|
| [Minimax PR 216](minimax_pr_216_verification.json) | Pinned minimax import head and verified source/runtime custody counts. |
| [History PR 218](history_pr_218_verification.json) | Source, proof/runtime inputs and remote file bindings for history recovery. |
| [Transport PR 220](transport_pr_220_verification.json) | Chain-transport recovery verification and its exact historical head. |
| [Cochain PR 222](cochain_pr_222_verification.json) | LGGR-C15–C18 recovery via DER-51/114/214, replay results and remaining scope limits. |
| [Dated Omega snapshot](lggr_omega_snapshot_2026-11-15.json) | Source inventory, candidate correspondences, publication-custody limits and successive checkpoints. |
| [Final stopping verification](final_stopping_verification_2026-11-15.json) | Later observed merge/ancestry verification and remaining-DAG inventory. |

These are dated evidence records, not current remote-state assertions or new Lean proofs. Earlier records intentionally retain their observed open-PR states; consult later dated checkpoints for subsequent observations and refresh Omega before new migration work. A local byte check preserves these reports but does not rerun their historical claims. No DAG statuses or dependencies are changed, and these files do not authorize publication deletion.

Paths and URLs inside the original records remain historical. References to a basename in the old handoff folder resolve to the same basename here. References to the retired Gemini script identify task guidance recoverable at the source commit in the disposition manifest; they are not active execution instructions. For present migration policy, use [migration_contract.md](../migration_contract.md).
