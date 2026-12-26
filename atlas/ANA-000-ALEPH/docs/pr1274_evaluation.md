# PR #1274 corpus evaluation (MUSE-IR-003)
AuthorityEffect: None. Script: tests/pr1274_corpus_eval.py. Owner modules
compiled Lean 4.35.0 exit 0. Staged FiberDescent failed compile
(line 243, concurrent remediation; obstructionIn_sound sorryAx in audit
output) so Discovery declarations were extracted verbatim into the
harness preamble (ReconJoint = pre-remediation joint; ReconRefines,
reconExistsCollision, reconJointEqIff verbatim; boundary theorem proved
inline). Classifications from verify_pairs elaborated-contract validation:
- Joint/ReconJoint: exact-structural, declaration-wide-definitional, promoted.
- fin_pigeonhole/reconExistsCollision: proved-propositional Eq, full-domain, promoted.
- joint_eq_iff/reconJointEqIff: proved-propositional Eq, full-domain, promoted.
- FiberConstant/ReconRefines: exact-structural, declaration-wide, promoted.
- Factors/Recoverable: conditional, conditional-equivalence (hypothesis
  Nonempty R → Nonempty Q recorded), unconditional_edge_promoted=false;
  unconditional iff attempt failed proof, not merged.
- RealizedReportFiber/Image: proved-propositional Eq (rfl), full-domain, promoted.
Does not establish detector recall over the full Discovery corpus or the
staged-module import path.
