The two-state witness is valid: A then B sends 0→0→1, while B then A sends 0→1→0, and both records have the same origin, generator multiset, scalar sum, and empty face boundary. Branch A cannot distinguish using only the declared symmetric Q data; Branch B succeeds and is preferred. The checker is executed and contains genuine finite tests plus a negative control, though its scope is bounded and it does not cover every claim.

```json
{"separating_witness_valid": true, "branch_verdict": "B_justified", "preferred_branch": "B",
 "claims": [
  {"id": "C-RW032-1", "assigned_status": "CHECKED", "reason": "Checker verifies equal declared signatures and receipt passed."},
  {"id": "C-RW032-2", "assigned_status": "CHECKED", "reason": "Composition, noncommutation, and endpoints are checked and executed."},
  {"id": "C-RW032-3", "assigned_status": "CHECKED", "reason": "Exhaustive zero/one-state checks and two-state existence passed."},
  {"id": "C-RW032-4", "assigned_status": "CHECKED", "reason": "Permutation enumeration below three and the three-state witness passed."},
  {"id": "C-RW032-5", "assigned_status": "REFUTED", "reason": "The noninvertible constant map and swap counterexample refute the necessity claim."},
  {"id": "C-RW032-6", "assigned_status": "PROVED", "reason": "Visible algebraic symmetry argument: multiset-based sums, boundaries, and Smith invariants are permutation-invariant."},
  {"id": "C-RW032-7", "assigned_status": "CHECKED", "reason": "The stated bounded residue/gcd sweep is executed and passed."},
  {"id": "C-RW032-8", "assigned_status": "OPEN", "reason": "No argument excludes all non-action or global-lookup encodings."},
  {"id": "C-RW032-9", "assigned_status": "ASSUMED", "reason": "Definitions and imported semantics are declared, not derived."},
  {"id": "C-RW032-10", "assigned_status": "REFUTED", "reason": "Exhaustive one-state total maps commute, contradicting the claim."}
 ],
 "checker_assessment": "non_trivial",
 "antibody_violations": [],
 "additional_residuals": [
  "The record's pending-receipt residual is superseded by the EXECUTED_PASS receipt.",
  "Universal necessity across arbitrary representations remains OPEN under C-RW032-8.",
  "Claim C-RW032-6 is algebraically justified but outside checker coverage."
 ],
 "summary": "Valid two-state irreversible witness separates AB and BA while preserving Q data. Branch A fails; Branch B is justified and preferred. Checker passes nontrivial bounded tests; necessity remains open."}
```