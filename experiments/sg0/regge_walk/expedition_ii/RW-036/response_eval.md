Branch A directly satisfies D_RDUR from the admitted Q records; nonnegative weights make cycle deletion valid, route minima are directed quasi-pseudometrics, and non-symmetry/non-strictness witnesses are sound. Branch B supplies no Q-equal pair whose admitted duration value differs—its “witness” explicitly reports nonexistence—so it cannot justify representation escape. The checker is nontrivial, has negative controls, executed successfully, and covers the bounded/concrete checks. The checker’s C-8 test is weak, and general results C-10/C-11 rest on mathematical argument rather than enumeration.

```json
{
  "separating_witness_valid": false,
  "branch_verdict": "A_suffices",
  "preferred_branch": "A",
  "claims": [
    {"id": "RW-036.C-1", "assigned_status": "CHECKED", "reason": "Exact arithmetic and shortest paths match the executed checker."},
    {"id": "RW-036.C-2", "assigned_status": "CHECKED", "reason": "Checker exhausts the stated 16 plus 729 bounded cases; receipt passed."},
    {"id": "RW-036.C-3", "assigned_status": "CHECKED", "reason": "Both asymmetric and symmetric matrices satisfy the checks and agree on d(A,B)=2."},
    {"id": "RW-036.C-4", "assigned_status": "CHECKED", "reason": "Both completions satisfy the shared observations; one is pseudometric, the other strict metric."},
    {"id": "RW-036.C-5", "assigned_status": "CHECKED", "reason": "Zero directed cycle gives zero distances in both directions and fails strict separation."},
    {"id": "RW-036.C-6", "assigned_status": "CHECKED", "reason": "Direct 3 versus composite 2 has difference 1; minimum selects 2."},
    {"id": "RW-036.C-7", "assigned_status": "CHECKED", "reason": "The stated subdivision preserves old-vertex minima in the executed test."},
    {"id": "RW-036.C-8", "assigned_status": "PROVED", "reason": "Duration sums and minima depend only on Q graph data, not state maps; the checker only instantiates one degenerate case."},
    {"id": "RW-036.C-9", "assigned_status": "CHECKED", "reason": "Checker confirms residual 3 survives while diagonal route minimum remains zero."},
    {"id": "RW-036.C-10", "assigned_status": "PROVED", "reason": "Deleting nonnegative cycles cannot increase path sum; finite simple paths attain the minimum and concatenation proves the extended triangle inequality."},
    {"id": "RW-036.C-11", "assigned_status": "PROVED", "reason": "All listed D_RDUR quantities are defined solely by Q path sums, signs, residuals, and finite minima."},
    {"id": "RW-036.C-12", "assigned_status": "REFUTED", "reason": "The admitted asymmetric and zero-distance counterexamples show symmetry and strict separation are not necessary."},
    {"id": "RW-036.C-13", "assigned_status": "REFUTED", "reason": "A bare directed Q-record model meets D_RDUR without bilinear, signature, connection, or tensorial structure; state maps do not force a connection law."},
    {"id": "RW-036.C-14", "assigned_status": "OPEN", "reason": "Future admitted demands are not yet specified."},
    {"id": "RW-036.C-15", "assigned_status": "ASSUMED", "reason": "Finiteness, nonnegativity, path semantics, and exclusion of optional completions are explicit modeling assumptions."},
    {"id": "RW-036.NEG-1", "assigned_status": "REFUTED", "reason": "d(B,C)=5 violates the triangle inequality 5<=2+2, and negative entries violate nonnegativity; checker negative control passed."}
  ],
  "checker_assessment": "non_trivial",
  "antibody_violations": [],
  "additional_residuals": [
    "Host receipt is EXECUTED_PASS, superseding the record's pending-receipt note; Lean remains unexecuted.",
    "C-8's executable check ignores state maps and compares identical graph data, so it does not establish the general claim by itself.",
    "Relabeling invariance is not directly tested; it follows from the Q-definitional argument.",
    "No negative weights, infinite graphs, independent clocks, or multiplicative ratios were admitted."
  ],
  "summary": "Branch A satisfies D_RDUR using Q, with nontrivial executed checks for bounded/concrete claims and valid arguments for closure and Q-factorization. Branch B supplies no admitted-demand separator; optional completions do not justify replacement."
}
```