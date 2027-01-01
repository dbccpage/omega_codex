The arithmetic checks out for the registered claims: \(r_a\) has cycle type \((2,2)\) while \(s_a\) has \((1,1,2)\); both generator pairs form commuting involutive \(V_4\)-actions, so identity/nonidentity agrees for every word, not merely the bounded samples. Coordinate conjugation exchanges the two factors while fixing the diagonal, and the 3-cycle has identity exactly when \(k\equiv0\pmod 3\).

Branch B's witness does not establish a separating demand: its equality is only for the reduced \(Z/3\) combined loop residual; no admitted observation separates its scalar/state allocation, and the raw scalar values and carrier sizes differ only as storage allocation. Thus \(d(s)=d(t)\) under the stated admitted demand. Branch A supplies the required finite non-identifiability certificates without importing a privileged factor. The checker is executable, nontrivial, has a negative control, and received EXECUTED_PASS. The attempted Branch-B tag is rejected rather than endorsed, so it is not an active antibody violation of the accepted result.

```json
{
  "separating_witness_valid": false,
  "branch_verdict": "A_suffices",
  "preferred_branch": "A",
  "claims": [
    {
      "id": "RW-037.RW037.C-1",
      "assigned_status": "CHECKED",
      "reason": "Checker and receipt pass; commuting involutions and generated-group size reduce all words to four cases, and scalar/duration records agree."
    },
    {
      "id": "RW-037.RW037.C-2",
      "assigned_status": "CHECKED",
      "reason": "Cycle types differ and the checker exhausts all 24 permutations for conjugacy; receipt passes."
    },
    {
      "id": "RW-037.RW037.C-3",
      "assigned_status": "CHECKED",
      "reason": "Direct permutation arithmetic and the checker confirm factor swap while fixing the diagonal; receipt passes."
    },
    {
      "id": "RW-037.RW037.C-4",
      "assigned_status": "CHECKED",
      "reason": "The mod-3 scalar and 3-cycle profiles agree on powers, and the idle fourth state preserves the identity set; receipt passes."
    },
    {
      "id": "RW-037.RW037.C-5",
      "assigned_status": "REFUTED",
      "reason": "The nonconjugate R/S actions share scalar records, durations, and identity status for every word, contradicting determination of conjugacy."
    },
    {
      "id": "RW-037.RW037.C-6",
      "assigned_status": "PROVED",
      "reason": "The explicit constructions contain only finite permutations, scalar records, and durations; no metric, connection, spacetime, gauge primitive, or quantum structure is introduced."
    },
    {
      "id": "RW-037.RW037.C-7",
      "assigned_status": "PROVED",
      "reason": "The recorded inherited-demand summaries name state/path, identity/image, and duration conditions, while the produced distinctions concern storage, constancy, and conjugacy rather than a geometric factor."
    },
    {
      "id": "RW-037.RW037.C-8",
      "assigned_status": "ASSUMED",
      "reason": "These are inherited definitional premises rather than claims established inside this walk."
    },
    {
      "id": "RW-037.RW037.C-9",
      "assigned_status": "OPEN",
      "reason": "No future interface demand or global minimality proof is present."
    },
    {
      "id": "RW-037.RW037.C-10",
      "assigned_status": "CHECKED",
      "reason": "The checker verifies that identity status alone does not separate the generators while cycle type does; receipt passes."
    }
  ],
  "checker_assessment": "non_trivial",
  "antibody_violations": [],
  "additional_residuals": [
    "Branch B's storage-tag proposal would trigger AB-IMPORT/AB-FAKE-ESCAPE, but the record marks that branch unsuccessful and does not rely on it.",
    "The Host receipt is EXECUTED_PASS; Lean was not supplied or needed for the finite checks.",
    "Global minimality of the four-state witness and any future interface-demand separation remain open.",
    "Inherited c1..c8/E material remains unresolved in this record."
  ],
  "summary": "Finite checks and arithmetic support Branch A's non-identifiability witnesses. Branch B has no admitted demand separation; its only difference is an unlicensed storage/factor tag. Checker is nontrivial, passed, and includes a negative control."
}
```