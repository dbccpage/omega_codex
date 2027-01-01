The arithmetic checks out: both systems average to edge duration 1 and share token maps, but for word \(ef\), system A gives costs \(0\) from state 0 and \(4\) from state 1, while B gives \(2\) from either state. Thus the witness separates the old records and D_COND. Branch A cannot supply state-dependent costs for a fixed word; Branch B can, with an explicit mean projection recovering the old scalars. The checker is finite but non-trivial and includes a genuine negative control.

```json
{
  "separating_witness_valid": true,
  "branch_verdict": "B_justified",
  "preferred_branch": "B",
  "claims": [
    {
      "id": "RW040.C-1",
      "assigned_status": "CHECKED",
      "reason": "The receipt-passed checker verifies equal projected scalar weights and maps; auxiliary tags are stipulated trivial in the RECORD."
    },
    {
      "id": "RW040.C-2",
      "assigned_status": "CHECKED",
      "reason": "Direct Fraction arithmetic verifies A costs 0 and 4 for starts 0 and 1, and B costs 2 for both."
    },
    {
      "id": "RW040.C-3",
      "assigned_status": "PROVED",
      "reason": "With edge-global weights and a fixed edge word, the path cost is the same sum of c(e_i) regardless of initial state."
    },
    {
      "id": "RW040.C-4",
      "assigned_status": "CHECKED",
      "reason": "The checker confirms both profiles average to c(e)=c(f)=1 and both total token maps remain defined."
    },
    {
      "id": "RW040.C-5",
      "assigned_status": "PROVED",
      "reason": "For constant profiles w_e(s)=c(e), the recursive sum reduces identically to sum c(e_i); the checker itself tests only the ef instance."
    },
    {
      "id": "RW040.C-6",
      "assigned_status": "OPEN",
      "reason": "Neither necessity nor minimality follows from one separating witness, and alternative realizations remain admitted."
    },
    {
      "id": "RW040.C-7",
      "assigned_status": "PROVED",
      "reason": "Inspection of the construction shows only finite carriers, rational costs and maps, and tags; no metric, quantum, gauge, or spacetime derivation appears."
    },
    {
      "id": "RW040.C-8",
      "assigned_status": "REFUTED",
      "reason": "A and B have identical old scalar/token records but different state-conditioned costs, contradicting sufficiency."
    },
    {
      "id": "RW040.C-9",
      "assigned_status": "CHECKED",
      "reason": "The passed negative control confirms scalar-only evaluation is 2 for both and therefore cannot distinguish A from B under D_COND."
    }
  ],
  "checker_assessment": "non_trivial",
  "antibody_violations": [],
  "additional_residuals": [
    "The checker exercises only a two-state, two-edge, one-word witness and does not encode scalar-comparison or auxiliary tag records explicitly.",
    "Uniform mean normalization is an explicit modeling choice, not forced by D_COND.",
    "Necessity, minimality, and comparison with weighted-automaton or augmented-state encodings remain unresolved."
  ],
  "summary": "Valid witness: old records coincide, while ef costs 0/4 in A versus 2/2 in B. Branch A cannot represent state conditioning; B does and preserves c by averaging. Minimality and alternative encodings remain open; checker is non-trivial but witness-scale."
}
```