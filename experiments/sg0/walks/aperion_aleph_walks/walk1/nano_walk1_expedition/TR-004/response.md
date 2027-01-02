{
  "assumptions": [
    "Scope: the stated report p/demand d comparison domain; no authority beyond AuthorityEffect=None.",
    "p: report; d: demand; X: comparison domain.",
    "A witnessed obstruction on X is a pair (x,y) with p(x)=p(y) and d(x)≠d(y).",
    "Statuses are distinct: no obstruction and witness unavailable; a report refinement may both build and repair.",
    "Mark/PreMark and witnessed-irreflexivity interfaces are compared only by the input/output records they expose; MinusOne is the count/domain reduction interface, not a license to delete a case.",
    "The finite model's R denotes the witnessed-obstruction pair set; U and A denote the statuses unavailable and absent."
  ],
  "check": {
    "kind": "fin",
    "payload": {
      "n": 2,
      "rel": {
        "R": []
      },
      "pred": {
        "U": ["0"],
        "A": ["1"]
      },
      "hold": [
        "ex x. ex y. U(x) and A(y) and x != y",
        "not ex x. ex y. R(x,y)",
        "all x. not (U(x) and A(x))",
        "all x. U(x) or A(x)"
      ],
      "fail": [
        "ex x. ex y. R(x,y)",
        "ex x. U(x) and A(x)"
      ]
    }
  },
  "evidence": "Finite observation: the checked n=2 model has empty R and distinct U,A, so it realizes both zero-witness statuses with no witnessed pair; this is only the finite observation. Mathematical inference: any Mark/PreMark or witnessed-irreflexivity interface that returns only the pair set or the report 'zero' factors through the same output for both statuses, so it cannot distinguish demonstrated absence from unavailable witness; the zero-pair case cannot justify 'no obstruction' unless a status and audit record are part of the output. Changed demand: treating a missing witness as absent obstruction weakens the original demand; a report refinement that both builds and repairs must not silently replace the demand. Lost witness: if x,y or the original X,p,d and renaming/contraction map are discarded, the audit record cannot reconstruct whether the case was removed or merely unexamined. Hidden rule: the 'otherwise' branch in 'remove obstruction; otherwise, build structure' hides a status test, and MinusOne must not be read as deleting a case while preserving the original task. Proposed action: use one status-indexed primitive interface with inputs (X,p,d) and output either a tagged pair (x,y) witnessing p(x)=p(y) and d(x)≠d(y), or a tagged absence/unavailability status, always retaining X,p,d and the audit/contraction data; MinusOne's zero case must be explicit and must not be mapped to absence. This is stronger than a sufficiency conjecture: it exhibits a falsifier of the pair-only/two-rule reduction.",
  "kind": "counterexample",
  "next_attack": "When the Mark/PreMark pair or MinusOne case disappears, what exact status-indexed audit record retains X,p,d,x,y and the renaming/contraction map, and how does it distinguish 'no obstruction' from 'witness unavailable' without changing the original demand?",
  "statement": "The claimed minimal equivalence of Mark/PreMark, MinusOne and witnessed irreflexivity is false at the interface level: a pair-only or zero-pair output cannot distinguish demonstrated no obstruction from an unavailable witness, and the 'remove obstruction; otherwise build structure' rule hides a status change that neither MinusOne nor witnessed irreflexivity is entitled to make."
}