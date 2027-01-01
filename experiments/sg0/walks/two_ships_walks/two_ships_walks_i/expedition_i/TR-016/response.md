{
  "assumptions": [
    "comparison domain X, with any finite observation treated as a subset O of X×X rather than as the whole domain",
    "report p:X→P and demand d:X→D",
    "witnessed obstruction: a pair (x,y) with p(x)=p(y) and d(x)≠d(y)",
    "three distinct statuses: witnessed obstruction; unavailability of a witness; demonstrated absence of obstruction",
    "task tuple T=(X,p,d,A), where A is the acceptance condition",
    "a report refinement is an operation on p together with a declared delta on X, d, or A and a retained witness record",
    "carriers Aleph and Aperion are not assumed fundamental; they may appear only as derived labels from T and obstruction status",
    "proposed action: remove obstruction or build structure only after the status of the obstruction is established for the same T"
  ],
  "check": {
    "kind": "fin",
    "payload": {
      "n": 2,
      "rel": {
        "R": [[1, 1], [1, 2], [2, 1], [2, 2]],
        "D": [[1, 2], [2, 1]],
        "O": [[1, 1], [2, 2]]
      },
      "hold": [
        "all x. all y. (O(x,y) -> not (R(x,y) and D(x,y)))",
        "ex x. ex y. (R(x,y) and D(x,y))"
      ],
      "fail": [
        "all x. all y. not (R(x,y) and D(x,y))"
      ]
    }
  },
  "evidence": "Finite observation: O contains only diagonal pairs, so no observed pair has both same report R and different demand D. Mathematical inference: R is constant and D holds on (1,2),(2,1), so an obstruction exists outside O; the fail formula asserting universal absence is false. Hence the observation supports only unavailability of a witness, not demonstrated absence of obstruction. Proposed action: a rule that proceeds to 'otherwise, build structure' hides the rule 'otherwise means demonstrated absence'. Restricting X to the diagonal removes a case, replacing D by the empty relation changes the demand, and accepting every report weakens A; each makes the failure vanish without solving the original task. A refinement that erases the off-diagonal record is a lost witness, not a repair. Rival account: make status-indexed adjudication S(T)=(W,U,C) primitive, where W is witnessed obstructions, U is witness-unavailable cases, and C certifies demonstrated absence. A transition T→T' is build or repair only when it declares whether X,d,A changed and either preserves witness provenance or provides C for the unchanged task; report refinement may count as both build and repair only under this certificate.",
  "kind": "counterexample",
  "next_attack": "For the proposed refinement p→p′, produce a certificate showing either that every witnessed obstruction is eliminated in the same (X,d,A), or exactly which of X,d,A changed and why the original task is preserved.",
  "statement": "Under any fixed task T=(X,p,d,A), 'remove obstruction; otherwise, build structure' is not two primitive rules: 'otherwise' must distinguish unavailability of a witness from demonstrated absence of obstruction, and any transition that makes a failure vanish by changing X, d, A, or by dropping a witness is a task change rather than a repair."
}