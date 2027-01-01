{
  "assumptions": [
    "comparison domain is fixed unless a domain change is explicitly declared",
    "p is the report map on the comparison domain",
    "d is the demand map on the comparison domain",
    "a witnessed obstruction is a pair x,y with p(x)=p(y) and d(x)!=d(y)",
    "report refinement may both build structure and repair an obstruction",
    "removing a case changes the domain and is not the same as repairing the original task",
    "unavailability of a witness is not demonstrated absence of obstruction",
    "R(x,y) encodes p(x)=p(y) and D(x,y) encodes d(x)!=d(y)",
    "c is the removed case"
  ],
  "check": {
    "kind": "fin",
    "payload": {
      "n": 2,
      "rel": {
        "R": [[0, 1], [1, 0]],
        "D": [[0, 1], [1, 0]]
      },
      "const": {
        "c": 0
      },
      "hold": [
        "ex x. ex y. R(x,y) and D(x,y)",
        "all x. all y. (x != c and y != c) -> not (R(x,y) and D(x,y))",
        "ex x. ex y. (R(x,y) and D(x,y) and x = c)"
      ],
      "fail": [
        "all x. all y. not (R(x,y) and D(x,y))"
      ]
    }
  },
  "evidence": "Verdict: no, not as stated. The finite model is the finite observation: 0 and 1 form a witnessed obstruction, but after deleting c=0 the restricted domain has no obstruction; the witness is lost, not repaired. The mathematical inference is that 'no obstruction remains' is now scoped to a smaller domain, so it cannot certify success on the original p,d task. A hidden rule has been added: case removal/domain restriction. The demand D can stay fixed in the model, but any later demand change would be a second hidden move. Because a report refinement can both build and repair, 'remove obstruction; otherwise build structure' is not shown to be two primitive rules; it is one refinement strategy with an unacknowledged acceptance/domain clause. Remaining debt: an independent certificate that the final report separates every demand-distinct pair over the original domain, or an explicit record of the changed domain/demand and lost witness.",
  "kind": "counterexample",
  "next_attack": "Does the proposal require an independent certificate that no obstruction exists over the original domain after a case is removed, or does it accept non-detection on the reduced domain as success?",
  "statement": "The common operational presentation 'remove obstruction; otherwise, build structure' cannot be accepted as two primitive rules on p and d until it specifies that deletion of a case is not repair and that absence of a witness on the reduced domain is not absence of obstruction on the original domain."
}