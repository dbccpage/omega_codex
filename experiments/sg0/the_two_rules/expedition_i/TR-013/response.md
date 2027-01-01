{
  "kind": ["counterexample"],
  "statement": "Aleph and Aperion cannot preserve a two-primitive-rule account under replacement of witnessed difference: on a fixed finite comparison domain and fixed demand d, the same post-refinement readout can arise by genuinely repairing the named witness (a,b) or by losing/erasing it through a changed demand, case deletion, or weakened acceptance, and 'otherwise build structure' has no protected status distinguishing demonstrated absence from an unavailable witness; the branch and rule count therefore depend on hidden model memory.",
  "evidence": "Finite observation: the rewrite check records only readouts and retained identities: before p(a)=0,p(b)=0,p(c)=1; after p'(a)=0,p'(b)=1,p'(c)=1, with a,b,c retained. Stipulate fixed demand d(a)=0,d(b)=1,d(c)=1. Then before, (a,b) is exactly a witnessed obstruction because p(a)=p(b) and d(a)!=d(b); after, the only equal-readout pair (b,c) has d(b)=d(c), so no witnessed obstruction remains on this finite table. Mathematical inference: this single report refinement p' both removes the witness and differentiates a from b, so it counts simultaneously as repair and structure-building; it does not exhibit two primitive rules. The same after-table is also compatible with changing d so d'(a)=d'(b), with deleting b, or with weakening acceptance, none of which solves the original task. Proposed action: using 'otherwise build structure' after recomputing only p' is licensed only by a hidden rule that treats an unavailable witness as exhaustive absence of obstruction. From a table-only basin the core question 'is there an obstruction?' answers 'no, build'; from a history-bearing basin retaining d and the exact pair (a,b) it answers 'the witnessed difference was removed or lost, and its status is unavailable/repaired.' That is vocabulary drift between absence/unavailable and repair/structure. The check verifies only the finite readout replacement, not exhaustive absence, same-task preservation, or the proposed two-rule classification.",
  "assumptions": [
    "A stated comparison domain C with retained case identities a,b,c",
    "A fixed report p and demand d on C",
    "A witnessed obstruction is a pair x,y with p(x)=p(y) and d(x)!=d(y)",
    "Same-task preservation retains C, d, and acceptance when p is refined",
    "Exhaustive absence requires observation over all of C, whereas an unavailable witness is a named pair that no longer satisfies p(x)=p(y)",
    "A report refinement may both repair an obstruction and build structure",
    "Unavailability of a witness and demonstrated absence of obstruction are different statuses"
  ],
  "check": {
    "kind": "rewrite",
    "payload": {
      "before": {
        "a": "0",
        "b": "0",
        "c": "1"
      },
      "after": {
        "a": "0",
        "b": "1",
        "c": "1"
      },
      "mapping": {
        "a": "a",
        "b": "b",
        "c": "c"
      }
    }
  },
  "next_attack": "When the exact pair (a,b) ceases to satisfy p(a)=p(b), does the implementation retain the old demand d, the identities of a and b, and a repaired-versus-lost-witness status, or does it recompute only the current report and collapse that event into absence of obstruction?"
}