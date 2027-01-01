{
  "assumptions": [
    "Fix a finite comparison domain D={a,b}; report p:D->{0,1}; demand d:D->{0,1}.",
    "Witnessed obstruction is the unordered pair {x,y} with p(x)=p(y) and d(x)!=d(y); this pair plus the demand inequality is the witness.",
    "The observer is the report map p, equivalently its equality kernel on D; d is not observed by p alone.",
    "Finite observation is the two-row table of p and d on D; mathematical inference is any universal claim about replacing p; proposed action is changing p, deleting a point, or changing d.",
    "Removing a case, changing d, or weakening acceptance can make the table show no witness without solving the original task."
  ],
  "check": {
    "kind": "factorization",
    "payload": {
      "reports": {
        "a": "0",
        "b": "0"
      },
      "readouts": {
        "a": "0",
        "b": "1"
      }
    }
  },
  "evidence": "Two smallest separating examples, both on the minimal two-point domain (one point cannot witness d(x)!=d(y)). E1: d(a)=0,d(b)=1; p(a)=p(b)=0 and q(a)=q(b)=1. The report values change, but the kernel does not, so the same witness {a,b} remains: p(a)=p(b), d(a)!=d(b) and q(a)=q(b), d(a)!=d(b). Thus a raw report change alone does not replace the witnessed difference. E2: hold p(a)=p(b)=0 fixed; let d0(a)=d0(b)=0 and d1(a)=0,d1(b)=1. No witness exists under d0 and {a,b} is a witness under d1, while the report table p is identical. Thus a witness can change without a detectable report change. The observer is p's equality partition; the witness is the pair plus the demand inequality, not a report label. If one deletes b or changes d1 to d0, the witness disappears, but the domain or demand changed: that is a lost witness under a changed task, not removal of the obstruction on the original task. The hidden rule needed is same-task preservation of D, d, and acceptance for surviving cases. A nearby case the signature should spare is p=(0,0) with d=(0,1) changed to p'=(0,1): the kernel now separates a,b and the witness genuinely disappears, but p'=d also builds structure, so it is not evidence of a two-rule separation. Overscope would be applying these two-point observations to all domains without the preservation rule; underscope would treat any report relabeling as repair.",
  "kind": [
    "counterexample",
    "repair"
  ],
  "next_attack": "On the fixed two-point domain, what explicit rule forbids changing d or deleting b while still counting the resulting no-witness table as the same task?",
  "statement": "Within a fixed domain D and demand d, Aleph and Aperion cannot infer a replacement of witnessed difference or a two-rule world from a report change alone: E1 changes report labels while preserving the same obstruction pair, and E2 changes the witness while leaving the report unchanged; therefore 'remove obstruction; otherwise build structure' is not two primitive rules unless a hidden same-task preservation rule fixes D, d, and acceptance on surviving cases."
}