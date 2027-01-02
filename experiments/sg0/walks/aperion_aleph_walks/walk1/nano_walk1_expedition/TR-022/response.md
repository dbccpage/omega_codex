{
  "assumptions": [
    "report p and demand d over a comparison domain, with obstruction witnessed by a pair (x,y) such that p(x)=p(y) and d(x)!=d(y)",
    "extension step Ext between finite report states, equipped with a finite lexicographic rank that decreases on Ext",
    "bounded extension capacity represented by Full, with no Ext-successor of a Full state",
    "finite branching and a finite state domain in the countermodel",
    "removed_witness is an event report, not proved_absent",
    "proved_absent is global: no pair (x,y) with p(x)=p(y) and d(x)!=d(y) remains",
    "R1 remove obstruction; R2 otherwise build",
    "a missing-image value y_B and a map sigma from B minus range(p) to C are required for total construction under R2"
  ],
  "check": {
    "kind": "fin",
    "payload": {
      "n": 4,
      "const": {
        "s0": 0,
        "s1": 1
      },
      "pred": {
        "Start": [0],
        "Obstructed": [0, 1],
        "Full": [1],
        "Built": []
      },
      "rel": {
        "Ext": [[0, 1]]
      },
      "hold": [
        "s0 != s1",
        "Start(s0)",
        "Ext(s0,s1)",
        "Obstructed(s0)",
        "Obstructed(s1)",
        "Full(s1)",
        "all x. all y. not (Full(x) and Ext(x,y))",
        "all x. not Ext(x,x)",
        "all x. all y. not (Ext(x,y) and Ext(y,x))",
        "all x. all y. all z. not (Ext(x,y) and Ext(y,z) and Ext(z,x))",
        "all x. all y. all z. all w. not (Ext(x,y) and Ext(y,z) and Ext(z,w) and Ext(w,x))",
        "all x. not Built(x)"
      ],
      "fail": [
        "ex x. Built(x)",
        "ex x. (Ext(s0,x) and not Obstructed(x))"
      ]
    }
  },
  "evidence": "Finite observation: the n=4 model has exactly one extension s0->s1; s0 is Start and Obstructed, s1 is Full and still Obstructed, Built is empty, Ext has no cycle, and s0 has no obstruction-free extension. Mathematical inference: finite acyclicity supplies a decreasing finite rank, so lex termination holds, but it proves only that every maximal Ext-chain ends at a non-extendable state. Here the chain ends because capacity is Full while an obstruction remains. The removed witness, if any, is not re-identified: Lost witness is that Obstructed(s1) survives, while removed_witness does not become proved_absent. Changed demand: firing R2 on 'otherwise' would demand a global absence certificate or a construction; neither exists in the model, and no sigma carrying the missing B-values is present. Hidden rule: if the capacity bound K already bounds the number of extensions, lex termination is tautological; if only branching is bounded, termination still yields no obstruction-free endpoint. Proposed action: classify s1 as blocked, not Built and not proved_absent; retain pair-level witness accounting and require both a global no-obstruction certificate and an explicit sigma before invoking R2. Lexicographic termination therefore guarantees termination of every existing maximal chain, not success, exhaustion, absence, or constructibility.",
  "kind": "counterexample",
  "statement": "Under bounded extension capacity, lexicographic termination guarantees only that every valid Ext-chain is finite and ends at a non-extendable state; it does not guarantee an obstruction-free endpoint, a global proved_absent certificate, or entitlement to R2 'otherwise build'. A capacity-full state may still contain a surviving witnessed obstruction, and removed_witness remains distinct from proved_absent.",
  "next_attack": "Which single typed primitive must carry both a global certificate that no pair (x,y) with p(x)=p(y) and d(x)!=d(y) remains and the missing-image map sigma from B minus range(p) to C, so that a capacity-full obstructed state is neither mislabeled proved_absent nor allowed to trigger R2?"
}