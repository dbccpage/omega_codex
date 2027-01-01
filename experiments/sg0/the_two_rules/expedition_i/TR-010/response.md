{
  "assumptions": [
    "Fix a stated comparison domain X={a,b,c}; p is constant on X; d is injective on X.",
    "Witnessed obstruction = ex x. ex y. (x != y and p(x)=p(y) and d(x)!=d(y)).",
    "Unavailability of a witness and demonstrated absence of obstruction are distinct statuses.",
    "A report refinement can both build and repair; removing a case, changing demand, or weakening acceptance can make a failure vanish without solving the original task."
  ],
  "check": {
    "kind": "fin",
    "payload": {
      "n": 2,
      "rel": {
        "P": 2,
        "D": 2
      },
      "hold": [
        "not ex x. ex y. (x != y and P(x,y) and D(x,y) and ex z. (z != x and z != y and P(x,z) and P(y,z) and D(x,z) and D(y,z)))"
      ],
      "fail": []
    }
  },
  "evidence": "Finite observation: with n=2 the fin checker accepts F = 'no three distinct elements are pairwise P-related and pairwise D-related' because no three distinct elements exist at size 2. Mathematical inference: on the stated X={a,b,c} with P(x,y) iff p(x)=p(y) and D(x,y) iff d(x)!=d(y), F is false; the true claim is T = 'ex x. ex y. ex z. (x != y and x != z and y != z and P(x,y) and P(x,z) and P(y,z) and D(x,y) and D(x,z) and D(y,z))'. A second fin call with same n=2 and hold=[T] is rejected, although T is true on X. Soundness: the n=2 pass is sound only for the bounded statement 'all structures of size at most 2'; treating it as certification of F on X is unsound. Completeness: T is true in scope but rejected because size 3 is outside n=2. Coverage: the checker's finite bound and its P,D vocabulary omit witness-availability versus demonstrated-absence status; a no-model result at n=2 is hidden-rule 'absence' but only unavailable witness in the stated scope. Changed demands/lost witnesses: shrinking to n=2 or replacing the triple condition by a pair condition removes the third witness z and makes failure vanish; changing the demand from the original p,d compatibility to bounded cardinality does not solve the original task. Proposed action: do not fire 'otherwise, build' from unavailable witness; require an explicit absence certificate, preserve original (X,p,d), and rerun with n>=3 or a status predicate distinguishing unavailable from absent.",
  "kind": "counterexample",
  "next_attack": "Which rule certifies demonstrated absence rather than merely failing to exhibit a witness when 'otherwise, build' fires, and can that certificate be recorded without changing the original (X,p,d) demand?",
  "statement": "The n=2 fin checker accepts F (no triple pairwise P-and-D obstruction) and rejects T (a demonstrated three-element obstruction) on the same stated domain, so acceptance certifies only bounded coverage and rejection here is a completeness/coverage failure, not evidence against the original two-rule task."
}