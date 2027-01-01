{
  "assumptions": [
    "X is the stated finite comparison domain.",
    "p:X→P is the pointwise report; d:X→D is the pointwise demand.",
    "A witnessed obstruction is a pair x,y∈X with p(x)=p(y) and d(x)≠d(y).",
    "Witness-search status is one of searched-found, searched-none, and not-searched; searched-none is not demonstrated absence unless the search covers X.",
    "Acceptance terms are the explicit predicate by which a model is accepted; changing them, the demand d, or X is a changed demand, not a solution.",
    "Removal deletes or repairs the obstructing case; structure-building refines or adds report structure.",
    "The joint pairing is J(x)=(p(x),d(x)); p- and d-marginals alone do not give J."
  ],
  "check": {
    "kind": "fin",
    "payload": {
      "n": 8,
      "pred": {
        "M1": [0, 1, 2, 3],
        "M2": [4, 5, 6, 7],
        "PA": [0, 1, 4, 5],
        "PB": [2, 3, 6, 7],
        "D0": [0, 2, 4, 6],
        "D1": [1, 3, 5, 7]
      },
      "hold": [
        "all x. (M1(x) or M2(x))",
        "all x. not (M1(x) and M2(x))",
        "all x. (PA(x) or PB(x))",
        "all x. not (PA(x) and PB(x))",
        "all x. (D0(x) or D1(x))",
        "all x. not (D0(x) and D1(x))",

        "ex x. ex y. (x != y and M1(x) and PA(x) and M1(y) and PA(y))",
        "all x. all y. all z. ((M1(x) and PA(x) and M1(y) and PA(y) and M1(z) and PA(z)) -> (x = y or x = z or y = z))",
        "ex x. ex y. (x != y and M1(x) and PB(x) and M1(y) and PB(y))",
        "all x. all y. all z. ((M1(x) and PB(x) and M1(y) and PB(y) and M1(z) and PB(z)) -> (x = y or x = z or y = z))",
        "ex x. ex y. (x != y and M1(x) and D0(x) and M1(y) and D0(y))",
        "all x. all y. all z. ((M1(x) and D0(x) and M1(y) and D0(y) and M1(z) and D0(z)) -> (x = y or x = z or y = z))",
        "ex x. ex y. (x != y and M1(x) and D1(x) and M1(y) and D1(y))",
        "all x. all y. all z. ((M1(x) and D1(x) and M1(y) and D1(y) and M1(z) and D1(z)) -> (x = y or x = z or y = z))",

        "ex x. ex y. (x != y and M2(x) and PA(x) and M2(y) and PA(y))",
        "all x. all y. all z. ((M2(x) and PA(x) and M2(y) and PA(y) and M2(z) and PA(z)) -> (x = y or x = z or y = z))",
        "ex x. ex y. (x != y and M2(x) and PB(x) and M2(y) and PB(y))",
        "all x. all y. all z. ((M2(x) and PB(x) and M2(y) and PB(y) and M2(z) and PB(z)) -> (x = y or x = z or y = z))",
        "ex x. ex y. (x != y and M2(x) and D0(x) and M2(y) and D0(y))",
        "all x. all y. all z. ((M2(x) and D0(x) and M2(y) and D0(y) and M2(z) and D0(z)) -> (x = y or x = z or y = z))",
        "ex x. ex y. (x != y and M2(x) and D1(x) and M2(y) and D1(y))",
        "all x. all y. all z. ((M2(x) and D1(x) and M2(y) and D1(y) and M2(z) and D1(z)) -> (x = y or x = z or y = z))",

        "all x. all y. ((M1(x) and M1(y) and ((PA(x) and PA(y)) or (PB(x) and PB(y)))) -> ((D0(x) and D0(y)) or (D1(x) and D1(y))))",
        "ex x. ex y. (M2(x) and M2(y) and x != y and ((PA(x) and PA(y)) or (PB(x) and PB(y))) and ((D0(x) and D1(y)) or (D1(x) and D0(y))))"
      ],
      "fail": []
    }
  },
  "evidence": "Finite observation: the 8-point model encodes two 4-point comparison domains M1 and M2. In each, the p-marginal is PA:2/PB:2 and the d-marginal is D0:2/D1:2; the exact-count and partition formulas verify this. M1 has no witnessed obstruction because its two PA-points share D0 and its two PB-points share D1. M2 has witnessed obstructions (4,5) and (6,7), where equal p occurs with different d. Mathematical inference, only within scope S (fixed X, pointwise p and d on X, acceptance asking for a same-p/different-d pair): marginal equality does not determine obstruction status; the joint pairing J and witness-search coverage are needed. Unavailability of a witness in M1 is not permission to infer obstruction in the alternate pairing, and 'searched-none over X' is distinct from 'not-searched' and from 'demonstrated absence' outside X. Proposed action: 'remove obstruction; otherwise, build structure' is therefore one conditional whose first branch hides J and witness-search status, while the second branch can make a failure vanish by changing X, d, or acceptance; it is not two primitive rules. Nearby case spared: if d is constant on X, or if public acceptance is explicitly only a coarsened marginal test and no pointwise witness is demanded, then M1 and M2 are intentionally equivalent and the falsifier does not apply; likewise if J is part of the submitted report, the marginal ambiguity disappears. Minimum faithful joining information is at least: X, pointwise p, pointwise d or J, witness-search status/coverage, and the exact acceptance predicate; if a coarsened summary is accepted, it must be named and shown to preserve the original d.",
  "kind": "counterexample",
  "next_attack": "Will you require pointwise joint pairing J and witness-search status in the acceptance record, or name the coarsening rule that makes marginal equality a faithful substitute for the original demand d?",
  "statement": "Within scope S—fixed finite domain X, pointwise report p and demand d on X, and acceptance defined by existence of a pair with p(x)=p(y) and d(x)≠d(y)—equal p- and d-marginals plus a produced-witness verdict do not determine acceptance; the joint pairing and witness-search status are necessary, so 'remove obstruction; otherwise, build structure' is not two primitive rules and Aleph and Aperion do not survive unchanged."
}