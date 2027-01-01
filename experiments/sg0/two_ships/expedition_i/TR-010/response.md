{
  "assumptions": [
    "X is a finite comparison domain with retained point labels.",
    "p is the report value and d is the demand value on X.",
    "A witnessed obstruction is a pair x,y in X with p(x)=p(y) and d(x)!=d(y).",
    "Pointwise joint incidence is the full current (p(x),d(x)) table for every x.",
    "Original-domain completeness means a completed search over the retained original points using the current report.",
    "The initial report is the pre-update (p,d) table; report refinement changes report values without changing X.",
    "Repair starts from a report containing an obstruction; build starts from a witness-free report.",
    "Unavailability of a witness and demonstrated absence of a witness are different statuses.",
    "A trusted initial report or an online trigger classification is the nearby spared case."
  ],
  "check": {
    "kind": "fin",
    "payload": {
      "n": 4,
      "pred": {
        "A": [0, 1],
        "B": [2, 3],
        "P": [0, 2],
        "D": [1, 3],
        "P0": [0, 1],
        "D0": [1]
      },
      "hold": [
        "all x. (A(x) or B(x))",
        "all x. not (A(x) and B(x))",
        "ex x. ex y. (A(x) and A(y) and x != y and (P0(x) <-> P0(y)) and ((D0(x) and not D0(y)) or (not D0(x) and D0(y))))",
        "all x. all y. ((B(x) and B(y) and (P0(x) <-> P0(y))) -> (D0(x) <-> D0(y)))",
        "all x. all y. ((P(x) <-> P(y)) -> (D(x) <-> D(y)))",
        "all x. (P(x) <-> not D(x))"
      ],
      "fail": [
        "all x. not A(x)",
        "all x. not D0(x)"
      ]
    }
  },
  "evidence": "Flat fixed-background counterexample. A={0,1} has initial P0 true on both points and D0 differing at 0 versus 1, so its initial report contains the witnessed pair (0,1). B={2,3} has P0 false on both and D0 false on both, so its initial report has no witness. After the report update, A and B have the same two current rows: (P,D)=(1,0) and (0,1). No two points with equal current P have unequal D, so a complete search of the current report over the retained domain finds no witness in either history. X and all labels remain fixed; no point is deleted and no marginal-count trick is used. The residual difference is only the unretained initial report P0,D0. Hence pointwise current incidence plus a successful complete search over the original points under the current report still cannot tell a repair trajectory from a clean build trajectory. Scope: fixed finite X, fixed point labels, report-only update, final-state certification, no trusted initial report. Nearby spared cases: an audited initial (p,d) table, a verifiable change event, or online rule selection before the update distinguishes the histories; a static report with no admissible update also has no such ambiguity.",
  "kind": "counterexample",
  "next_attack": "Will the accepted record contain a trusted, time-indexed initial (p,d) table or verifiable change event; if not, what rules out a report refinement that maps a repaired witness history into exactly the same final joint table and successful final search as a clean build history?",
  "statement": "For a fixed finite X with fixed point labels, even full pointwise current (p,d) incidence plus a completed no-witness search over the retained original points is insufficient to distinguish 'remove obstruction' from 'build structure' when the initial report is not part of the record: two histories can share the same final joint table and both pass the final search while only one had an initial witness. The missing datum is a time-indexed initial report or event trace, not another final-domain completeness flag."
}