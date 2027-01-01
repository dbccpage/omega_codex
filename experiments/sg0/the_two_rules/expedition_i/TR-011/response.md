{
  "assumptions": [
    "comparison domain X",
    "report p: X -> labels",
    "demand d: X -> demand labels",
    "witnessed obstruction: pair (x,y) in X^2 with p(x)=p(y) and d(x)!=d(y)",
    "R1 local repair r with typed before/after report and demand",
    "same-task preservation of X, d, and the original witness record",
    "witness-unavailable status versus demonstrated absence of obstruction",
    "shared middle/readout state recording which obstruction or certificate supported each step"
  ],
  "check": {
    "kind": "fin",
    "payload": {
      "n": 4,
      "rel": {
        "T1": [[0, 1], [2, 3]],
        "T2": [[0, 2]]
      },
      "pred": {
        "O": [0, 1, 2]
      },
      "hold": [
        "ex x. ex y. ex z. ex w. (T1(x,y) and T2(x,z) and T1(z,w) and O(y) and not O(w))"
      ],
      "fail": [
        "ex x. ex y. ex z. (T1(x,y) and T2(y,z))"
      ]
    }
  },
  "evidence": "Finite observation: the fin payload checks a four-state reachability quotient: 0 is initial with an obstruction, 1 is reached by r1 and still has an obstruction, 2 is reached by r2 and still has an obstruction, and 3 is reached only by r2 then r1 and has none. It holds that T1 then T2 cannot continue, while T2 then T1 can. Concrete report-only n=3 witness behind that quotient: X={0,1,2}, p(0)=p(1)=p(2)=A, d(0)=0,d(1)=1,d(2)=2. Let r1 be the pair-keyed repair for witnessed obstruction (0,1) that isolates 0, and r2 the repair for (0,2) that isolates 2, with X and d fixed. Order r2 then r1 gives {0,1}|{2}, pair (0,1) is still witnessed, then r1 gives {0}|{1}|{2}: no obstruction. Order r1 then r2 gives {0}|{1,2}; pair (0,2) is no longer p-equal, so if unavailable witnessed pair means stop, r2 does not fire and obstruction (1,2) remains. Thus the orders differ and one retains an obstruction without changing d or losing the domain. Mathematical inference: this is only forced if R1 is keyed to a named witness and unavailability stops; if R1 retargets to any current obstruction, refinement joins restore commutation; if R1 may weaken d or delete a case, an even smaller n=2 witness suffices: flat p and unequal d on {0,1}, one repair splitting p and one making d constant, after either first application the single obstruction vanishes and the other repair stops, yielding different terminal reports/demands. Proposed action: do not infer universal commutation from the finite graph; type R1 by preservation and retargeting rules and record unavailable-witness versus demonstrated-absence certificates in the shared middle. Under strict same-task preservation with broad retargeting, report refinements commute as partition joins, so no non-commuting R1 witness exists; the two-rule slogan alone decides neither answer and hides the dispatch/stop rule.",
  "kind": "counterexample",
  "next_attack": "When the named pair (x,y) no longer satisfies p(x)=p(y), does r_i stop with an unavailable-witness status, retarget to another currently witnessed obstruction, or emit a demonstrated-absence certificate, and exactly where is that status recorded in the shared middle without overwriting the original d and witness?",
  "statement": "R1 repairs do not commute under the untyped two-rule account: an n=3 report-only, demand-preserving pair-keyed witness gives different terminal partitions with a retained obstruction in one order, while allowing demand changes gives an n=2 witness; under strict same-task preservation plus retargeting all report refinements commute, so commutation is determined by a hidden witness-availability/retargeting rule rather than by 'remove obstruction; otherwise build structure'."
}