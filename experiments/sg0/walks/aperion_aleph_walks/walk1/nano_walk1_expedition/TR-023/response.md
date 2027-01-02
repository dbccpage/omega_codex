{
  "assumptions": [
    "Fixed finite comparison domain X={0,...,5}; P(x,y) encodes p(x)=p(y) (same report), D(x,y) encodes d(x)=d(y) (same demand), and a witnessed obstruction is x!=y and P(x,y) and not D(x,y).",
    "R is a priced transition; U is an unpriced transition; A2/A1/A0 are rank strata; Q is reflexive reachability of R union U.",
    "The checker is used only as a finite observation of this model and its formulas. It does not check the general inference from this model to all R1/R2 procedures, nor any criterion for the proposed action 'otherwise build'.",
    "No entitlement to erase a witness, invoke R2, or treat unavailability of a witness as proved_absent is assumed."
  ],
  "statement": "Scope: procedures that allow an unpriced continuation U between R1/R2 steps. With R1='remove a witnessed obstruction' and R2='otherwise build', a strict R-decrease is not a termination proof for the combined process: the finite model below has an R-stratified graph, a dead-end branch, branching nonconfluence, a surviving obstruction (1,2), and a reversible U-cycle 1<->2 at constant rank. Therefore R2 cannot be used as a terminal 'otherwise build' action unless it carries both a proved_absent certificate for the current P/D profile and a well-founded measure over R union U; no such object appears in the stated R1/R2 terms. This spares a nearby procedure that forbids U inside the refutation trajectory or supplies a certificate covering every allowed transition.",
  "kind": "counterexample",
  "evidence": "Finite observation: in the fin model, R={(0,1),(0,3),(1,4),(2,5)} strictly lowers the strata A2={0} > A1={1,2,3} > A0={4,5}; U={(1,2),(2,1)} preserves rank and gives the nonterminating trace 1,2,1,2,... . State 3 is a dead end with no R or U successor; from 0 the priced branches R(0,1) and R(0,3) are not joinable because Q(1,3) is false and 3 has no successors. P(1,2) and not D(1,2) gives a witnessed obstruction that survives at the dead end and throughout the U-cycle. Mathematical inference: because R-decrease does not constrain U, reaching a non-extendable or dead-end state does not imply absence of obstruction, and 'otherwise build' after a finite R-chain is not licensed. Proposed action: none is checked; invoking R2 requires an explicit proved_absent certificate and a measure over R union U (or an explicit U-free restriction). Nearby spared case: systems whose U steps are excluded from repair traces or are themselves covered by a well-founded order plus a global no-obstruction certificate are not refuted by this signature.",
  "check": {
    "kind": "fin",
    "payload": {
      "n": 6,
      "rel": {
        "P": [[0,0],[1,1],[1,2],[2,1],[2,2],[3,3],[4,4],[5,5]],
        "D": [[0,0],[1,1],[2,2],[3,3],[4,4],[5,5]],
        "R": [[0,1],[0,3],[1,4],[2,5]],
        "U": [[1,2],[2,1]],
        "Q": [
          [0,0],[0,1],[0,2],[0,3],[0,4],[0,5],
          [1,1],[1,2],[1,4],[1,5],
          [2,1],[2,2],[2,4],[2,5],
          [3,3],[4,4],[5,5]
        ]
      },
      "pred": {
        "A2": [0],
        "A1": [1,2,3],
        "A0": [4,5]
      },
      "hold": [
        "ex x y. x != y and P(x,y) and not D(x,y)",
        "ex x y. U(x,y) and U(y,x)",
        "all x y. (R(x,y) -> ((A2(x) and A1(y)) or (A2(x) and A0(y)) or (A1(x) and A0(y))))",
        "all x y. (U(x,y) -> (A1(x) and A1(y)))",
        "ex x. A1(x) and (all y. (not R(x,y) and not U(x,y)))",
        "ex x y z. R(x,y) and R(x,z) and y != z and (all w. (not R(z,w) and not U(z,w))) and not Q(y,z)"
      ],
      "fail": [
        "all x y. ((U(x,y) and U(y,x)) -> x = y)",
        "all x. ex y. (R(x,y) or U(x,y))"
      ]
    }
  },
  "next_attack": "Which typed primitive, if any, carries both (a) a global certificate that no x!=y with P(x,y) and not D(x,y) remains on the current domain and (b) a well-founded order on R union U that forbids the U-only cycle 1<->2? If it supplies only witness removal or only an R-rank, why is it not simply another unpriced move?"
}