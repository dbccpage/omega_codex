{
  "assumptions": [
    "Fix a comparison domain X, report p_t:X->V, demand d_t:X->D, and a finite probe coverage Q_t subseteq X×X. A finite observation is only the table of p_t(x) and d_t(x) values recorded on Q_t; an unprobed entry is unknown, not equality and not inequality.",
    "A witnessed obstruction at t is a symmetric pair {x,y} in Q_t with p_t(x)=p_t(y) and d_t(x)!=d_t(y). It is oriented only if demand values or the ordered comparison supply an asymmetry; otherwise no orientation is licensed.",
    "Status W means a witnessed obstruction exists in Q_t. Status U means no witness is available because the pair, demand value, or probe is missing or a witness was lost through case removal or refinement. Status A means demonstrated absence over the fixed X, d_t, and acceptance terms, with total relevant coverage or an explicit proof. U and A are distinct.",
    "A report refinement p_{t+1} satisfies p_{t+1}(x)=p_{t+1}(y) -> p_t(x)=p_t(y) on the overlapping domain. It can split classes and thereby repair an obstruction and can support new quotient structure; it cannot merge old classes by itself.",
    "Removing cases from X, changing d_t to d_t', or weakening the acceptance terms are versioned scope changes. They may erase a witness but do not solve the original task on the original X, d_t, and acceptance terms.",
    "State consists of (X_t,d_t,Q_t,p_t,acceptance_t) plus version history. Transitions are PROBE, REFINE, SCOPE_CHANGE, and DECIDE. PROBE can convert U to W or to a covered equality; REFINE can convert a witnessed split obstruction into repair; SCOPE_CHANGE can only hide failure if logged as a changed task.",
    "Decision policy: repair when W; build structure when A; on U either probe, defer, or explicitly accept risk. The word otherwise cannot silently map U to A."
  ],
  "check": {
    "kind": "fin",
    "payload": {
      "n": 3,
      "pred": {
        "C": [1, 2],
        "D": [1, 2],
        "O": [2],
        "S": [1]
      },
      "hold": [
        "all x. (S(x) -> C(x))",
        "not ex x. (S(x) and D(x) and O(x))",
        "ex x. (S(x) and D(x) and not O(x))",
        "ex x. (C(x) and D(x) and not O(x))",
        "ex x. (C(x) and D(x) and O(x) and not S(x))"
      ],
      "fail": [
        "(not ex x. (S(x) and D(x) and O(x))) -> (all x. not (S(x) and D(x)))",
        "(not ex x. (S(x) and D(x) and O(x))) -> not ex x. (C(x) and D(x))"
      ]
    }
  },
  "evidence": "Verdict: Aleph and Aperion do not survive unchanged as a two-primitive-rule world. The finite payload treats domain elements as candidate comparison records, not as additional metaphysical objects. C records old report equality, S current refined report equality, D actual demand difference, and O full observation of the pair. The model holds S->C, has no current witnessed obstruction S(x)&D(x)&O(x), yet has a hidden current obstruction S(x)&D(x)&not O(x), a hidden original obstruction C(x)&D(x)&not O(x), and a refined split C(x)&D(x)&O(x)&not S(x). Both proposed implications from absence of a witness fail: one would infer demonstrated equality/demand agreement on the current report, the other would infer no original obstruction. That is the strongest finite falsifier to any closed-world reading of 'remove obstruction; otherwise, build structure': 'otherwise' is a hidden rule equating U with A. The rival account replaces witnessed difference with a versioned status discipline: observation is a finite probe table on Q_t; a difference is witnessed only when both demand values and report equality are covered; orientation requires ordered demand or an ordered comparison; an unprobed difference remains hidden; a later PROBE can reveal it; REFINE can split a class and legitimately repair a split obstruction, while SCOPE_CHANGE that removes a case, alters d_t, or weakens acceptance merely makes the failure disappear under a changed task. The mathematical inference S->C and the decision W->repair are separate from the finite observation and from the action. This account explains both valid refinement repairs and fraudulent disappearance without collapsing them, and it exposes the lost witness: after refinement or scope change the old witness must remain in history, not be retyped as A. It explains more than the two-rule story because it predicts when a later probe reveals trouble, when refinement genuinely solves a collision, and when only the question was changed.",
  "kind": "repair",
  "next_attack": "What exact finite or symbolic certificate upgrades U to A over the stated comparison domain when Q_t is not total, and which version of X, d_t, and the acceptance terms does that certificate certify?",
  "statement": "A two-rule account of Aleph and Aperion is untenable: at minimum it needs three decision statuses, W, U, and A, plus versioned transitions that distinguish a legitimate report refinement from a hidden loss of witness caused by changed coverage, demand, domain, or acceptance terms."
}