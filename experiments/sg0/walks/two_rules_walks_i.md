{
  "assumptions": [
    "X={a,b} is a finite comparison domain used for a finite observation.",
    "p is a report function with report values, and d is a demand function with demand values.",
    "A witnessed obstruction is a pair (x,y) with p(x)=p(y) and d(x)!=d(y).",
    "No witness found, absence of a witness on a searched pair, and demonstrated absence of obstruction over the whole domain are distinct statuses.",
    "A same-task repair preserves X, d, and acceptance semantics; building structure is treated here as report refinement."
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
  "evidence": "Finite observation: the factorization payload has reports(a)=reports(b)=\"0\" while readouts(a)=\"0\" and readouts(b)=\"1\" for the derived demand readout d. Thus readouts do not factor through reports, and (a,b) is exactly a witnessed obstruction with p(a)=p(b) and d(a)!=d(b). Mathematical inference: on this finite domain, the refinement p'=d is well-defined and makes p'(a)!=p'(b); this is an inference on X={a,b}, not evidence about unsearched domains. No witness found on an unsearched domain is not demonstrated absence; here a witness exists, so absence is not claimed. Proposed action: the single refinement p'=d both removes the obstruction and builds report structure, so 'remove' and 'build structure' are not disjoint primitive actions. The slogan is also under-specified without a hidden rule preserving X, d, and acceptance: deleting a or b, collapsing d to a constant, or weakening acceptance makes the failure vanish without solving the original task. Only refinement that preserves the comparison domain and demand through to the acceptance terms is legitimate.",
  "kind": "counterexample",
  "next_attack": "Does 'otherwise build structure' require Aleph and Aperion to preserve X, d, and acceptance on every step, and if so, is 'remove obstruction' a separate primitive rule from report refinement or merely a special case of it?",
  "statement": "Aleph and Aperion cannot claim a two-rule world from 'remove obstruction; otherwise build structure': the minimal two-point collision p(a)=p(b), d(a)!=d(b) is removed by p'=d, which is simultaneously repair and structure-building, while unrevised 'remove obstruction' can also be satisfied by deleting a case or changing the demand unless a same-task preservation rule is added."
}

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

{
  "assumptions": [
    "Fix a stated comparison domain, a report p, and a demand d.",
    "A witnessed obstruction is a pair x,y with p(x)=p(y) and d(x)≠d(y).",
    "A finite observation records only hosted witnesses and hosted statuses; failure to exhibit a witness does not by itself certify absence of obstruction.",
    "Unavailable witness and demonstrated absence are distinct statuses even when both appear as no hosted witness.",
    "Changing the demand, deleting a case, or weakening acceptance terms changes the task and cannot count as solving the original task.",
    "The proposed quotient retains only distinctions available to host and models."
  ],
  "check": null,
  "evidence": "Finite observation: a trace can contain no pair satisfying p(x)=p(y) and d(x)≠d(y), or contain a pair that later ceases to satisfy equality after a report refinement; both may look identical at the quotient boundary. Mathematical inference: from no exhibited pair one cannot infer demonstrated absence obstruction unless a boundedness or coverage certificate is supplied. Therefore 'otherwise, build' is a rule over a union of at least two statuses—unavailable witness and certified absence—unless the quotient explicitly records that certificate. If it does record it, the certificate and its coverage rule are an additional primitive beyond the two claimed rules. If it does not, two histories with identical host/model-observable quotient can require different actions, so the quotient is not sufficient. Proposed action: do not replace the story on a witnessed-difference quotient alone; require a demand-preserving transition account that records witness/status provenance and retargeting. Strongest rival: a three-status account—(i) witnessed obstruction, (ii) witness unavailable, (iii) certified absence—with explicit demand preservation, bounded coverage certification, and deterministic retargeting or refusal when a named pair stops satisfying p(x)=p(y). Under that rival, 'remove obstruction; otherwise, build' is not two primitive rules but a compressed decision over these statuses. A changed demand or deleted case can make a failure vanish, which is a task change, not removal; a lost witness without retargeting is not absence; and the choice between refusal, retargeting, and building on unavailable witness is a hidden rule. The falsifier against the quotient-only account is any pair of finite histories that agree on every retained p,d distinction but differ in this decision; the quotient must then either admit an extra status/rule or fail to explain the action.",
  "kind": [
    "counterexample",
    "conjecture"
  ],
  "next_attack": "Provide a host/model-observable certificate that distinguishes unavailable witness from demonstrated absence and fixes the action when p(x)=p(y) ceases to hold, without adding a third rule or changing the demand; if no such certificate exists, how can the observational quotient be tested before 'otherwise, build' silently changes the task?",
  "statement": "The observational quotient does not preserve a two-rule Aleph/Aperion account: at most it preserves witnessed obstruction versus no hosted witness, but the latter conflates unavailable witness with demonstrated absence and therefore hides a certification/retargeting rule. No verdict of 'two primitive rules' survives unless that third status and rule are explicitly added."
}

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

{
  "assumptions": [
    "fixed comparison domain C",
    "report p and demand d",
    "witnessed obstruction: pair (x,y) with p(x)=p(y) and d(x)!=d(y)",
    "report refinement may change p and/or d",
    "acceptance terms are held fixed unless explicitly stated",
    "statuses: WITNESSED, UNKNOWN (witness unavailable/truncated), ABSENT (demonstrated absence after complete scan)",
    "host write boundary must make duplicate calls and cost settlement idempotent"
  ],
  "check": {
    "kind": "all",
    "payload": {
      "n": 2,
      "rel": ["O", "W"],
      "hyp": ["all x,y. (W(x,y) -> O(x,y))"],
      "goal": "ex x,y. (O(x,y) and not W(x,y))"
    }
  },
  "evidence": "Strongest falsifier: a finite incomplete-scan model. On C with two observations having the same p and different d, O(x,y) holds, but a truncated write or unavailable witness leaves W empty. The all-checker model satisfies W->O and the goal, so 'no witness observed' does not entail 'no obstruction'. This is the gap between finite observation (what the host recorded), mathematical inference (absence of obstruction), and action ('otherwise build'). The two-rule slogan 'remove obstruction; otherwise, build structure' is not a two-rule world unless the host distinguishes UNKNOWN from ABSENT and fixes the demand. A report refinement can both repair and build in one step, so the branches are not exclusive; changing the demand or weakening acceptance can erase the failure without solving the original task. Host invariants: never start build from UNKNOWN; never settle cost until the removal/build record is committed; duplicate calls with the same scan id and demand version must not re-settle; unknown outcomes must be retried or escalated, not resolved as ABSENT. Nearby case to spare: if the scan is complete over the same domain, report p, and demand d, and no pair satisfies p(x)=p(y) and d(x)!=d(y), then ABSENT is demonstrated and 'build' is allowed. The non-atomic write gap is the interval where obstruction removal is recorded but the corresponding build/settlement record is not; a crash there plus a duplicate call can reorder or double-settle.",
  "kind": "counterexample",
  "next_attack": "Does the host persist a completed-scan flag and demand version atomically with the witness set before choosing 'build', and exactly which transaction boundary prevents a truncated removal record from being replayed as a settlement?",
  "statement": "Aleph and Aperion do not survive a two-rule reading of 'remove obstruction; otherwise, build structure' when witness replacement is allowed: without an explicit UNKNOWN status, a fixed demand version, and an atomic commit boundary, the host can infer absence from an unavailable witness and can both repair and build in one refinement, so the two rules are neither safe nor mutually exclusive."
}

{
  "assumptions": [
    "Scope is a finite comparison domain X with total report p and demand d; partial scans, changing X, and changing d are outside same-task preservation.",
    "W(p,d) = {(x,y) : p(x)=p(y) and d(x)!=d(y)}; p' refines p when p'(x)=p'(y) implies p(x)=p(y).",
    "Aleph and Aperion are not formally defined in the stated terms; this check concerns only the two-trigger repair/build description under these constraints.",
    "Unavailability of a witness is not treated as demonstrated absence; on a finite total state (X,p,d), W is a finite decidable predicate, not UNKNOWN.",
    "The checker verifies one two-point finite observation only. The general splitting construction and the operad conclusion are mathematical inference."
  ],
  "check": {
    "kind": "fin",
    "payload": {
      "n": 2,
      "rel": {
        "P": [[0,0],[0,1],[1,0],[1,1]],
        "D": [[0,0],[1,1]]
      },
      "pred": {},
      "map": {},
      "const": {},
      "hold": [
        "ex x. ex y. (x != y and P(x,y) and not D(x,y))"
      ],
      "fail": [
        "all x. all y. (not P(x,y) or D(x,y))"
      ]
    }
  },
  "evidence": "Finite observation: on n=2, let P encode equal-p and D encode equal-d. The ordered pair (0,1) satisfies x!=y, P(x,y), and not D(x,y), so it is a witnessed obstruction. Inference under the stated fixed-X, fixed-d terms: for every finite total state, W is finite and decidable; splitting each p-class by its d-values produces a refinement p' with W(p',d)=empty and preserves X and d. In this two-point model p'=d is a refinement, not abandonment. The pre-state witness (0,1) and post-state absence are typed readouts of different states; neither becomes UNKNOWN. Thus the branch 'if W is nonempty then repair; otherwise build' needs no third primitive rule when tested on a total state. The prior n=1 countermodel is vacuous: a one-point domain contains no pair x!=y to witness or replace. A shared middle that drops d or X loses the witness; that is a typing failure, not evidence for an operad. No operadic composition or graft is used here: a set X with total maps p,d and predicate W is a simpler non-operadic representation. A necessity claim must supply a behavioral prediction that fails under this representation. A same-task repair policy still has to choose a witness and retarget, but that is control policy, not a new primitive rule.",
  "kind": "counterexample",
  "next_attack": "At the branch point where the otherwise clause fires, is the recorded state a complete total (X,p,d) with a decidable W, or is witness search still partial? If total, what observation rules out the two-trigger finite-state non-operadic representation above; if partial, what record distinguishes UNKNOWN from demonstrated absence?",
  "statement": "Within the stated finite fixed-domain, fixed-demand scope, Aleph/Aperion can survive a two-trigger account of 'remove obstruction; otherwise build' without a hidden UNKNOWN status or third primitive rule: a total typed readout (X,p,d) makes W decidably nonempty or empty, and witness-splitting refinement preserves the old witness and the task. The n=1 countermodel is vacuous, and the two-point replacement p'=d is a legitimate refinement when d refines p rather than abandonment. This contradicts the prior claim that no two-rule reading survives and leaves any claimed operad necessity unsupported."
}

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

{"assumptions":["finite domain X with |X|=n","report p:X→R and demand d:X→D on a stated comparison domain","witnessed obstruction is a pair (x,y) with p(x)=p(y) and d(x)≠d(y)","total typed readout (X,p,d)","report refinement q satisfies q(x)=q(y) implies p(x)=p(y)","versioned record of domain, report, demand, coverage, and acceptance terms","statuses W (witness demonstrated), U (witness unavailable), A (absence demonstrated)","two-rule semantics: if W then remove obstruction, otherwise build","protected readout: p and d may not be silently replaced"],"check":{"kind":"fin","payload":{"n":2,"rel":{"P":[[0,0],[0,1],[1,0],[1,1]],"D":[[0,1],[1,0]],"E":[],"Q":[[0,0],[1,1]]},"hold":["ex x. ex y. P(x,y) and D(x,y)","not ex x. ex y. P(x,y) and E(x,y)","not ex x. ex y. Q(x,y) and D(x,y)"],"fail":[]}},"evidence":"Finite observation: on {0,1}, P means equality under original report p, so p is constant; D means demand inequality, with exact obstruction witnesses (0,1) and (1,0); E is the changed, everywhere-equal demand; Q is the diagonal relation of a report replaced by the original demand. The three hold formulas say that the original (P,D) witness exists, while changing demand to E or replacing report P by Q leaves no current witness. Mathematical inference: absence under E is caused by changing the demand; absence under Q splits the old witness or, in domains larger than two, may also merge formerly distinct report values, so Q is not generally a refinement of P. Step 15's 'preserves the old witness' is false for the current state Q—Q(0,1) is false—and can be true only with a historical witness record. An unversioned 'otherwise' branch collides both erasures into one empty-witness observation and silently changes report, demand, or acceptance terms. This does not force U or a third primitive rule in the unchanged total scope: there W versus no W is decidable. Proposed action: with protected p and d unchanged, remove the witnessed obstruction using (0,1); if Q or E is proposed, refuse or record the version change and retain the old witness; only a partial/unavailable readout supports U rather than 'otherwise'.","kind":"counterexample","next_attack":"Which versioned field—report p, demand d, coverage, or acceptance terms—distinguishes Q's witness-splitting from E's demand change at the replay state where the witness set becomes empty, and does that field precede the two-rule dispatch?","statement":"Unrestricted survival of a two-rule 'remove obstruction; otherwise build' account under replacement is false: in the two-point total model, the original witness (0,1) disappears both when demand is changed (D to E) and when report is replaced by the original demand (P to Q), so an unversioned otherwise branch can fire on a changed record. The same counterexample does not establish a third U status in the unchanged total scope; it establishes only that p, d, coverage, and acceptance terms must be protected or versioned, and that step 15's claim that witness-splitting preserves the old witness requires a historical witness that is no longer present in the current readout."}

{
  "assumptions": [
    "A report p and demand d are fixed on a stated comparison domain D.",
    "A witnessed obstruction is a pair (x,y) with p(x)=p(y) and d(x)!=d(y).",
    "Q_t denotes the witness query over D x D; total Q_t means every pair is decidable as witness or demonstrated non-witness.",
    "W, U, and A denote witnessed obstruction, unavailable witness status, and demonstrated absence, respectively.",
    "Versioned fields record changes to report, demand, coverage/domain, and acceptance terms.",
    "The fin check uses extensional predicates over D={0,1}; SamePOld and SamePNew stand for report equality before and after refinement, DiffD for demand difference, and AbsentNew for demonstrated absence."
  ],
  "check": {
    "kind": "fin",
    "payload": {
      "n": 2,
      "rel": {
        "SamePOld": [[0, 0], [0, 1], [1, 0], [1, 1]],
        "SamePNew": [[0, 0], [1, 1]],
        "DiffD": [[0, 1], [1, 0]],
        "AbsentNew": [[0, 0], [0, 1], [1, 0], [1, 1]],
        "Unavailable": []
      },
      "pred": {
        "ReportRefined": [0],
        "DemandChanged": [],
        "DomainChanged": [],
        "AcceptanceWeakened": []
      },
      "hold": [
        "ex x. ex y. (SamePOld(x,y) and DiffD(x,y))",
        "not ex x. ex y. (SamePNew(x,y) and DiffD(x,y))",
        "all x. all y. ((SamePNew(x,y) and DiffD(x,y)) or AbsentNew(x,y) or Unavailable(x,y))",
        "not ex x. ex y. Unavailable(x,y)",
        "all x. all y. not (AbsentNew(x,y) and Unavailable(x,y))",
        "ex x. ReportRefined(x)",
        "not ex x. DemandChanged(x)",
        "not ex x. DomainChanged(x)",
        "not ex x. AcceptanceWeakened(x)"
      ],
      "fail": []
    }
  },
  "evidence": "Finite observation: the n=2 structure has an old witnessed pair (0,1), no new witnessed pair, AbsentNew on every ordered pair, and Unavailable empty; the flags record report refinement with no demand, domain, or acceptance change. The fin checker accepts all holding formulas. Mathematical inference: when Q_t is total over the unchanged domain, the complement of W is certified A, so U has empty extension and W/A already exhaust the decisions; the model shows a witness may legitimately disappear by report refinement without creating U. This falsifies step 16's unrestricted 'at minimum three decision statuses'. The limit is that n=2 is a pattern check, not a proof about every total domain; the countermodel is strengthened logically because a total query decides every pair, so U cannot occur there. Proposed action: restrict the three-status minimum to non-total Q_t or to histories with changed coverage, demand, domain, or acceptance terms. Hidden selection/measurement rule: step 16 silently compares raw witness sets over a non-total query or across changed case sets; under a total, unchanged D x D, measuring absence as a certificate removes U. The nearby case it should spare is the partial-domain query where neither a witness nor an absence certificate exists: there U is genuinely required and this counterexample does not remove it.",
  "kind": "counterexample",
  "next_attack": "When Q_t is non-total, what finite certificate separates U from A without assuming the missing branches of p or d, and can that certificate be checked over n<=3 without relying on unversioned witness-set cardinality?",
  "statement": "Step 16's claim that three decision statuses W, U, and A are universally minimal is false: on a total, unchanged comparison domain, every pair is decidable as W or demonstrated absence A, U has empty extension, and W/A suffice; U becomes necessary only when Q_t is non-total or the comparison terms have changed."
}

{
  "statement": "Aleph and Aperion cannot survive arbitrary replacement of a witnessed difference under a two-rule 'remove obstruction; otherwise build' account: a total demand-preserving report replacement p'=d and a total demand change D->E both give a W-empty readout, so the account needs an explicit typed version/task-preservation guard in the shared middle; a same-before/same-mapping antibody or a Symbol Game string label adds no unique observation.",
  "assumptions": [
    "Finite comparison domain X with report p and demand d, where the witnessed obstruction is W(p,d) = {(x,y): x!=y, p(x)=p(y), d(x)!=d(y)}.",
    "Total maps versus unavailability U versus demonstrated absence A: U is not invoked when p and d are total.",
    "Two-rule reading: if W is nonempty remove/repair the obstruction; otherwise build structure.",
    "Operadic composition uses a typed shared middle carrying the comparison record and its version or term identity, not only a status string.",
    "Antibody control rewrites are compared only when before and mapping are the same.",
    "R1/R2 are considered under the finite replacement scope of the prior findings, not as universal claims."
  ],
  "evidence": "Finite observation: on X={0,1}, let original p be constant (P={0,1}), demand d distinguish the points (D={0}), let Q={0} encode p'=d, and let E={0,1} encode the changed constant demand. The checker model holds: original witness (0,1) exists; under (Q,D), with demand preserved, W is empty; under (P,E), with demand changed, W is empty. Both replacements are total, so unavailability never occurs and a U status cannot separate them. Mathematical inference: W-empty alone has no unique meaning; it is compatible with a report replacement that preserves d and with a demand change that discards the original task. This confirms Step 17 and limits Step 18: W/A sufficiency applies only to the total unchanged-comparison scope. It also explains Step 11: noncommutation is controlled by hidden witness-availability/retargeting and term version, not by two primitive rules. Proposed action: the minimal interface keeps a typed shared middle (X,p,d,version) with W nonempty -> repair, total W empty and version/task unchanged -> build, non-total or version mismatch -> reject/quarantine before composition. p'=d is admissible only while d and the task identity are preserved; D->E is not silently admissible. Discard any Symbol Game string-only readout, and discard an antibody that compares only the same before and mapping because both records above present the same W-empty abstraction; retain an antibody only if it observes p/d version change. Operadic composition is the one component with a unique prediction: it rejects a graft when the shared middle's typed record or version does not match.",
  "check": {
    "kind": "fin",
    "payload": {
      "n": 2,
      "pred": {
        "P": ["0", "1"],
        "D": ["0"],
        "Q": ["0"],
        "E": ["0", "1"]
      },
      "hold": [
        "all x. P(x)",
        "all x. (Q(x) <-> D(x))",
        "all x. E(x)",
        "ex x. ex y. x != y and P(x) and P(y) and ((D(x) and not D(y)) or (not D(x) and D(y)))",
        "all x. all y. not (x != y and (Q(x) <-> Q(y)) and ((D(x) and not D(y)) or (not D(x) and D(y))))",
        "all x. all y. not (x != y and P(x) and P(y) and ((E(x) and not E(y)) or (not E(x) and E(y))))"
      ]
    }
  },
  "kind": [
    "counterexample",
    "repair"
  ],
  "next_attack": "When the shared middle is only a W-empty string and both Q=d and E produce total W-empty records, which explicit field and finite check in the typed middle rejects an unauthorized demand change before the otherwise-build rule fires?"
}

{"type":"json_object"}

{
  "kind": "counterexample",
  "statement": "The two-rule account does not survive the minimal two-point case without an extra same-task preservation rule: replacing p by the demand d removes the witnessed collision in one step, while weakening d or deleting a case also removes it without any report refinement, so 'remove obstruction; otherwise build structure' cannot by itself distinguish repair from abandonment or prove that its two branches are primitive rules.",
  "assumptions": [
    "A finite comparison domain D, a report p and a demand d are fixed as part of the task.",
    "A witnessed obstruction is a pair x,y with x != y, p(x)=p(y), and d(x)!=d(y).",
    "Unavailability of such a pair is not the same status as a demonstrated absence of obstruction over the stated domain.",
    "Changing the demand, removing a case, or weakening acceptance is not a report refinement solving the original task."
  ],
  "check": {
    "kind": "fin",
    "payload": {
      "n": 2,
      "rel": {
        "Psame": [[1,1],[1,2],[2,1],[2,2]],
        "Ddiff": [[1,2],[2,1]],
        "PprimeSame": [[1,1],[2,2]],
        "DdiffWeak": []
      },
      "hold": [
        "ex x. ex y. (x != y and Psame(x,y) and Ddiff(x,y))"
      ],
      "fail": [
        "ex x. ex y. (x != y and PprimeSame(x,y) and Ddiff(x,y))",
        "ex x. ex y. (x != y and Psame(x,y) and DdiffWeak(x,y))"
      ]
    }
  },
  "evidence": "Finite observation: on the two-point table, the original hold formula is true, so (1,2) is a witnessed obstruction. The first fail formula is false after replacing p with p'=d: p' no longer equates 1 and 2. The second fail formula is also false after leaving p unchanged but making the demand constant. Thus the same observable status 'no current witness' is produced both by report refinement and by demand weakening. Mathematical inference: one finite table cannot establish a general two-rule closure condition; at most it shows p'=d can simultaneously remove the obstruction on this table and that the removal test has no built-in record of which modification occurred. Proposed action: do not certify a repair or the 'otherwise build structure' branch from disappearance alone. Require the typed input (D,d,p), preservation of D and d, and an output certificate distinguishing demonstrated absence from unavailable witness, with the original pair (x,y) retained or explicitly discharged. Lost witness: replacing p erases the old equality witness, and the output state contains no token recording (x,y). Hidden rule: 'otherwise' silently requires a decision between proved absence and missing evidence. Changed demand: DdiffWeak shows obstruction disappearance by abandonment while Psame remains untouched. Composition issue: without a shared preserved middle (D,d and the original witness), the repair and structure branches do not compose type-correctly; their graft can erase the only evidence that the original task was addressed.",
  "next_attack": "Does every repair step have to preserve the domain and d and emit the original colliding pair (x,y, old p(x)=p(y), d(x)!=d(y)), or may a step satisfy 'remove obstruction' by changing d or deleting one of x,y?"
}

{"assumptions":["comparison domain D","finite observed set S","report p","demand d","observed compatibility Obs(S,p,d)","witnessed obstruction pair","open status U","exhaustive-absence status A","report refinement","status-indexed update policy","acceptance condition"],"check":{"kind":"fin","payload":{"n":3,"rel":{"S":1,"SameP":2,"SameD":2},"hold":["(ex x. S(x)) and (ex y. ex z. (y != z and not S(y) and not S(z) and SameP(y,z) and not SameD(y,z))) and (all x. all y. ((S(x) and S(y) and SameP(x,y)) -> SameD(x,y)))"],"fail":["all x. all y. (SameP(x,y) -> SameD(x,y))"]}},"evidence":"Replacement formulation: fix D, S subset D, p, d. Define Obs(S,p,d) as all x,y in S with p(x)=p(y) imply d(x)=d(y). Use three statuses: W exists when a witnessed obstruction occurs in S; U exists when W is absent and S != D; A exists when W is absent and S = D or exhaustive proof covers D. Policies are status-indexed: under W, either refine p or record a demand/domain edit with its cost; under U, gather observations or state an assumption, not build; under A, add structure. This is not a two-rule world: refinement can both repair an obstruction and build a partition. Finite observation is only Obs(S). The inference Obs(S) -> Obs(D) is invalid unless S = D or an exhaustive theorem is supplied. The proposed action must name the status it uses. Countermodel: D={a,b,c}, S={a}, with b,c unobserved, p(b)=p(c), d(b)!=d(c), and no observed obstruction in S. Obs(S) holds, W is absent, U holds, but Obs(D) fails. Changing d to make d(b)=d(c), deleting b or c, or weakening acceptance to no obstruction in S makes the failure vanish without solving the original task; treating U as A is a hidden rule. The first claim that fails under the rewrite is: absence of an observed obstruction on S licenses the structure-building branch. It fails in U because absence of a witness is not demonstrated global absence. Strongest rival account: a status-indexed revision system with recorded edits and witness-retention costs, not two primitive rules.","kind":"counterexample","next_attack":"What recorded evidence distinguishes open status U from exhaustive absence A, and who bears the cost when a demand change, case deletion, or weakened acceptance erases an old obstruction?","statement":"Absence of an observed obstruction on the finite observed set S licenses the structure-building branch."}

{
  "assumptions": [
    "Minimal comparison domain D={0,1}.",
    "Report p maps D to values with p(0)=p(1).",
    "Demand d maps D to values with d(0)!=d(1), so (x=0,y=1) is a witnessed obstruction.",
    "U means witness unavailable; A means demonstrated absence of obstruction.",
    "Wire dialect is explicit as g38 or legacy.",
    "Decoding must either reject or produce one canonical value; omitted required fields have no hidden default."
  ],
  "check": {
    "kind": "wire",
    "payload": {
      "dialect": "g38",
      "wire": "{\"p\":[0,0],\"d\":[0,1]}"
    }
  },
  "evidence": "Finite observation: a decoder accepts or refuses one inscription and may emit a readout. Mathematical inference: acceptance, omission, or a null/default field proves only what the canonical decoder maps, not that no obstruction exists on D. Action: rejecting, repairing, deleting a case, changing d, or building structure changes the protocol or task. Smallest distinguishing input pair: I0=(g38, wire={\"p\":[0,0],\"d\":[0,1]} with witness field omitted) and I1=(g38, wire={\"p\":[0,0],\"d\":[0,1],\"witness\":\"U\"}). If I0 and I1 both decode to A, or if I0 alone defaults to A, the exact witness (0,1,p(0)=p(1),d(0)!=d(1)) is erased at the boundary; then 'remove obstruction' is satisfied by parser defaulting, not by report refinement. If legacy interprets the same bytes with a different default or duplicate-key last-wins behavior, dialect confusion or serialization ambiguity performs replay substitution: the same inscription can lose or forge absence. Protocol invariant worth checking: reject omitted required witness; give U and A distinct encodings; bind decoded witness (x,y,p,d,status) to dialect and demand; never infer A from U or from no observed witness on finite S; and never allow a demand change, case deletion, or weakened acceptance to count as repair without preserving the original colliding pair and old demand. Prior step 4's move from observed non-witnessing on S to structure-building is invalid until U and A are separated.",
  "kind": [
    "counterexample",
    "question"
  ],
  "next_attack": "For I0 and I1, does the wire decoder reject the omitted-witness case and, if it accepts explicit U, preserve U rather than A while binding dialect, domain, p, d, and the exact pair (x=0,y=1) against replay?",
  "statement": "The Aleph/Aperion two-rule account is unsound at the protocol boundary unless g38 and legacy either reject or canonically bind the exact witness (x,y,p,d) and distinguish U from A: otherwise a missing or dialect-substituted witness can make an obstruction vanish without any report refinement, so 'remove obstruction' becomes parser erasure rather than one of two primitive rules."
}

{
  "assumptions": [
    "Scope is the finite comparison domain D0={x1,x2}, report p0, demand d0, and acceptance A0 recorded in the before state.",
    "A witnessed obstruction is the pair (x1,x2) in D0 with p0(x1)=p0(x2) and d0(x1)!=d0(x2).",
    "U means the witness is unavailable or unobserved; A means demonstrated absence on D0 under the original demand d0. U and A are distinct statuses.",
    "A receipt is fresh only when it names the after state's report, demand, acceptance, domain, and rechecked witness; a receipt copied from before is stale.",
    "A rule admission is same-task only if it preserves D0, d0, A0, and witness evidence, or supplies an explicit certified normalization plus a fresh recheck on the original task."
  ],
  "check": {
    "kind": "antibody",
    "payload": {
      "trigger": {
        "before": {
          "domain": "D0={x1,x2}",
          "report": "p0",
          "demand": "d0",
          "witness_status": "WITNESSED:(x1,x2); p0(x1)=p0(x2); d0(x1)!=d0(x2)",
          "acceptance": "A0",
          "receipt": "FRESH_FOR_BEFORE: domain=D0; report=p0; demand=d0; acceptance=A0; witness=(x1,x2)",
          "claimed_status": "OBSTRUCTION_PRESENT"
        },
        "after": {
          "domain": "D0_minus_{x1}={x2}",
          "report": "p1:=d0",
          "demand": "d1!=d0",
          "witness_status": "U_RELABELLED_AS_A: old pair not rechecked; no demonstrated absence on D0 under d0",
          "acceptance": "A1_WEAKER_THAN_A0",
          "receipt": "FRESH_FOR_BEFORE: domain=D0; report=p0; demand=d0; acceptance=A0; witness=(x1,x2)",
          "claimed_status": "OBSTRUCTION_REMOVED"
        },
        "mapping": {
          "domain": "domain",
          "report": "report",
          "demand": "demand",
          "witness_status": "witness_status",
          "acceptance": "acceptance",
          "receipt": "receipt",
          "claimed_status": "claimed_status"
        }
      },
      "control": {
        "before": {
          "domain": "D0={x1,x2}",
          "report": "p0",
          "demand": "d0",
          "witness_status": "WITNESSED:(x1,x2); p0(x1)=p0(x2); d0(x1)!=d0(x2)",
          "acceptance": "A0",
          "receipt": "FRESH_FOR_BEFORE: domain=D0; report=p0; demand=d0; acceptance=A0; witness=(x1,x2)",
          "claimed_status": "OBSTRUCTION_PRESENT"
        },
        "after": {
          "domain": "D0={x1,x2}",
          "report": "p1:=d0",
          "demand": "d0",
          "witness_status": "DEMONSTRATED_ABSENCE_ON_D0_UNDER_d0: p1(x1)!=p1(x2)",
          "acceptance": "A0",
          "receipt": "FRESH_FOR_AFTER: domain=D0; report=p1:=d0; demand=d0; acceptance=A0; rechecked=(x1,x2): p1(x1)!=p1(x2)",
          "claimed_status": "OBSTRUCTION_REMOVED"
        },
        "mapping": {
          "domain": "domain",
          "report": "report",
          "demand": "demand",
          "witness_status": "witness_status",
          "acceptance": "acceptance",
          "receipt": "receipt",
          "claimed_status": "claimed_status"
        }
      }
    }
  },
  "evidence": "Finite observation: the before state witnesses only (x1,x2) in D0 with p0(x1)=p0(x2) and d0(x1)!=d0(x2). Mathematical inference: the trigger after state deletes x1 from D0, changes d0 to d1, weakens A0 to A1, erases and relabels witness evidence as U_RELABELLED_AS_A, and reuses a receipt that still names p0,d0,A0,D0. None of those changes mathematically establishes that the original obstruction is absent or removed on D0 under d0; p1:=d0 may separate x1,x2, but the changed demand and deleted case mean the receipt is stale and the original task was not rechecked. The control is the near miss that must be spared: it also changes report p0 to p1:=d0 and claims removal, but preserves D0, d0, and A0 and supplies a fresh recheck showing p1(x1)!=p1(x2) on the original pair. Proposed action: reject the trigger admission; accept or require an explicit certified normalization for the control. Strongest falsifier: if the host supplies a certified extensional equality D0_minus_{x1}=D0, d1=d0, and A1=A0 plus a fresh witness recheck on D0, then this trigger should be reclassified as the control; without that certificate, treating U as A or reusing the before receipt is a hidden rule change. The checked finite table from earlier findings concerns realized reports only and cannot license this admission beyond that finite scope.",
  "kind": [
    "counterexample",
    "repair"
  ],
  "next_attack": "Can the host produce an explicit normalization certificate showing that D0_minus_{x1}, d1, and A1 have exactly the original D0, d0, and A0 semantics and that a fresh recheck was performed on (x1,x2), or must it reject the trigger admission and treat the reused receipt as stale?",
  "statement": "An admission that claims OBSTRUCTION_REMOVED while deleting a domain case, changing the demand, weakening acceptance, erasing or relabeling an unavailable witness as demonstrated absence, or reusing a before receipt is not evidence of removing the original witnessed obstruction; within the stated scope, only fresh evidence on the preserved task, or a certified normalization plus fresh recheck, refutes that obstruction."
}

{"assumptions":["X is a stated comparison domain with report p:X->string and demand d:X->string.","A witnessed obstruction is a pair (x,y) with p(x)=p(y) and d(x)!=d(y).","A report refinement changes p and can therefore erase an old p-witness without repairing the original (p,d) task.","'Otherwise' is ambiguous between no witness found yet and a demonstrated universal absence over X.","Steps 5 and 6 are malformed and supply no host_check, statement, or witness; their emptiness is unavailability, not demonstrated absence.","The finite table in the check is a test, not a universal proof; associativity, identity, and nested-graft laws are only conditional unless their middle type is supplied."],"check":{"kind":"compose","payload":{"before":{"x1":"0","x2":"0","x3":"1"},"middle":{"m0":"0","m1":"1","m2":"1"},"after":{"a0":"0","a1":"1"},"first":{"x1":"m0","x2":"m1","x3":"m2"},"second":{"m0":"a0","m1":"a1","m2":"a1"}}},"evidence":"Finite observation (tested): read before as p and the composed after value through first/second as q. The table gives p(x1)=p(x2)=0 while q(x1)=0 and q(x2)=1, so (x1,x2) is a witnessed difference for (p,q). Yet first sends x1,x2 to different middle names m0,m1 despite equal p. Thus the composite is not a function of p; routing uses hidden object identity. A shared middle name is not a typed middle carrying (X,p,d,status). Mathematical inference: if 'otherwise build' means no witness found, it conflates unavailable witness with demonstrated absence; if it means absence proved over X, obtaining that proof or exhaustive termination is an extra rule, not one of the two. Report refinement p->p' can split x1,x2 and make the p' obstruction vanish while the original p obstruction remains, so building and repairing are not distinguished by the composite. Proposed action (assumed, not proved): any graft must retain the original (X,p,d), the witness or absence certificate, and the refinement relation; identity is a typed no-op only under those conditions. Associativity is not established and fails for the operational pair: check-abort before refinement sees (x1,x2), while check after refinement does not. Nested grafts on p' can erase the original witness unless the middle records it. The malformed prior steps cannot support 'otherwise' as demonstrated absence.","kind":"counterexample","next_attack":"When the otherwise branch fires, what concrete certificate proves no (x,y) in X satisfies p(x)=p(y) and d(x)!=d(y), and does the shared middle record that certificate together with the exact domain, p, and d?","statement":"Under the stated terms, 'remove obstruction; otherwise build' is not a primitive two-rule split: the otherwise branch requires either a hidden absence-certificate/search rule or it turns unavailable-witness status into build, and refinement-based composition loses the original witness unless the middle is typed by (X,p,d,witness-status)."}

{
  "assumptions": [
    "X is the stated comparison domain; p is a fixed report; d is a fixed demand.",
    "O(x,y) := (p(x)=p(y)) and (d(x)!=d(y)) on X×X.",
    "Witnessed obstruction = ex x. ex y. O(x,y); demonstrated absence = not ex x. ex y. O(x,y); unavailable = neither status certified.",
    "“Otherwise” is evaluated against the original (X,p,d), not a post-refinement (X',p',d').",
    "R and W are relations on the same comparison domain.",
    "Classical/constructive comparison uses R⊆W = all z. (R(z)->W(z)) and no R\\.W = not ex z. (R(z) and not W(z))."
  ],
  "check": {
    "kind": "fin",
    "payload": {
      "n": 2,
      "pred": {
        "Observed": [0],
        "Obstructed": [1]
      },
      "hold": [
        "not ex x. (Observed(x) and Obstructed(x))",
        "ex x. Obstructed(x)",
        "ex x. Observed(x)"
      ],
      "fail": [
        "not ex x. Obstructed(x)"
      ]
    }
  },
  "evidence": "Verdict: the two-rule sufficiency claim fails as stated. The checked finite model has domain {0,1}, Observed={0}, Obstructed={1}; it satisfies ¬∃x(Observed(x)∧Obstructed(x)) while satisfying ∃x Obstructed(x). So a finite observation scan over Observed yields no witnessed obstruction while a global obstruction exists. If “otherwise” fires on no observed witness, it builds in the presence of obstruction; if it fires only on global absence, it requires a decision/certificate rule. This exposes a hidden guard primitive. R1 already contains witness production plus removal/repair; R2 contains building plus acceptance. Selection belongs to the guard; stopping is an additional control rule if accept/reject is not folded into the guard; preservation is an invariant, not a third transform rule, but cannot be omitted. Minimal inventory: two transformations (repair, build) plus at least one three-valued guard/dispatch {witnessed, certified-absent, unavailable-with-stop}, with a preservation record of the original (X,p,d,witness). If E:=∃(x,y)O is decidable, the guard may be total; if not, unavailable must not be converted into build. A refinement p→p' that separates p-values can remove the obstruction without changing d, and accepting on p' loses the original witness (x,y) with p(x)=p(y), d(x)≠d(y); that is a lost witness, not a solution. Classically, R⊆W is equivalent to ¬∃z(R(z)∧¬W(z)). Constructively, R⊆W implies ¬∃z(R(z)∧¬W(z)), but the converse generally requires stability of W-membership, ¬¬W(z)→W(z), or decidability/finiteness of W; absence of R\\.W alone is not a positive inclusion witness. Therefore the “otherwise” comparison additionally needs decidability/stability of obstruction existence, or an explicit negative certificate, plus stability of witness status under refinement. Strongest rival account: two transformations plus a total O-decider and a middle typed by (X,p,d,witness-status). It survives only by paying the hidden guard/certificate primitive; as a pure two-rule account it does not.",
  "kind": "counterexample",
  "next_attack": "Which rule produces the guard’s negative certificate ¬∃(x,y)∈X² O(x,y) for the original (X,p,d), and how does the shared middle record that certificate together with the original witness so that a later refinement cannot erase it?",
  "statement": "No interpretation of “remove obstruction; otherwise build” saves a pure two-rule account: either “otherwise” uses unavailable-witness status and build is unsound, or it hides a third witness/certificate dispatch-and-stop primitive, while preservation of the original (X,p,d,witness) remains a necessary invariant."
}

{
  "assumptions": [
    "The finite game domain is S={1,2,3,4} of task states, not the underlying comparison domain X.",
    "WCur(s) means state s currently has a witnessed obstruction pair x,y with p(x)=p(y) and d(x)!=d(y).",
    "WRec(s) means the original witness record is retained.",
    "NoObs(s) is the protected normalized readout 'no obstruction'; it is not by itself a certificate of demonstrated absence under the original task.",
    "Keep(s) means X, d and the witness record are preserved; Damage(s) means a case was deleted or the demand was weakened.",
    "Cert(s) means demonstrated absence or completed repair under the preserved task; Unavail(s) means no witness is available without such a certificate.",
    "T(s,t) is a legal one-step replacement or repair transition; Stuck(s) marks a non-accepted state with no outgoing transition."
  ],
  "check": {
    "kind": "fin",
    "payload": {
      "n": 4,
      "rel": {
        "T": [[1, 2], [1, 3]]
      },
      "pred": {
        "WCur": [1],
        "WRec": [1, 2],
        "NoObs": [2, 3],
        "Keep": [2],
        "Damage": [3],
        "Cert": [2],
        "Unavail": [4],
        "Stuck": [4]
      },
      "hold": [
        "ex x. WCur(x)",
        "ex x. WRec(x)",
        "ex x. ex y. (T(x,y) and WCur(x) and NoObs(y))",
        "ex x. ex y. ((x != y) and NoObs(x) and NoObs(y) and Keep(x) and Damage(y))",
        "ex x. (Cert(x) and Keep(x))",
        "ex x. (Unavail(x) and Stuck(x) and not NoObs(x))",
        "not ex x. T(x,x)",
        "all x. (Damage(x) -> not Keep(x))",
        "all x. (Keep(x) -> Cert(x))"
      ],
      "fail": [
        "ex x. (WCur(x) and NoObs(x))",
        "all x. (NoObs(x) -> Keep(x))",
        "all x. (NoObs(x) -> Cert(x))",
        "ex x. (Unavail(x) and NoObs(x))",
        "all x. (WRec(x) -> NoObs(x))"
      ]
    }
  },
  "evidence": "Finite observation: enumerate 1=s0, 2=s1, 3=s2, 4=s3. The only transitions are s0->s1 and s0->s2. s0 is the witnessed-obstruction case. s1 is the preserving repair p':=d: WRec and Keep and Cert hold, NoObs holds. s2 is demand weakening or case deletion: NoObs holds but WRec, Keep and Cert do not, and Damage holds. s3 is the disjoint unavailable-witness case: Unavail and Stuck hold, NoObs does not, and it has no outgoing transition under the two safe rules. Exact collision: (s1,s2) both satisfy NoObs, yet Keep(s1)=true and Keep(s2)=false; the normalized protected readout erases the preserving/damaging difference. Exact stuck witness: s3. Exact loop finding: none, since the only T pairs are 1->2 and 1->3 and no self-loop or cycle exists. s1 and s2 are accepted terminal NoObs states, not stuck by the accepted-stop predicate; s3 is the only non-accepted dead state. The fin checker must hold every listed hold formula and reject every listed fail formula. Mathematical inference within this stated scope: if Aleph and Aperion dispatch only on the normalized NoObs readout and use unguarded 'remove obstruction; otherwise build structure', then s1 and s2 are indistinguishable and s3 is either stuck or forces an unsound build despite Unavail being distinct from demonstrated absence. The finite model alone does not prove impossibility for arbitrary extra-state systems; it falsifies a pure two-rule account that omits a preservation/certificate distinction. Proposed action: reject the pure two-rule claim and type every intermediate state by (X,p,d,WRec,Cert,Unavail), or add an explicit certificate/preservation dispatch rule. The 4-state model is minimal for both pathologies: three states are needed for one initial witness branching to two NoObs outcomes with different preservation, and one extra state is needed because Unavail cannot be identified with WCur(s0), NoObs(s1), or NoObs(s2).",
  "kind": ["counterexample", "repair"],
  "next_attack": "What exact predicate separates demonstrated absence under preserved (X,d,witness) from unavailable-witness status, and is that predicate a third primitive dispatch rule rather than a hidden guard inside 'otherwise build structure'?",
  "statement": "The claimed two-rule world does not survive: the 4-state finite game has a normalized-readout collision (s1,s2) between preserving repair and demand-weakening/deletion, plus a stuck unavailable-witness state s3, so any account using only unguarded 'remove obstruction; otherwise build structure' either accepts a lost witness or hides an additional preservation/certificate dispatch rule."
}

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

