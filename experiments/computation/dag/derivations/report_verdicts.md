# When must the engine leave a report unresolved?

AuthorityEffect None

## Statement

Suppose four proposals produce two reports. The first report occurs once on a valid proposal and once on an invalid proposal. The second occurs on two valid proposals. A procedure may safely authorize the second report. It must leave the first unresolved if both authorizations and rejections must be sound. Of the nine possible two-report policies, exactly two meet those terms. They return either (unresolved, authorized) or (unresolved, unresolved).

## Holds On (Terms)

Supply proposals, a report function \(r\), a Boolean validity predicate \(v\), and a policy from reports to the three verdicts in Omega Codex’s `Terminal.AuthorizationTerminal`. Authorization is sound when every authorized proposal is valid. Rejection is sound when every rejected proposal is invalid. A policy is closed when it always issues a verdict other than unresolved. For label \(y\), write \(V_y=\{v(x):r(x)=y\}\). A strongest policy can be computed from two exact presence bits saying whether true and false occur in \(V_y\). Exhaustion supplies those bits for the finite fixtures. Computing them for an arbitrary program remains a separate task. [Source definitions](../../../../fm/lean/math/Computation/AuthorizationBoundary.lean) · [Local Lean extension](../../lean/ComputationReview/ReportVerdicts.lean)

## Discharges / Extends

| Values attained at a report | Sound choices | Most that can be decided on attained proposals |
| --- | --- | --- |
| Valid only | Authorize or leave unresolved | Authorize |
| Invalid only | Reject or leave unresolved | Reject |
| Both | Leave unresolved | Leave unresolved |
| Neither | All three verdicts | There is no proposal at that label |

The local proof uses the original source’s acceptance and rejection predicates. A policy is sound on both sides exactly when, at each label, authorizing rules out any invalid proposal and rejecting rules out any valid proposal. On each attained label a sound policy can abstain or give precisely the strongest verdict. We choose unresolved as a default for an unattained label. All three choices there satisfy the same soundness contract. [Five checked lemmas](../../lean/ComputationReview/ReportVerdicts.lean) · [Rust enumeration](../../rust/src/report_verdicts.rs)

Omega Codex DER-189 reconstructs five TFQM modules at revision `fdf9bbd6e793378f2fb11b0fc715c0a7fa3e1b4d`. The full 790-line source makes five distinctions.

* Lines 1–163 establish report factorization, the split-fiber obstruction and two one-bit receipts. The positive complete receipt is defined to carry the validity bit.
* Lines 164–516 analyze authorized, rejected and unresolved; the acceptance bit decides exactly given acceptance soundness and completeness. A class-relative no-decider result requires a supplied class, the no-decider premise, and membership of the acceptance bit. Eleven countermodels test omitted hypotheses across three statements.
* Lines 518–627 use two site labels. Relabeling cannot affect authorization in this model because its definition reads only the report and validity fields. The four finite configurations demonstrate that fact.
* Lines 629–709 give different validity and terminal policies over the same XOR primitive. Both extensions use only the carrier type. Deriving a policy from the mark would require another construction.
* Lines 711–790 show that a decision descends to the residual quotient exactly when validity is constant on its zero-equivalence classes. The constructive direction uses `Quotient.lift` with the constancy proof. The collapsed Boolean example violates constancy. [Omega source](../../../../fm/lean/math/Computation/AuthorizationBoundary.lean) · [Receipt and declaration index](report_verdicts.json)

## Counterexamples / Excluded Scope

Always leaving reports unresolved is sound on both sides even when no total report-only decision exists. Returning false from an acceptance-bit test can mean either rejected or unresolved. A class of allowed deciders may even be empty, which makes a no-decider premise vacuous while a finite policy still decides validity outside that class. The identity report gives mathematical access to the original validity function; an executable procedure for a proposed validity specification needs its own construction. The site fixtures supply neither a physical observer nor a trust rule. [Projection paper comparison](projection_obstruction.md) · [Halting obligation](cmp-012.md)

## Lean / Rust / Receipt Pointers

The historical Lean 4.33 receipt checks 52 source declarations. Forty-eight use no axioms and four quotient results use `propext` and `Quot.sound`. The source imports `ZeroEquivalence`, which imports `PrimitiveDifference`. The receipt binds all three modules. The local replay compiles those pinned source bytes and imports the resulting authorization module before checking five new lemmas. Rust enumerates all sixteen maps from four proposals to two report labels, all sixteen Boolean validity tables, and all nine policies, for 2,304 combinations. [Replay](../../code/claims/report_verdicts.py) · [Exact evidence](report_verdicts.json)

These results connect [relative binary naming](cmp-004.md), [continued use of a report](cmp-008.md), [halting](cmp-012.md) and [the engine loop](cmp-027.md). To use the strongest policy in the engine, give a representation of proposals and prove how the engine obtains both presence bits for every report on its stated domain.
