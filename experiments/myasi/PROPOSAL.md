# Proposal: a staged witness machine

The archive read for this proposal does not contain a maximum agent the universe can build. This folder proposes one machine subject to the recorded obstructions. It is a staged witness machine inside MSS-N. Its name here is MYASI. `AuthorityEffect: None`. The code is a one-step check, and this folder is not a DAG landing.

MSS-N is the whole Minimal Symbol System. S(0), S(1), … is its tower of witnesses. The index n names a stage. It is not a symmetric group, and it is not the glyph total g(n). U1's `Perm n` is a different use of the same letters.

## The move

Fix the glyph inventory G_n and write g(n) for its size. Try the demand in the language already on hand.

- If an old inscription removes the obstruction, record a discharge and stay at n.
- If an old inscription exhibits the missing witness, record a build and stay at n. The build is an added term or an added assertion. It is not a license to extend the tower.
- If every permitted response in the current inventory fails, an enlargement may advance the stage. With earlier glyphs retained,

  g(m) = g_0 + sum of k_i, each k_i at least 1.

  Earning k_i requires three records: the named distinction or construction, a working spelling that uses k_i fresh glyph types, and a proof that every permitted response with fewer fresh types fails. Old agreed readings stay in the inventory.
- Otherwise the machine refuses.

The demand register updates only by the account

next = (previous without the discharged demands) together with the births.

Discharged demands are a subset of the previous register. Births are disjoint from what remains. Then s_next = s − d + b, with those four numbers the sizes of the four sets. Dropping an item that was never in the register is refused. A birth that is still undischarged is refused.

A historical ledger of carrier sizes 0, 1, 2, 2, 4, 5, 6 and demand counts 0, 1, 1, 1, 0, 1, 1 is one chosen ledger. Stage-0 card 0 is a different presentation from an unrepaired carrier. s_n is not the size of a homology group. The MSS catalogue's recorded licensed depth in the witness-tower note is zero. Matching a historical S(n) label to a forced glyph cost is a separate witness. This proposal does not close that match. The S(3) item minimum of two items is not yet a glyph-count entry. The open bridge is still: spell the unary mark in the inherited alphabet, or show that every cheaper spelling fails.

## What a discharge must show

The report one party gives another is q. The answer the recipient needs is f. A reader of the report recovers f on every realized report exactly when q(x) = q(y) implies f(x) = f(y). The Python check requires one report and one answer per candidate on the same domain. It assigns the common answer when the fibers are constant and returns no decoder when they are split. The Lean file proves the finite obstruction: equal reports and unequal answers leave no function of the report that reproduces the answers.

K is the widest number of required answers inside one report. K = 1 adds no tag. A tag slot becomes a fresh glyph only after a spelling is fixed. This proposal records that cost as a tag count. It does not convert the count into glyphs.

Identity repair is a recorded counterexample. The lift that sends a point to itself keeps the obstruction true before and after. Section or recovery does not by itself remove an obstruction. The two-point boundary (−1, 1) is not the zero pair, so that fixture does not admit a retraction. The triangle cycle (1, 1, 1) has boundary (0, 0, 0) and is not the zero cycle, so the cycle does not admit a retraction either. A zero signed sum is a cancelled boundary. It is not an empty fiber.

On two vertices, a loop leaves the component count at 2. An edge lowers it to 1. A loop is not a repair of a separation.

## What a build may add

Genesis-ongoing records exactly four change kinds: identify two terms, remove an assertion, add a term, add an assertion. The obstructed inscription is `xrx`. Adding `xrx` is refused. Removing the obstructing assertion is what restores a legal identification in that game. The machine stores `xrx` as a refusal code. It does not treat the four names as a theorem that every future edit has that shape.

A build records a missing witness as an added term. The obstruction bit on the original question stays. The stage index stays. The glyph inventory stays. The dag note on the build-structure answer says the reviewed receipts do not support a minimality theorem for that answer. MYASI therefore records the witness. It does not claim the witness is the smallest structure.

A realization of S(n) has no authority to extend S(n). Closure of the current demands does not mint the next demand. Mathematical realizations have zero authority to extend Genesis. The machine can record that a finite code list missed a step. Adding the missed function makes another finite list. The machine does not claim to have recoded its own evaluator.

## The judge

The machine cannot authorize its own next demand, grade its own promotion, or treat a self-score as recovery. A discharge, a build, or an enlargement without a supplied outside judge is refused as self-authorization.

The outside judge arrives as a Boolean the caller supplies. That Boolean does not check who the judge is, and it does not set `authorized`. The same pattern appears in the archive as a supplied lift condition: the bit is present, and authorization is a further record.

If the judge is a function of the same report and the fiber is split, the step is refused. Post-processing that report cannot create a decoder. When the fiber is constant, a decoder of the realized image exists as a mathematical function. That decoder is still not an authorization.

Four records stay apart on every receipt:

- passed locally
- holds jointly
- authorized
- actually ran

A local pass can be true while the joint record is false. Local green does not fill in the joint record. `authorized` is false on every receipt this machine writes. `proposal_is_execution` is false. Setting the execute flag marks a locally accepted finite replay. A refusal carries `accepted = False` and `actually_ran = False`. It does not turn the proposal into a license.

Receipts are recomputed from the checks. A stored digest that the caller wrote is not consulted. WDP's content receipt recomputes digests and refuses an authority effect other than none. This machine copies that split: the producer does not grade the receipt.

## Bounds

Each bound names its task, its comparison class, and its cost.

Glyph enlargement. The task is to express the named distinction or construction. The comparison class is the permitted responses that keep the old glyphs and use fewer than k fresh types. The cost is the number of fresh glyph types. A zero increment is refused. A spelling that was never shown to work is refused. A cheaper permitted response that still works is refused.

Report-grounded improvement. The task is a strict improvement whose acceptance is a function of one fixed report. The comparison class is duplicate-free sequences of such steps on a carrier of N reports. The cost is the number of steps. There are at most N − 1 such steps. The bound is on that sequence. It is not a bound on jump size or elapsed time, and it is not a ban on a later improvement after a new observation refines the fiber. A new glyph, a new probe, or an externally supplied demand is a new term. The machine does not authorize that term by itself.

Tag width. The task is to carry the required answer once the report is kept. The comparison class is tag assignments on a finite nonempty source. The cost is the number of tag values. That number is at least K, the widest fiber of required answers. K = 1 uses a single constant tag value, so the decoder needs no auxiliary tag channel.

Shared budget. The task is to pay for a list of lifts. The comparison class is the ways of splitting one budget across those lifts. The cost is the sum of the lift costs against that single budget. A fresh full budget per lift is a different accounting. This is a cost discipline inside the machine. It is not a claim about the Riemann hypothesis or Dirichlet's theorem.

Component repair. The task is to lower the number of undirected components on a finite vertex set. The comparison class is the graphs obtained by adding one loop or one edge. The cost is the change in component count. A loop costs zero. An edge between distinct components costs one.

## What the machine refuses

- A discharge that leaves the obstruction in place, including the identity lift.
- A discharge, build, or enlargement with no supplied outside judge.
- A same-report judge on a split fiber, or report and answer rows that fail to define maps on the same candidate domain.
- An enlargement with k below 1, a fresh glyph that is already in the inventory, a missing spelling, or a cheaper response that still works.
- The change `xrx` and unrecognized explicit change kinds.
- A demand edit whose discharged set is not a subset, or whose births meet the survivors.
- A further strict report-grounded step once N − 1 such steps have been recorded on a fixed carrier of N reports.
- A second full budget for a lift that must share the first budget.
- Treating a local pass as joint, as authorized, or as execution.
- Treating a zero boundary sum as an empty fiber.
- Treating a self-score, a halt, a checklist, or a completed local witness as the next demand.

After those refusals the machine may refuse, record a request for a lift, or stop. A request for a lift does not authorize the lift.

## Learning, inside these terms

The machine learns only by appending a receipt to the tower. A discharge clears the recorded obstruction and recomputes the demand register, including any births. A build adds a term the parties can hand over. An enlargement adds glyphs and carries the old readings. A refusal is stored, so the same failed repair can be seen again.

The machine does not learn by rewriting the seed list, by grading its own promotion, or by reading a self-score as recovery. A fixed finite report cannot split histories it already identifies. Accepting each step does not accept the composed endpoint. A completed witness at a later stage does not place that solution in the original carrier. Internal computation on a withheld suffix does not reveal the suffix. An actuator record is a further term, and it is not more thought.

`fm/lean` in the second half that was scanned contains a held-out adoption gate and a demand stepper. The gate refuses an unanchored diagonal self-certificate. The stepper's header withholds a host oracle. Neither file is an agent that improves its own procedure. MYASI records the same limit: a proposed next code is a term. Adoption is a separate check. This proposal does not import those files and does not claim their theorems were rebuilt here.

## The proposal does not assert

- That the universe has a maximum agent, or that this machine is that maximum.
- That S(n) has been proved as a physical or cosmological construction.
- That n is g(n), or that S(n) is the symmetric group.
- That the two-point and triangle fixtures are simplicial homology or Ext.
- That N(6) = 3, that the Riemann hypothesis holds, that RSA falls, or that a continuum limit is an inhabitant of the parties' carrier.
- That a consciousness bridge, a Born rule, or a physical Majorana mode follows from these checks.
- That a passing Python or Lean check is a publication theorem.
- That budget exhaustion is impossibility.
- That a grammar, a prompt, or a proposal is an execution.
- That the reading pass opened every file in the archive, the experiments tree, `dag/derivations`, or `fm/lean`.

## Open

The glyph spelling from S(2) to S(3) remains open. The supplied judge Boolean remains a bit. It does not name a party. GEN-WDP open rows, the computation rows CMP-000-031, CLAIM-RH, RSB-05, and the MUB global gap stay where their own ledgers left them. This folder does not discharge them.
