# Application: authorization reports

Candidates are vertices. A conflict is an edge: two candidates lie in one task and must give different answers. A faithful report is a colouring, so the minimum number of report values is the chromatic number.

A coarse label splits candidates into fibres. A fused alphabet that keeps the label cannot reuse values across fibres, so its size is the sum of the fibre chromatic numbers. A side channel for that label, plus a tag, may reuse tags, so the tag size is the maximum fibre chromatic number.

Roles: proposal P, agents A and B, clerk decoder; then proposal Q. Candidates are the evaluation records, not the agents. For P, C = {eval_A, eval_B}. The task domain is C.

Task Authorize. Both records say authorize. The only question is the authorization bit, and both must give that same bit. No edge. One report value suffices. The clerk learns the bit and does not learn which agent spoke. Identity is not recovered.

Task Dissent. The clerk must output the answer on each record, and the answers differ. Both records are in the task and need different report values: one edge. Two values are necessary and sufficient. No third value naming an agent is required. The channel already presents the record; the report carries its answer. Records that disagree must be distinguished. Records that agree need not be. Actor identity is not a fact beyond which record, so agreeing records may share a report.

Four records, disagreement only inside P:

- eval_A(P) = authorize, eval_B(P) = deny
- eval_A(Q) = authorize, eval_B(Q) = authorize

Coarse report: which proposal. Fibre P has chromatic number 2. Fibre Q has chromatic number 1. Fusion costs 2 + 1 = 3. Side channel plus tag costs max(2, 1) = 2.

Encoding the values is a separate question from how many are required.

- Paid (a): two values on the dissent edge in P; three if the proposal label is fused into the same alphabet (sum 2+1).
- Not forced: a third value naming the agent, and the fused sum 3 when the proposal label is already a side channel (tag cost 2). On Q the two records share one value.
- False move: treating actor identity as the report value, so A and B would take distinct colours even when their records agree and the task asks only for that answer.
