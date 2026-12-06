# Interpretation attacks on the chromatic report theorem

Target application: agents evaluating proposals and authorizing actions, with agreement on an answer kept distinct from identity of the actors.

Theorem under test (used exactly as stated, not re-proved):

- Faithful task-independent reports, decoder told the task: minimum number of report values equals the chromatic number of the conflict graph. An edge exists iff two vertices co-belong to one task and their required answers differ.
- A refinement whose value determines an old report r needs at least the sum, over fibres of r, of the chromatic numbers of the induced subgraphs on those fibres. That number is tight for a flat alphabet.
- Keeping a separate copy of r and sending a tag needs only max fibre chromatic number many tag values.

Vertices are evaluation instances, not agents. A report value is not an actor id unless the required answer is defined to be an id.

Verdict up front: S1-S3 and S5 do not break the theorem. They break slogans that mis-apply it to authorization. S4 breaks only the application that drops the hypothesis "decoder told the task". No scenario forces one report value per agent.

---

## S1. No disagreement edge: one value is enough. Identity is another task

Setup (2 agents, 1 proposal):

- Vertices: V_A = (A, P), V_B = (B, P).
- Task Auth = {V_A, V_B}. Required answers: both YES. (The authorization consumer needs that bit.)
- Conflict graph: no edge, because the co-members' required answers are equal.
- χ(Auth graph) = 1. One report value, call it •, on both vertices.
- Decoder told Auth maps • to YES. Both evaluations are recovered. The bit is authorized as YES.
- |agents| = 2 is not a lower bound. The report does not name A or B.

Different task, same vertices:

- Task Id = {V_A, V_B}. Required answers: "A" and "B", which differ.
- One edge. χ = 2. Two report values are necessary for Id, and sufficient (color by the required id).
- Auth's coloring is not a coloring of Id. Adding actor identity adds an edge the bit-task does not have.

Does not break the theorem. The false slogan it breaks: "a faithful authorization report needs one value per agent" (and the nearby slogan "recording the bit identifies the actor").

Boundary: if authorization's required answer is defined as the pair (actor, bit), that is task Id-like, not task Auth. The theorem then correctly demands more colors. That is a change of required answers, not a failure of χ.

---

## S2. Disagreement: two values, still not identity

Setup:

- Same vertices V_A, V_B. Task D = {V_A, V_B}.
- Required answers differ: V_A requires NO, V_B requires YES.
- One edge. χ = 2. Two report values are necessary.
- Assignment: ρ(V_A) = 0, ρ(V_B) = 1.
- Decoder told D: 0 maps to NO, 1 maps to YES.

The later consumer who only needs the answers, and who is told D (so told which vertex is which member), reads the value and gets the answer. The symbols 0 and 1 are not names. Swapping the symbols still works. Naming the actors is supplied by the task argument, which the theorem already gives the decoder, not by a larger alphabet.

Does not break the theorem. The false slogan it breaks: "two values on a disagreement means the report identified the two actors" (and "disagreement cannot be reported without an identity glyph").

What would be a different task: a consumer who is not told which member is V_A. That consumer is outside S2; it is S4.

---

## S3. Retaining an old report: sum for a flat refinement, max for a tag

Four vertices A, C, B, D (four agents on one proposal; only the graph matters).

Coarse report r, already faithful for the coarse tasks:

- r(A) = r(C) = YES, r(B) = r(D) = NO.
- Coarse conflict graph: no edge inside those fibres (A and C agreed on the old yes/no; B and D agreed). r uses 2 values. χ of the coarse graph may be 1 if YES and NO never co-occur with a conflict; r may use 2 values anyway because those were the coarse answers. Faithfulness of r only forbids monochromatic coarse edges. There are none.

Fine tasks add disagreements inside fibres:

- Fine edge A--C (both old YES, fine required answers differ, co-members of one fine task).
- Fine edge B--D (both old NO, fine answers differ).
- No other fine edges.

Induced fibres of r in the fine graph:

- Fibre YES = {A, C}: one edge, χ = 2.
- Fibre NO = {B, D}: one edge, χ = 2.
- Sum = 4. Max = 2.

Flat refinement that determines r: the new value's fibres must refine r's fibres, so colors cannot be shared across YES and NO. Need 4 values, e.g. {Y1, Y2, N1, N2}, with A→Y1, C→Y2, B→N1, D→N2. The map that drops the index returns r. Fewer than 4 cannot both properly color both edges and keep the two fibres in disjoint palettes.

Ordinary χ of the fine graph is 2 (color A,B with 1 and C,D with 2). Those 2 values are faithful for the fine tasks and do not determine r: color 1 sits on both YES and NO. So "faithful for the new tasks" is cheaper than "faithful and still determines the old report". The sum is the price of retaining r inside the new flat value, not the price of the new distinctions alone.

Side channel: keep r (2 values) and send a tag from an alphabet of size max = 2, e.g. {1, 2}: A→(YES, 1), C→(YES, 2), B→(NO, 1), D→(NO, 2). Tag width is 2, not 4. Cross-fibre conflicts are already separated by the retained copy of r; the tag only has to be proper inside each fibre, and the same tag symbols may be reused.

Strict gap between flattening the pair and the sum, still with four vertices (shows "max" is not a flat-alphabet claim):

- Vertices W, X, Y, Z.
- Old r uses three values: r(W) = r(X) = 1, r(Y) = 2, r(Z) = 3. (Coarse answers differed across {W, X}, Y, and Z; W and X agreed coarsely, so r may share a value.)
- One fine edge: W--X. Other fine fibres are edgeless.
- Fibre χ: 2, 1, 1. Sum = 4. Max tag = 2.
- Naive flat encoding of the pair (r, tag) has 3 × 2 = 6 values, which is more than the sum. The sum coloring {1a, 1b, 2, 3} uses 4 and still determines r. So paying max for a tag is category-different from paying 6 flat values.

Does not break the theorem. The false slogans it breaks:

- "Refining a report always costs the sum" -- false when r is kept as a side channel; the tag costs the max.
- "Keeping the old bit is free" -- false for a flat message that must determine r; here the flat price is 4 while plain fine χ is 2.
- "The tag alphabet size max is the flattened message size" -- false; the flatten can be |range(r)| × max, here 6, above the sum 4.

---

## S4. Decoder not told the task: the chromatic formula does not apply

Smallest numbers.

Case A (two vertices, no edge). One agent, two proposals, two singleton tasks:

- V1 = (agent, P1), required answer YES. Task T1 = {V1}.
- V2 = (agent, P2), required answer NO. Task T2 = {V2}.
- They never co-belong, so the conflict graph has no edge. χ = 1.
- With the decoder told the task, one report value • works: told T1, • means YES; told T2, • means NO.
- With the decoder not told the task and given only the report value, • does not determine the answer. At least 2 report values are necessary (YES-token vs NO-token), and 2 suffice.

So the number the formula returns is 1, and the number required under hidden context is 2. The formula's equality does not hold once "decoder told the task" is dropped. This is an application break, not a counterexample to the theorem.

Case B (one vertex, answer not a function of the vertex). Same agent, same proposal record, two hidden tasks that demand opposite bits. There is a single vertex, so the conflict graph has no edge and χ = 1 is the only chromatic number on offer. But there is no single required answer on that vertex. The hypothesis "edge iff co-membership with unequal required answers" is not even defined, because "required answer" is not a function of the vertex until the task is fixed. One report value attached to the vertex cannot encode both bits. Smallest repair outside the theorem: send the task id as well (2 possibilities) or refuse to treat the two tasks as one vertex.

Authorization reading: a report token "YES" with the proposal id stripped does not authorize anything the theorem talks about. The consumer who sees only the token is not the decoder the theorem quantifies over. Smallest witness that people mis-count: they budget 1 value from χ = 1 and ship a context-free token; the actual distinguishing need is 2.

Does not break the theorem inside its hypothesis. Breaks the application that quotes χ when the decoder is not told which proposal or task is in force. Also breaks the slogan "the report alphabet is the chromatic number of the conflict graph" with the "decoder told the task" clause omitted.

---

## S5. The pair (old report, tag) is not a new glyph

Use the S3 side channel: message (r, tag) with r ∈ {YES, NO} and tag ∈ {1, 2}.

Assume pairing is an allowed operation, and {1, 2} is taken from an alphabet already in use (any existing 2-symbol alphabet; it may be a relabeling of {YES, NO} itself). Then:

- (a) More report values. This is the flat-alphabet cost. A flat refinement pays the sum (4 in the balanced S3 example). Flattening the pair pays |range(r)| × (tag size) (4 in the balanced example, 6 in the three-fibre four-vertex example). Those are counts of values of a single symbol, not new primitive symbols.
- (b) More glyphs. Not incurred. The tag symbols are drawn from an alphabet at least as large as the max fibre chromatic number that already exists. No new primitive glyph is required. Calling "(YES, 1)" a new glyph confuses a compound with a generator.
- (c) Richer construction. This is the cost that is actually paid: one ordered pair, plus retention of the old report as a readable component. The theorem's "max tag values" statement is a cost in this category (width of the tag component), not a cost in (b).

The construction mistaken for a new glyph: treating the sent pair as a freshly invented primitive because it distinguishes more than r did. Distinction went up by construction (c) and, if flattened, by (a). Glyph inventory (b) stays put whenever the tag alphabet is already large enough -- here size 2, and max fibre χ is 2, so the existing binary alphabet is enough.

Does not break the theorem. The theorem already separates the sum (flat values that determine r) from the max (tag values beside a copy of r). It never says the pair is a new primitive. The false slogan it breaks: "every added distinction is a new glyph" (and "shipping (old report, tag) enlarges the primitive alphabet").

---

## What the application may still say, and what it may not

May say, on the theorem's terms:

- If the decoder is told the task, the minimum faithful task-independent report alphabet has size χ of the disagreement graph, which can be 1 when every co-membership agrees, and equals 2 for a single disagreeing pair.
- Actor identity is a different required-answer map. It adds edges only where co-members must be told apart as actors. Agreement on YES is not that edge.
- Preserving an old coarse value inside one flat symbol costs the sum of fibre chromatic numbers. Parking the old value in a side channel and tagging costs tag-alphabet size equal to the max, which is a pair construction.

May not say:

- Report values ≥ number of agents.
- A minimal coloring authorizes an action, names an agent, or equates equal colors with the same actor.
- χ still lower-bounds the token when the proposal id is hidden (S4: formula says 1, hidden-context need is 2).
- The pair (r, tag) is a new primitive glyph (S5: it is (c), and only becomes (a) if flattened).

No open mathematical gap inside the stated theorem was found by these five scenarios. The open application question, if any, is operational and outside the theorem: whether a deployed authorizer's decoder is in fact told the task. If it is not, do not budget χ; budget the hidden-context figure (2 in the smallest case above).
