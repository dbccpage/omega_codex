# Opposition to G34

Reader 2. AuthorityEffect: None. Attack on the assigned claim (`BRIEF.md`, line 12). A cycle on vertices `{0,1,2}` has a written rank change when the face `012` is filled. Python may count edges and faces. The count is not a Lean homology theorem unless the Lean file of this packet proves that count.

## Attack on the count

Shared rows, as a count and not as a homology theorem:

| stage | vertices | edges | faces |
| --- | --- | --- | --- |
| cycle | `{0,1,2}` | `(0,1), (1,2), (0,2)` — three, the edges named `01`, `12`, `02` in `genesis_construction.md`, line 82 | none — zero |
| after filling `012` | the same three | the same three | one face |

The attack claims the face count does not change, because the three edges were already present, or claims the edge count drops when the face appears.

The attack fails if “count” means the number of stored cells. The face cell is new. The three edges remain. A Python assertion of `(edges, faces) = (3, 0)` before the fill and `(3, 1)` after it matches the brief. That assertion is a count of tuples. It does not compute a rank.

The written rank change lives in another document: `genesis_construction.md`, lines 72–105. The table there records rational Betti numbers `(1, 1)` on the cycle and `(1, 0, 0)` after admitting the instance `012`, with signed boundary matrices written out at lines 89–94. The same page says the native homology owner computes the ranks and that the example does not return stored Betti numbers (lines 96–101). It also says the filling changes \(H_1\) as a change of mathematical object, not as a repair that preserves the old question (lines 103–105). Those sentences were opened. They are not a Lean file under `grok/team_4_seam/proposals/G34/`.

So the second attack succeeds against a label, not against the cell count: if this packet’s Lean file does not prove the numerical rank change, the packet must not call the Python count a Lean homology theorem. The brief already requires that label. A prose slide from “we counted one new face” to “Lean proved \(H_1\) changed” is the break.

## Upgrade the packet must not carry

- Homological, beyond the label. Even the written Betti pair is not \(H^1\) of the fixed-carrier repair quotient. That note refuses the label \(H^1\) (`genesis_ongoing_fixed_carrier_bridge.md`, lines 36–44). G33’s identity \(e(x,y)+e(y,z)+e(z,x) = 0\) for \(e = d_0 g\), and the obstruction \(e(0,0) = 1\), are not the cell counts `(3,0)` and `(3,1)`. The monograph costs 0, 6, and 4 are a third sheet (`grok_passes_5_plus_results.md`, lines 15 and 114). Three different finite stories do not become one homology theorem by sharing the vertex set `{0,1,2}`.
- Cosmological. The construction note begins the walk at `Supply "<>"` (lines 78–83) and keeps that supply as a first event in a replay theorem that this packet does not prove (lines 107–119). Filling `012` in a Python counter is not a handover from `<>` to a universe, not E-08’s parties and scale (`grok_passes_0-4_results.md`, line 143), and not the finite report refusal of G31. G40 keeps that refusal unnamed as cosmology. G34 must not donate its face count to that title.
- Institutional. A change in a face count does not set standing, jurisdiction, or appeal. Chapter 15’s packet \((R, J, \mathsf{Perm}, \mathsf{Proc}, \mathsf{Appeal})\) is not a simplex (`witnessed_difference_programme.md`, lines 4874–4886). The construction note’s admission vocabulary is historical text in a frozen-style walk. It is not a live grant, and this opposition does not rename it inside that note.

G39’s five counters are not this pair of face counts. Item cost 2, an open glyph tally, `carrierCard`, a demand example, and a degree index do not become `(3,0)` and `(3,1)` by being written nearby.

## What this opposition does not break

It does not break a Python count of three edges and a face number that goes from 0 to 1 when `012` is stored. It does not require the developer to formalize the boundary matrices at `genesis_construction.md`, lines 89–94. If they do not, the rank words stay outside the theorem label.

The count can stay, labeled as a count. A Lean homology theorem, a cosmological handover, and an institutional reading of the fill cannot.
