# B_RECIPROCAL · Could one shared act warrant either voice?

**Statement**

“I witness you, and you witness me.” My strongest candidate is one adjustment we keep making together. Imagine we balance a pencil across our fingertips. Either of us can let an end drop slightly. I can feel you catch the change and can let your correction change what I do. You can do the same from your end. The act I am proposing is keeping the pencil balanced together through those changes. Either voice can say the whole sentence. Choosing a person to move first is unnecessary. Fingers, a pencil, time and identifiable participants belong to this example.

**Holds On (Terms)**

| Term | What the two of us still owe |
| --- | --- |
| `T-encounter-alignment` | What fixes *you*, *me* and *this balancing* for each of us? Exchanging the occupants can preserve every recorded motion. We need the alignment relevant to the claim. |
| `T-own-verdict` | What could I feel or do here that would distinguish your present correction from its replacement? What could you use in your own view? Each needs an answer. The two answers can use different signs. A participant may withhold a verdict. |
| `T-act-binding` | Specify a feature of the joint act independently of the sentence we want to prove, then justify why that feature entails each person answered the other here. In the example, each person's actual adjustment must answer a variation attributable to the other. Give the coupling, the alternatives each can test, and the terms on which such responsiveness counts as witnessing. A device can respond to fresh movement. Attending to someone as a person is a stronger reading with an additional burden. |
| `T-voice-exchange` | Exchange who says “I.” Each must still be able to warrant the whole from their own side. Neither acquires authority to report what the other felt. If a claim about shared meaning is intended, specify which meaning each can recognize. |

Here is a positive case to compare with the replay. Suppose the only connection across the gap is a passive contact. From my end I can feel both my own adjustment and a restoring force through the other end following a change I choose. You can do likewise. Suppose we can each establish on our side that, throughout the allowed alternatives, withdrawal or replacement by a recording removes the restoring response. We can then use the felt correction in this balancing as evidence of a present contribution. Calling that contribution *your answering me* still spends two terms: that you occupy the other end, and that a correction of this kind counts between us as uptake. A device hidden at one end attacks the first inference. Two people following separate cues attack the second. Neither participant needs a third person's view to state which comparison would defeat their reading.

**Discharges / Extends**

Conditional on supplied histories, fix the actual exchange h. Let Fᵢ be the histories that look the same as h to party i, using everything available to that party. Let W mean that each answered the other in the aligned encounter. Both can warrant W exactly when **Fₗ ∪ Fᵣ ⊆ W**. This follows on paper by applying `warrantsAt_iff` once to each voice. The intersection answers a different question, what could be warranted by someone given both views together.

For an independently described shared act S, the sufficient test is **Fₗ ∪ Fᵣ ⊆ S ⊆ W**. The first inclusion says each can recognize S here. The second says why S entails both performances throughout the allowed histories. This is the content of `shared_act_suffices`. Choosing S to mean “we both witnessed” simply returns the original obligation. A pencil that stays level gives an independently described feature, but a wind-up mechanism could keep it level too. The proposed repair is to identify the response *by this participant to the other’s present variation* and say how each could recognize that binding. A physical demonstration meeting those terms is still owed.

**Counterexamples / Excluded Scope**

countermodel: Compare the live exchange with a left replay and a right replay. Keep the recorded motion and both affirmative answers fixed. In a left replay only the right person acts here. In a right replay only the left person acts here. Even grant each an accurate sense of their own act. The left person’s live view still permits the right replay. The right person’s live view still permits the left replay.

| History | Left acted here | Right acted here | Both acted here |
| --- | --- | --- | --- |
| Live | yes | yes | yes |
| Left replay | no | yes | no |
| Right replay | yes | no | no |

obstructs: Perfectly matching reports, even with each person's own act correctly indicated to them, do not warrant the whole sentence for either person. In these three histories, W is modeled by both acting here. In a wider comparison both people might act while independently following a metronome. Mutual uptake would then need its own evidence. Pooling the two private indications would pick out the live row in the table. Each party still needs access to enough of the distinction on their own side.

**Test to fight over.** Let either party vary their pressure in a way an earlier recording could not track. Ask what they could recognize when the other adjusts, when a stored trajectory is replayed, and when a responsive stand-in makes the same correction. Repeat from the other side. A fixed recording might happen to fit one surprise variation. As long as that lucky replay is allowed, success in one trial gives no exact warrant. Repeated challenges would need a probability model to support a graded claim. A responsive stand-in presents a further alternative even if every fixed recording is excluded. If the agreed local view is identical in a live case and a substitution that changes W, the warrant fails on that side. If witnessing here includes feeling recognized, let each speak to that experience. Identical movements leave room for different meanings. No trial in this note was performed.

A finite check enumerated the five possible partitions of the three histories for each voice. Of the 25 pairs of views, four let both parties warrant the live claim. Across all eight candidate shared predicates per pair, the two local sound-reader tests plus the binding agreed with the two set inclusions in all 200 comparisons. This checks the table-sized case. The general paper deduction uses the local-view theorem.

**Lean / Rust / Receipt Pointers**

The local-view criterion and the sufficient shared-act theorem have no axiom dependencies in the recorded Lean check. The three replay theorems use `propext`. The pencil example and the union formulation above are a proposed interpretation and a paper deduction. The graph status of `B_RECIPROCAL` is open. [EncounterPerformance](../../../../../fm/lean/EncounterPerformance.lean) · [Original replay receipt](https://github.com/dbccpage/omega_codex/blob/95b0e7495808cd3ae8844a1908a3ac361a0d98f2/fm/lean/spine/verification.json) · [Graph and terms](backbone_v2.json) · [Flat pressure model](../../../../../fm/lean/TwoSidedCorrection.lean) · [Tests of causal authorship and common occasion](../../../../../fm/lean/CorrectionOrigins.lean)

## Original review evidence

The frozen graph names its sibling evidence files and pins their bytes by SHA-256. The derivations include the Lean inputs and kernel outputs. The red-team review gives the independent computations. [Original backbone](backbone.json) · [Bridge derivations](codex_bridge_derivations.json) · [Red-team review](spine_red_team.json) · [Reconciliation](bridge_reconciliation.json)

The paper citations use the path at the frozen source revision `b22e001fd996014edbd541f32450516130f83bb3`. The six cited section headings also occur at lines 30, 58, 72, 97, 111 and 123 in the relocated paper. [Paper at the reviewed revision](https://github.com/dbccpage/omega_codex/blob/b22e001fd996014edbd541f32450516130f83bb3/atlas/archive/000_eschaton/paper.md) · [Current paper](../../../../../atlas/papers/000_genesis/paper.md)

Run `python fm/code/audit_lean_sources.py` at the repository root to verify the hashes and follow the graph’s JSON pointers. The discussion transcript is separately supplied context for the proposals. A holder of the original Markdown can verify it from any location with `python fm/code/audit_lean_sources.py --transcript PATH`.
