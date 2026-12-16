# Locating an inconsistent assertion in a chain of translations

Three desks independently translate a binary judgment between the same two vocabularies. Each desk reports two comparisons, one going into its local vocabulary and one going out. Comparing the six reports can locate a faulty desk without deciding which of its two reports failed. An additional trusted comparison costs one lookup if requested after the discrepancy, or three lookups if a fixed panel must cover all discrepancies in advance.

## What the transcript contains

Give the shared endpoints hidden bits s and t and the three intermediate desks hidden bits m₁, m₂, m₃. A compatible six-entry transcript gives, on each path i, the pair (s XOR mᵢ, mᵢ XOR t). Either every entry is correct or exactly one reported entry is flipped. The auditor gets all six reports and knows their addresses. The bits, including endpoint orientations, are otherwise unrestricted. A flip models a single disagreement with the common assignment. Its cause is outside the transcript.

XOR each pair. All three path sums should equal s XOR t. With one flip exactly one sum differs from the other two. The majority identifies the correct endpoint parity and the exceptional path identifies the desk. Agreement of all three rules out a single flip on these terms. This follows the balance criterion for signed graphs. Along a path each interior orientation occurs twice and cancels. [Harary on balance](https://doi.org/10.1307/mmj/1028989917)

For any transcript with an exceptional path there are compatible explanations with either entry on that path faulty. Start from one such explanation, toggle its midpoint orientation and exchange the proposed faulty edge. The two predicted true entries on that path both toggle. Flipping the newly accused entry restores the same two observed reports. All other reports and endpoint parities are preserved. Thus even high confidence in the majority parity supplies no warrant to blame one of those two comparisons.

## The price of attributing the discrepancy

Permit an independent instrument to read the true incoming comparison s XOR mᵢ at a named desk. The lookup is reliable, addresses stay fixed and it draws on evidence independent of the six reports. After the exceptional desk is known, a single lookup there resolves the two explanations: disagreement implicates the incoming report, agreement the outgoing report. The indistinguishable pair proves that zero lookups cannot suffice. A fixed panel of such lookups, scheduled before seeing the transcript, must cover all three desks. If it omits desk j, toggle that desk's midpoint in the construction above. Every lookup on the panel stays identical. Three fixed lookups suffice by the same decoder.

The three paths matter. With only two disagreeing path sums and unknown endpoint parity, either path could be exceptional. With two flips on the same path in the three-desk system its sum can again agree with the others. A missing trusted instrument or a correlated comparison error changes the audit's force. The finite replay enumerates all 32 hidden assignments, six possible single flips and the clean transcript for each. It groups indistinguishable inputs and tries every fixed panel.

The earlier assertion study separates a warranted report from claims about the process that produced it. This extension supplies the missing measurement in a network of translations and prices the difference between prior and responsive inspection. Neither the bad edge nor the actor's intent can be inferred solely from a fluent assertion. [Assertion manuscript](../008_compressed_assertions_and_epistemic_integrity/paper.md) · [Process-witness edition](../008_compressed_assertions_and_epistemic_integrity/editions/0.2/README.md) · [Finite checks](../../../../code/rust/cognitive_warfare/tests/actor_records.rs)

## Companion reading

The circulation audit provides a documentary example of a shared source. A second publication can transmit the same observation faithfully without supplying an independent check of the underlying claim. [What must travel with a claim about intelligence?](../010_circulation_and_shared_warrant/paper.md)
