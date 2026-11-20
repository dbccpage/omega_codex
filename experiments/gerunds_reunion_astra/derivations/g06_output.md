# G06 — Can the same figure stand out in a different way?

**Conclusion.** Keep G02 as a route P account of one respect of experienced manner. Its starting term is an exercise of distinguishing, not a label applied to an object. Its useful restriction is that selecting a figure does not suffice: the foil must still be given *as that against which the figure stands out*.

I propose changing the foil while keeping the selected figure fixed. On a card with a grey centre, a dark left flank and a light right flank, the question is not just whether the centre looks lighter than the left and darker than the right. It is whether the centre stands out **by its paleness** in one look and **by its darkness** in the other. A rule connecting those judgements would say something about manner. A table that merely computes which patch is lighter would not.

## 1. Frozen claim

G02 §1, **route P**:

> The interpretive proposal is that preserving *which aspect stands out while the other is still given* preserves a respect of **how** the distinction is present.

- **ASSUMED — PHENOMENAL STARTING TERM.** The target is *this distinguishing, thus*. A handle can refer back to its exercise. Neither writing the handle nor renaming it supplies the exercise, an enduring owner, or the object of a purported description.
- **PROVED — STRUCTURAL RESULT, given G02’s terms.** At each of two exercised sites \(u,v\), let \(p_u,p_v\) be the figures of their locally warranted figure/foil pairs. For a bijection \(f\) fixed independently of prominence, the accents are concordant along \(f\) if \(f(p_u)=p_v\), crossed otherwise. This is comparison of pointed two-element sets. Two crossings cancel because two exchanges restore the first role, but, as G03 stresses, only if the middle pair and its exercised warrant are the **same** in both comparisons. Identical middle reports do not suffice.
- **ASSUMED — BRIDGE CLAIM.** The asserted connection is that this comparison preserves or reverses *one experienced respect*, given both local premises. It does not convey either premise to another reader.

Jeremy supplied the naming target and the reunion with its imaging grant. Sitting and being Jeremy is his **FIRST-PERSON ANCHOR** (**CHECKED** as attribution, not as testimony about the card below). The bound-handle Act/Report syntax was an assistant proposal; the historical Track P proposal is unattributed; the commentary attributed to Claude Fable 5.2 is not repository evidence. The figure/foil rule is G02’s, not Jeremy’s. Jeremy’s objection to AGI and ASI as undefined absolutes is his position about the notions themselves, not merely their certification and not a proved universal theorem.

## 2. Primary-source comparison

**Chalmers.** In [“Facing Up to the Problem of Consciousness”](https://consc.net/papers/facing.html), *Journal of Consciousness Studies* 2 (1995), 200–219, Chalmers distinguishes explaining discrimination and report from explaining experience. His proposed *principle of structural coherence* nevertheless gives structure a positive role: relations within experience can correspond systematically to relations within awareness understood functionally. Neither half should be dropped. A correct selection is not yet an explanation of its experienced manner; equally, a precise constraint on manner need not be worthless because it does not explain why there is experience. Holding one button response fixed is not holding fixed everything Chalmers means by awareness. The G06 rule below relates judgements **already given experiential meaning**; it is not yet a psychophysical law.

**Vervaeke.** The particular talk is unidentified and **NOT_INSPECTED**. I use only the meaning supplied in the notes: attend to *how the distinguishing is exercised*, rather than assigning another property to the thing distinguished. I do not attribute the figure/foil rule, the card example, or a quotation about them to Vervaeke.

**One mathematical comparison.** [Albantakis et al., “Integrated information theory (IIT) 4.0,” *PLoS Computational Biology* 19 (2023), e1011465](https://doi.org/10.1371/journal.pcbi.1011465), starts from phenomenological requirements, formulates physical postulates and proposes an identity with a cause–effect structure comprising distinctions and relations. Its account of particular character is not simply a scalar information score. Conversely, an IIT distinction is not thereby an exercised G02 distinction. No substrate in a state, transition law, or correspondence between its causal relations and the experienced foil has been supplied here. Two looks having the same saved image is no test of IIT’s identity claim.

## 3. Proposed strengthening: change what the figure stands out against

Admit a **finite test display**, not an inventory of what exists. Register left \(\ell\), centre \(c\), and right \(r\) by slot before either look. The task is to try to pick out the centre against one flank and then against the other, on the unchanged achromatic card. Entry is by the task and the local premises below, **not** by first checking whether the predicted accent occurs.

**ASSUMED — PHENOMENAL STARTING TERMS.** Distinguish three judgements about a look \(u\):

1. \(F_u(b)\): the centre stands out with \(b\) still given as its operative foil, **rather than the other registered flank**. The other flank may be visible. A cue to use \(b\), or failure to mention the other flank, does not establish this. If both act jointly as foil, this single-foil premise is unavailable.
2. \(x\prec_u y\): \(x\) looks darker than \(y\) in that look. This is a comparative appearance, not a photometer reading. It can be discernible without paleness or darkness being what makes a patch conspicuous.
3. The **tonal accent** of the centre: it stands out *by its paleness against this foil* (\(+\)) or *by its darkness against this foil* (\(-\)). The question is what is conspicuous **in the look**, not which patch one can correctly rank. A centre conspicuous only by its outline would give a substantive rival answer. Not being able to make the judgement gives no answer.

These are conditions for describing one exercise, not instructions to concatenate three looks. If inspecting the foil makes it the figure, the later inspection cannot be used to fill in a missing premise about the earlier look.

**CONJECTURE — BRIDGE CLAIM within P.** In this fixed comparison task, when \(F_u(b)\) and a strict comparative appearance are both warranted, the centre’s prominence has the tonal polarity predicted by
\[
\widehat a(u)=
\begin{cases}
+ & b\prec_u c,\\
- & c\prec_u b .
\end{cases}
\]
The formula defines the **prediction**. It does not define the experienced accent to be whatever the formula returns. The added claim is that what makes the centre conspicuous in this respect follows its apparent lightness *relative to the operative foil*. It need not change apparent material colour or cease to be conspicuous in other respects.

**PROVED — STRUCTURAL RESULT, conditional on the comparison terms.** With the figure fixed, substituting a foil on the same side of it in apparent lightness preserves the predicted polarity; substituting one on the opposite side reverses it. This follows by the two strict-order cases, without a lightness scale or a measure of prominence. Thus the proposal does **not** give every newly named foil a new manner. If the bridge holds, the side of the comparison, not the name or numerical shade gap, constrains one respect of manner.

## 4. Worked example: one card, one public answer, two foils

Stipulate two possible exercised readings for this test. In **each** look grant \(\ell\prec_u c\) and \(c\prec_u r\); the file does not establish these premises. Store the shade codes in slot order (`00` dark, `01` middle, `10` light), then the public selection (`00` left, `01` centre, `10` right). The decoder splits the byte into four two-bit words and renders the three stipulated levels and the selection. Slot correspondence is unmirrored and fixed beforehand.

| Source case | Saved byte, grouped by field | Local figure/foil premise | Predicted accent |
|---|---|---|---|
| \(u_\ell\) | `00 01 10 ; 01` | Centre stands out against left | \(+\): by paleness |
| \(u_r\) | `00 01 10 ; 01` | Centre stands out against right | \(-\): by darkness |

The centre is selected in both. This is **not** a G02 crossed comparison: slotwise alignment does not even carry the first exercised dyad onto the second. The new claim concerns the centre’s tonal accent across that change of foil.

**REFUTED — STRUCTURAL RESULT on these two cases:** the saved byte alone determines \(\widehat a\). A decoder on that byte would have to return both signs on the same input. This is exactly failure of constancy on a report fibre, not a new gerund theorem. For the task of recovering the **predicted sign** on these two stipulated cases, with an unrestricted truthful side encoder, a shared table and *only worst-case fixed side width priced*, zero side bits fail and one suffices: encode which flank was operative. This does not pay for obtaining a truthful bit. Without the stipulated appearance orders, that bit need not even settle the prediction.

At reunion, hold her replay-reading fixed with the left flank as foil. Agreement of predicted polarity then depends on which source case obtained. The same byte supplied as a literal, with no originating page-reading in that instance, supplies **no source premise**, not an opposed polarity. A truthful telling could inform her about his look; an inaccurate telling could itself occur. Neither telling makes her participation in reading it participation in his look. The file-only inference is **NOT_DERIVABLE_UNDER_STATED_TERMS**; failure through every possible report has not been shown.

**Physical scope of the replay — ASSUMED inputs; PROVED conditionally — PHYSICAL BENCHMARK.** Reuse the stationary benchmark, not as a foundation. For \(\tau_i(t)=N_i t+\beta_i\) and fixed path delay \(\mathcal T\), planet reception at \(t_1,t_2\) samples ship emissions at **\(t_1-\mathcal T,t_2-\mathcal T\)**. The ship must emit over that retarded interval. Substitution gives \(\tau_M^{\rm emit}=R\tau_P^{\rm receive}+\delta\), with \(R=N_M/N_P\) and \(\delta=\beta_M-R\beta_P-N_M\mathcal T\). Two planet-hours of **dwell** span 40 Julian years of emissions in V (\(R=175{,}320\)) or 40 hours in H (\(R=20\)); the offset selects which emissions. Reunion elapsed times are \(2\,\mathrm h+T_P\) and \(R(2\,\mathrm h)+T_M\), with her travel-leg time and his elapsed time during those legs retained separately. A formal reversed route is not backward aging.

For example, one uncompressed card byte per ship-second, aligned slots, adequate storage and a noiseless channel of \(8R\) payload bits per **planet-clock second** suffice to receive those frames during dwell. This preserves the coded distinctions, not an entire life. There is no receiving-time floor of the elapsed source years. Any capacity bound must price distinguishable received transcripts, including informative arrival times, silence, endings and other ports, or fix those independently of content.

## 5. Unity, participation, and the alternative

**PROVED — STRUCTURAL RESULT in the card model.** Take the global image record to be precisely the ordered triple of shade codes. Its three disjoint single-slot restrictions reconstruct it uniquely by concatenation, though their overlap graph has no edges. Existence is a nonempty completion fibre; uniqueness is a singleton fibre; connectedness concerns the chosen incidence relation. Indecomposability needs a class of allowed splits. None gives the felt togetherness of figure and foil: their being given together was a **local premise**. A shared description does not individuate a look. One unit here is one undecomposed exercised instance under the stated decomposition, not a quantity of presence. Alpha-renaming does not repeat it, scope order is not physical time, and matching accents give no criterion of personal or experiential continuity.

A blank seen as a gap is a presentation of absence. A complete button log can establish absence **of a press in its window**. A missing frame leaves evidence missing; a recorded abstention is a positive report. None establishes absence of experience.

**Serious alternative U — CONJECTURE, BRIDGE CLAIM.** Give a local occurring distinction priority **in the order of specification**, before instrument or phenomenal interpretation, not priority in physical time. U can supply a testable role for a foil: hold the centre fixed, replace one flank at a time by the centre’s level, and ask which replacement changes a specified response \(g\). For \(g(s)=[s_\ell<s_c]\) on the ordered card codes, only replacing the left flank changes the response. The sensitive port is forced **given that law**; it is not selected by the spelling of its name. This gives U something P does not require: a way of identifying a contrast partner by an operation. But erasing the warrants from the two P cases retains the same codes and selection; it does not supply \(g\). Even after choosing \(g\), *sensitive to replacement* is not yet *still given as foil*. That identification is owed.

Route D would have to justify a phenomenal identification from terms not already given experiential meaning. A richer causal account is not refuted by the byte collision. The two cases hold a file fixed, not all possible causal terms, and are not evidence of actual philosophical zombies.

## 6. Terms and reuse ledger

| Terms | Admission and contribution |
|---|---|
| Exercised distinguishing, scoped handle, undecomposed site | **CHOSEN** from G02. Same-site reference is **FORCED_FROM(instantiated block, binding)**; occurrence is not forced by syntax. |
| Registered slots, independent alignment, fixed task | **CHOSEN** finite host. Keep figure and public answer fixed without making the card the foundation. |
| \(F_u(b)\); same-look comparative appearance \(\prec_u\) | **CHOSEN** experiential terms. Identify the operative foil among two rivals and which of the pair looks darker; neither follows from the cue or shade code. |
| Paleness or darkness as the way the centre stands out | **CHOSEN** experiential starting meaning. The sign prediction is **FORCED_FROM(operative foil, strict apparent order, sign convention)**. Identification with that experienced accent is **OWED**; the bridge is conjectural. |
| Byte, codebook, decoder, side encoder, width cost | **CHOSEN** for the record task. The one-bit result is **FORCED_FROM(two-case fibre, predicted-sign target, fixed-width coding class)**. |
| Stationary spacetime, worldlines, path, clock origins, travel terms, sampling epoch and receiving clock | **CHOSEN** physical calibration for the replay only. Rate **scale** is **FORCED_FROM(lapses)**; **offset** is **FORCED_FROM(origins, scale, path delay)**. General tally-to-time calibration is **OWED**. |
| Common dynamical phase; weighting or probability law; action boundary term | Each **OWED** if invoked; none is used. A slot epoch is not a common phase, a sign is not a weight, and reception edges are not action boundary terms. |
| U replacements and response law | **CHOSEN** structural terms. Sensitive port is **FORCED_FROM(replacements, unique response change)**. Identification with an experienced foil is **OWED**. |
| Joint first-person access, fuller felt unity, continuity | **OWED**; not consequences of a decoder, site identity or agreement of polarity. |

**Pinned reuse.** At [`dbccpage/omega_codex`, `40baab7b09c37182eba90b447afddadae48c2daa`](https://github.com/dbccpage/omega_codex/tree/40baab7b09c37182eba90b447afddadae48c2daa), the following anchors are **CHECKED against the supplied inspection**, not a fresh checkout or kernel build:

- `lean4/Reasoning/ReportDescent.lean`: `descends_iff_fibre_constant`; `lean4/SideRecordMinimum.lean`: `side_bits_iff`. These supply the recovery and width mathematics.
- `lean4/OccurrenceLadder.lean`: `WitnessedAt`, `ObservableNow`; `lean4/WitnessedDifference/LocalGlobalObstructionSchema.lean`: `CompleteLocalGlobalSystem`, `global_iff_obstruction_empty`. Retained witnessing and gluing existence answer different questions from exercised presence.
- `lean4/Reasoning/WalkHolonomy.lean`: `tally_reverse`; `dag/next_owed.md`: `OWE-11003`, `OWE-11004`. Formal reversal, physical calibration and phenomenal interpretation remain distinct.

The full checkout, applicable `AGENTS.md` and contribution instructions were unavailable: **NOT_INSPECTED**. The new rule is **NOT_IMPLEMENTED** in this review. Source work used the supplied packets; no external tool run, delegated model call, pilot, build, claim allocation or repository change. Spend, elapsed time and runtime configuration: unavailable.

## 7. Strongest objection, verdict, and next action

**Strongest objection.** Even granting that the centre stands out against the left and looks paler than it, the centre might stand out **only as a bounded shape against that flank**. The shade ordering could be plainly visible without paleness being the manner of prominence. That would be a countercase to the proposed bridge *under its own entry terms*. Merely finding the centre’s intrinsic grey unchanged would not be a countercase; merely failing to answer would not be one either. A further difficulty is that asking what makes the centre conspicuous may change the look one intended to examine.

**Verdict: KEEP the local P articulation; HOLD the tonal bridge as a conjecture.** The prediction restriction is proved on paper. Its phenomenal identification and actual access to the requisite same-look judgements are **NOT_PROVED**. Presence was admitted, not derived. If “by its paleness” has no use independent of computing “paler than the foil,” collapse the addition to ordinal comparison and report descent.

**One bounded next action:** give Jeremy the fixed-card vignette on paper and ask one question: *With the darker flank still given as the foil, can you distinguish the centre’s standing out by its paleness from its standing out only by its outline, without having to make a different look or infer the answer from the shade order?* Allow “no same-look judgement warranted.” This reviews the meaning of the proposed distinction; it is not a pilot or a request to certify anyone else’s experience.

### Executive handoff

Keep naming as an exercised distinction. G02’s figure/foil comparison already requires something a correct selection need not supply: the other aspect must still be given as foil. G06 holds the selected centre fixed and changes the foil. It predicts that a centre standing out against a darker flank comes forward by its paleness, and against a lighter flank by its darkness.

The mathematical restriction is exact: predicted polarity changes only on changing sides in the apparent shade comparison. The experiential claim is not exact by stipulation. A centre can look paler while standing out by its outline; if those judgements are available in the same exercise, the proposed bridge fails there. A faithful file can preserve every specified shade and button choice without settling even the prediction, much less transferring the original participation.

The remaining question for Jeremy is whether *how the centre stands out* can be distinguished in the look from *knowing which shade is lighter*. No new decoder, presence theorem or repository implementation is needed to pose it.