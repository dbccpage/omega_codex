# Woland — 000: Omega Engine v0, first excavation

Date: 2026-12-11  
Status: exploratory; no design decisions ratified.  
Scope: initial reading of the March 2026 architecture, not a review of the later Moscow implementation.

## 1. Recovered structure

The v0 textbook proposes five operations:

    Input → Perception → Branching → Healing → Verdict → Trace

The operations organize observation, alternative construction, obstruction repair, evaluation, and memory. The historical document presents them as functors and claims convergence to a cohomological floor. Those mathematical claims are not accepted merely because the architecture names them.

The companion trace/narrative documents describe two presentations of a run: machine-oriented JSONL and a human/LLM-readable research narrative. The motif-mining document proposes learning from recurring failures.

## 2. Candidates to retain

| ID | Recovered idea | Provisional disposition |
|---|---|---|
| V0-01 | Distinguish original input from its perceived representation. | Retain distinction. Perception is a possible source of lost or invented distinctions. |
| V0-02 | Generate and retain alternative candidates. | Retain mechanism; no physical many-worlds interpretation or probability weighting required. |
| V0-03 | Locate and repair an obstruction. | Retain goal; also allow a change of representation or new structure. |
| V0-04 | Separate proposing a result from checking it. | Retain distinction. A model's assessment is not automatically a checked verdict. |
| V0-05 | Preserve successful, failed, and unresolved attempts. | Retain. Test whether a single underlying record can support distinct machine and narrative presentations. |
| V0-06 | Mine failed attempts for reusable patterns. | Retain as a source of hypotheses; an inferred detector or repair rule requires its own validation. |

## 3. Candidates to discard or quarantine

- Remove from the proposed core: the assertion that Woland has omniscience over configuration space; the claim that one fixed sequence suffices for all reasoning; permanently assigning each logical operation to one literary character or model.
- Quarantine: Born weighting, Hodge repair, SBE token density matrices, holographic analogies, and categorical composition/convergence claims. Each may have a legitimate scoped use, but requires its own construction, premises and validation. In particular, an off-diagonal entry in a token-feature matrix does not establish semantic entanglement, and a decreasing defect metric does not by itself establish truth.
- Do not treat COMPOSTED/CRYSTALLIZED/SOVEREIGN_MIRROR as an exhaustive mathematical classification. A failed compiler, a checked refutation, an unsupported claim, and an incomplete attempt are different events. Preserve those distinctions before deciding how to present them.
- Motif frequency is not evidence that a motif causes failure without comparison against successful occurrences and other relevant controls. Do not automatically promote a mined motif into a binding antibody.

## 4. An unresolved distinction

The original pipeline starts from a presented input. It makes perception a separate first operation. In the newer foundational vocabulary, a task or demand may already be a construction, and a report may obscure the obstruction that caused it.

Proposed question: what is Woland's primitive unit of work?

A. A prompt: produce and check a response to the supplied problem.

B. A witnessed obstruction: treat the prompt as one presentation, which may be challenged or refined; work to remove the obstruction or construct the structure needed to do so.

C. Something more primitive, from which both demand and obstruction can be constructed.

A and B are not exclusive as interface and internal research methods. Choosing B or C as foundational would affect how requests, local contexts, evidence, representation changes, and the trace are organized. The original user demand must remain identifiable; changing the problem is a separate proposal, not a silent repair.

Follow-up question: if the swarm cannot resolve an obstruction within the current structure, is changing its instruments/representations or constructing new structure part of the ordinary operation, rather than a special failure path?

No answers recorded yet. No new canonical architecture or code proposed for admission in this note.

## 5. Source ledger

Repository: `dbccpage/omega_codex`, `main`, directory `experiments/anomalon/omega_engine_moscow/_design_docs/omega_engine_v0/`.

| Source | Git blob SHA | Read coverage |
|---|---|---|
| `_textbooks/000_grounding_analysis.md` | `d4492590b76bce2b251d14649745548f0304e884` | Full |
| `_textbooks/001_the_omega_engine.md` | `a7718bf07fc7deb8904ab8210666d101ee397987` | Lines 1–190 (architecture and initial roles) |
| `unified_narrative_system.md` | `852c9c032a3617785bca6ad8e880c7d9954553b0` | Full |
| `unified_trace_system.md` | `2bea907a3dd50962c005e46957269527b0d906e3` | Full |
| `_textbooks/textbook_failure_patterns_motif_mining.md` | `5658144bd00042c435e55d47fed97ff96c7205b5` | Full |

The grounding analysis distinguishes previously claimed theorems from new constructions but does not itself verify the referenced proofs. The remaining textbooks have been inventoried, not substantively reviewed. The counts and examples in the v0 sources are historical reported observations, not verified current runtime behavior.
