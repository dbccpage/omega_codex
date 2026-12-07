# Claude handoff: turn approved source material into an experience

Copy the prompt below into Claude with the author's two source documents and this directory. If Claude cannot access the repository, attach `content_contract.md`, `site/content.json` and the relevant site files. The missing input is the author's current approved narrative/math source, not a request for Claude to reconstruct the theory.

```text
You are adapting my existing work into the Anomalon Pedagogy Strategy (APS).

Your job is presentation and implementation. Do not independently re-derive,
complete, strengthen or repair the mathematics and physics. Preserve my source's
assumptions and proof status. If a claim is unclear or inconsistent, put the exact
source passage and question in an author-questions list. Do not silently decide it.

Read atlas/archive/010_situated_inquiry_coupling_feedback_and_retained_distinctions/anomalon_pedagogy_strategy.md, dag/derivations/anomalon_pedagogy/aps/strategy.md and
dag/derivations/anomalon_pedagogy/aps/content_contract.md. Inspect dag/derivations/anomalon_pedagogy/aps/site/content.json and the working renderer.
The token-box content is an illustrative example of the delivery format.
It is NOT my QM source. The earlier dag/derivations/anomalon_pedagogy/aps/qm drafts are also NOT authoritative.

INPUTS
1. My approved plain-language/narrative source, with a stable filename/version.
2. My approved technical/math source, with a stable filename/version.
3. Any supplied diagrams or checked numerical fixtures and their provenance.
If those sources are absent, return the specific missing inputs and an empty
content map. Do not write a substitute quantum-mechanics argument.

FIRST MAKE THE CONTENT MAP
For each proposed beat, give: one intended takeaway; source file and exact
section/paragraph; prerequisites; claim status; necessary nearby qualification;
reader action; visible consequence; explanation; optional math reference.
Map the S0-to-S10 conceptual route only where the supplied sources support it.
This map is editorial infrastructure, not eleven compulsory public modules.
Flag unsupported transitions, especially signed L1 residuals to sector weights,
weights to quantum probabilities, and quantum predictions to interpretation.

THEN BUILD ONE EXCELLENT ENTRY EXPERIENCE
Use 3 to 5 short beats for the initial public path. Aim for the first useful
prediction/payoff in roughly30 seconds, to be checked with readers. Do not claim
the entire argument can be understood in30 seconds. Start with a concrete action,
not a biography, abstract or long explanation of the project.
Use: notice -> predict -> change one thing -> reveal -> explain -> try a new case.
Combine steps where appropriate. Always permit reading or skipping the interaction.
Give each control a specified input, invariant, output and checked source fixture.
Prefer source-approved presets over an invented continuous simulator.

WRITE 1 TO 5 THREADS POSTS
Prefer2 for the initial invitation. Each is <=500 characters including numbering,
line breaks and the final URL. The first gives a real idea; the second earns a
click by promising one particular experience. The landing page delivers that
exact promise immediately. Do not call these tweets in the final public copy.
Keep public math at eighth-grade algebra or below. Put advanced notation in the
optional companion. Do not fill the character limit merely because space exists.

POPULATE THE EXISTING STRUCTURE
Edit dag/derivations/anomalon_pedagogy/aps/site/content.json. Keep editorial fields out of the ordinary reader path.
Keep source/assumption access contextual and visible. Preserve stable claim and
beat IDs and source references. Do not mark sources or claims approved yourself:
leave status=draft and approval=false for the author to review.
The built-in arithmetic allocation control is not a quantum simulator. If the
supplied example needs another control, first specify its fixtures, then implement
only that control with tests against those fixtures. Do not add accounts, a
chatbot, payments, autoplay, a backend or a model call per visitor.

RUN AND REVIEW
Run the content validator, build, regression tests and a mobile/desktop browser
check. Count the actual final posts after inserting the destination links.
Verify the public claim, reveal, explanation and math agree with the same source.
Check keyboard use, readable narrow layouts, reduced motion, no-JS reading access,
deep links, back/restart and the downloadable companions. Report any unrun check.

RETURN
1. The finished short Threads invitation.
2. The populated local experience and both optional companion documents.
3. A claim-to-source map and the author-questions list.
4. A concise validation receipt and any unresolved content blockers.
Do not publish, message anyone or run human experiments. Publication is separate.
```

## Suggested author-source map

| Source region | Presentation job | Do not silently infer |
|---|---|---|
| Distinctions and signed edge records | Concrete opening input | A cosmology or positive geometric lengths |
| L1 residual/repair example | Predict and reveal a mismatch | Physical probability from repair cost |
| Sector-weight bridge | Name the additional rule | A derivation if the source admits the rule |
| Same report/different outcome | Show what the summary misses | Uniqueness of the whole quantum formalism |
| Phase and interference | One controlled change | A literal spinning particle |
| Records/decoherence | Compare explicitly specified conditions | Collapse from local fading |
| Relative states/Everett | Explain the account fairly | Proof or refutation from the introductory analogy |
| Weights/probability/interpretation | Make remaining obligations legible | Naive branch counting or unconditional Born uniqueness |

The author can approve this map before the full adaptation. That is a content-review workflow, not a new permission requirement imposed on the current local prototype work.
