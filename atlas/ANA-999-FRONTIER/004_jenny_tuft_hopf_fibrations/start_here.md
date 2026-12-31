# Start here: one paper, two useful outcomes

This is a working review of Jennifer Lorraine Nielsen's supplied **247-page** manuscript, *A Complete and Unified Gauge Theory with Gravity on the Complex Hopf Fibration*. The purpose is to help the author improve the argument and learn how to build a reliable paper-review application.

## For the author and reader

Read [the dissection PDF](output/pdf/dissection.pdf), or its [editable Markdown](dissection.md). It separates what can be retained, demonstrated errors, missing arguments, and proposed repairs. Use the [evidence guide](reader_evidence_guide.md) to follow a finding back to source coordinates and supporting calculations.

A counterexample challenges the statement whose hypotheses it satisfies. A missing argument is an unmet proof obligation. Neither is an assessment of the author's ability, training, or intentions. The working review contains serious objections to the manuscript's advertised derivation; it is not a completed journal referee report or a verdict on every claim.

A useful next discussion with the author would start with a few specific source passages, the corresponding objection, and a proposed corrected statement. Resolve those together before attempting to revise the entire theory.

## For designing the reviewing application

Read [the process retrospective and application design](review_process_and_application_design.md). It records the actual sequence of work, reusable review operations, strengths, mistakes, and remaining requirements. This is the requested design object; it is not a claim that an integrated application already exists.

The [paper intake](paper_intake.yaml), [reference ledger](reference_ledger.yaml), and [reusable templates](application_templates/README.md) give the first structured inputs. The [composition registry guide](paper_composition.md) explains persistent identities, source locations, content hashes, revisions, and stale-result detection. These are candidates for later integration with PFP and related tools. The operation catalogue has not been proved to form an operad.

## What is and is not finished

- The original PDF is preserved and SHA-256 bound. All 247 pages have initial source records and review coverage.
- Mathematical source-layout restoration is complete for pages 50–85: **36 pages restored; 211 remain**. This is a conversion-fidelity count, not a count of unread pages.
- There are 3,852 provisional assessments. Mapping a fragment does not prove exhaustive atomic or semantic coverage.
- All 720 recognized numbered citation targets resolve to the 265-entry bibliography. Four question-mark placeholders remain. Matching a citation to a bibliography entry does not establish bibliographic accuracy or support for the cited claim.
- The composition registry has 24,194 identities. It does not yet capture every equation, full theorem statement, or hypothesis in the PDF. SHA-256 proves byte identity, not mathematical correctness.
- The Lean modules and exact numerical replays support specific, stated findings. They do not formalize or refute every part of the physical theory.

The checkpoint validation repaired 358 formula **end-coordinate records** without changing the formulas or byte spans, and corrected links to retired PFP material. Earlier versions are preserved in revision records. No claim of a complete paper review or production application is made.
