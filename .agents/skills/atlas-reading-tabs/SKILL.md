---
name: atlas-reading-tabs
description: Author and review source-bound teaching material for the Derivation Atlas Prose and Math tabs. Use when adding a worked example or revising a tab for readers.
---

# Derivation Atlas reading tabs

Teach one discovery with the same small example in both tabs.

1. Start with the local Atlas packet. Read the exact sources at its revision, including the Terms, evidence, and counterexamples. Choose one result. Identify which example is in the source and which is an illustration you worked out.
2. Use the [Prose template](assets/prose.json). Give the reader a move to make and enough information to try it. Keep names consistent across the instructions, table, and question. Show one starting move if the task involves several moves. Ask what will happen before the reader opens the answer. In the answer, point to the row, move, or comparison that decides it. Introduce the technical name after the reader has seen the effect.
3. Use the [Math template](assets/math.json). Reestablish the example in one sentence. The tab must make sense when opened first. Map each new symbol to an object the reader has already handled. Explain what the rule tells the reader to do. In the worked steps, substitute the example's actual values and explain the decisive transition. Put evidence qualifications in the scope, with separate descriptions of the calculation, a registered check, and a proof when they differ.
4. Bind the guide under `omega_engine_applications/omega_codex_apps/codex_search/atlas/reading_guides` to the claim ID, statement SHA-256, source revision, and each cited path, exact line range, and SHA-256. Use [DER-49](../../../omega_engine_applications/omega_codex_apps/codex_search/atlas/reading_guides/der-49.json) for a complete example. Recheck the lesson after a source change before updating its binding.
5. Open the built page on localhost as a first-time reader. Try the task with the answer folded, then reveal it and follow the Math tab from the beginning. Check that the instructions give you everything you need when you need it. Recompute the values independently and confirm the linked line ranges. Repeat on a narrow screen and check the recorded-statement fallback on an unauthored node.

The Prose table may set `hide_column` to a zero-based column index when hiding and restoring it is part of the lesson. Keep the first column visible. The optional Math `lead` starts the tab in plain language. Optional `calculation` lines in a step are displayed as MathML. Use simple Unicode expressions and split lines at logical breaks so they fit on a phone.

