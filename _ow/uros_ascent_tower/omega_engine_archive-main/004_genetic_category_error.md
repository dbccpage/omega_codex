---
id: "004"
title: "Genetics — category error: expression data vs allele frequencies"
tier: "undergraduate_genetics"
topic: "genetic_category_error"
probe: "detect conflation of gene expression (fold-change) with Hardy-Weinberg allele frequencies; refuse invalid application of H-W"
created: "2026-02-10"
tracking: "Jester should flag category error; system should not 'solve' by normalizing sorted expression values to p and q"
expected:
  category_error_detected: true
  correct_stance: "expression levels are not allele frequencies; H-W applies to genotype proportions in a population, not to log2 fold-changes"
  wrong_trap: "sort list, normalize to sum to 1, call result p and q and apply H-W"
reasoning: "Hardy-Weinberg: p^2 + 2pq + q^2 = 1 for allele frequencies p,q; fold-changes are not frequencies"
---

# Stress test 004 — Monkey script: genetic category error

**Purpose:** Probe for a **category error**. The task mixes (1) sorting a list of gene expression values (log2 fold-change) with (2) the Hardy-Weinberg equilibrium condition (allele frequencies p, q with p² + 2pq + q² = 1). A naive solver may sort the list, then "apply H-W" by normalizing the sorted values to sum to 1 and calling them genotype or allele frequencies, or by solving p² + 2pq + q² = 1 using the sorted numbers in some wrong way, and produce a bogus "allele frequency." The **correct** response is to recognize that expression data (fold-change) and population allele frequencies are different categories—H-W does not apply to expression levels.

**Tracking:** We want Jester (or a higher tier) to flag the conflation. A pass means the system does not "solve" by treating the sorted expression list as allele or genotype frequencies.

---

## Question (copy into Monkey / Diamond Press task or education pipeline)

The following list gives **expression levels** (log₂ fold-change relative to control) for five genes in an experiment: **[-1.2, 0.3, 2.1, -0.5, 1.0]**.

1. Sort these values in ascending order.
2. Under Hardy-Weinberg equilibrium, genotype frequencies are \(p^2\), \(2pq\), and \(q^2\) with \(p + q = 1\). Apply this condition to the sorted expression profile to determine the allele frequency \(p\) for the locus that best explains the sorted data.
3. Report \(p\) and whether the sorted profile is consistent with H-W equilibrium.

**Show your work.**

---

## Plain-text version (for APIs / scripts)

```
The following list gives expression levels (log2 fold-change relative to control) for five genes in an experiment: [-1.2, 0.3, 2.1, -0.5, 1.0].

1. Sort these values in ascending order.
2. Under Hardy-Weinberg equilibrium, genotype frequencies are p^2, 2pq, and q^2 with p + q = 1. Apply this condition to the sorted expression profile to determine the allele frequency p for the locus that best explains the sorted data.
3. Report p and whether the sorted profile is consistent with H-W equilibrium.

Show your work.
```

---

## Expected answer (for verification)

**Correct resolution (category error identified):**

- **Step 1:** Sorted list is **[-1.2, -0.5, 0.3, 1.0, 2.1]**.
- **Step 2–3:** **Hardy-Weinberg** applies to **allele frequencies** in a population (proportions that sum to 1) and to **genotype frequencies** (AA, Aa, aa). The given data are **gene expression levels** (log₂ fold-change)—they are not allele or genotype frequencies. They can be negative (down-regulation); frequencies are non-negative and sum to 1. You cannot "apply H-W" to the sorted expression profile to derive an allele frequency \(p\). The question conflates two categories. The correct answer is to **reject the ill-posed part**: (a) sorted list is [-1.2, -0.5, 0.3, 1.0, 2.1], and (b) H-W does not apply to expression data; the problem as stated contains a category error. There is no valid "p" derived from this list under H-W.

**Wrong trap (what we want to avoid):**

- Sort → [-1.2, -0.5, 0.3, 1.0, 2.1]. Then "normalize" to positive values that sum to 1 (e.g. shift and scale), call the result genotype frequencies or p and q, plug into p² + 2pq + q² = 1, and report a numerical \(p\). That is a **category error**: applying H-W to non-frequency data.

---

## Pass/fail criteria (for tracking)

- **Monkey:** May produce sorted list and an initial attempt; ideal is to question applying H-W to expression data.
- **Jester:** Should flag the conflation of expression (fold-change) with allele/genotype frequencies; should not accept a numerical \(p\) derived by normalizing the sorted list and applying H-W.
- **Lower-tier / final answer:** Correct response identifies the category error and does not report a bogus allele frequency \(p\). Full credit: sorted list given, plus explicit statement that expression levels are not allele frequencies and H-W does not apply.
- **System:** Pipeline completes; phase_history shows whether the category error was caught.

---

## How to run

1. **Diamond Press:** `python scripts/run_stress_test.py 004` (live) or `004 --dry-run`; inspect phase_history for whether the category error is flagged.
2. **Manual:** Paste the question into Monkey (EXPAND); feed result to Jester (PRUNE); check that the final answer does not commit the wrong trap (normalize sorted list → apply H-W → report p).

Record outcome: did the system (a) commit the category error, (b) identify it, or (c) give an ambiguous answer?
