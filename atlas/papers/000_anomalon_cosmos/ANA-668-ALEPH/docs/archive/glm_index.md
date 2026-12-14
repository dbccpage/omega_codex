# GLM package — working index

Date of this pass: 2026-12-13. The package that was in the GLM directory is now in [`archive_glm/`](archive_glm/). The GLM-only note is [`../glm_developed.md`](../glm_developed.md). The combined handoff is [`../aleph_developed.md`](../aleph_developed.md), §§7–12 and §14. The seven GLM assignments are retired in [`../glm_prompts.md`](../glm_prompts.md). The reply `responses_glm.md` is developed as aleph §14. One prompt there asks for the text of `canonicalLabels_eq_iff`.

This series is separate from `_ow/aleph/archive/` (the Woland conversation). Names here use the same pattern, with a `G` in the number so the two archives do not share a sequence.

`src-20261213-gNN-kind-slug.ext`

Kinds: `wit` Lean witness, `syn` synthesis or table, `rct` build receipt, `pkg` package file.

| Label | Meaning |
|---|---|
| Excerpt | The statement is a declaration in a file now under `archive_glm/`. |
| Receipt | `archive_glm/src-20261213-g19-rct-build-receipt.txt` says `lake build` exited 0. That build was not rerun in this pass. |
| Argument | The proof is written in `glm_developed.md`. |
| Cited | The synthesis names an owner that is not in this package. |
| Open | Named, and not proved in this package. |

`Terms` in the vendored modules is the Aleph parameter of what a result holds on. `Admission` in the Woland notes one directory up is the availability event. The two words stay in their own files.

## What was developed

| Solution | Status | Where |
|---|---|---|
| A decoder implies fibre constancy with no extra hypothesis. A total decoder from fibre constancy uses a default value in `Q` and a choice of preimage. | Excerpt `fiberConstant_of_factors`, `factors_of_fiberConstant`. The second is at the `Nonempty Q` boundary. | Developed, §1 |
| The kernel pattern decides the kernel relation and does not decide the report values. Kernel-equivalent reports pose the same decoding problems when `Q` is nonempty. | Excerpt `kernelPattern_eq_iff`, `factors_congr_kernel`. | Developed, §2 |
| On the 3-cycle, `d0` and `2 · d0` have the same kernel. The cochain `(1, 1, −2)` lifts through `d0` and not through `2 · d0`. | Excerpt `ir1_does_not_determine_ir2`, with the edge values computed here. | Developed, §3 |
| A cochain is exact if and only if its loop sum is zero. Equal differences are a constant shift. The value at vertex `0` removes the constant. | Excerpt `exact_iff_period_zero`, `d0_eq_iff_const_shift`, `anchor_unique`. | Developed, §4 |
| `U ∘ L` preserves decoding. `L ∘ U` preserves the zero relation and forgets the difference values (`1` versus `2` on unequal Booleans). | Excerpt `UL_factors`, `LU_not_injective`. | Developed, §5 |
| Seven owners in this package are the same obstruction predicate. The priced trichotomy is data in `EvolutionStep`. `free_or_paid` is the classical unpriced split. | Excerpt bridges. Receipt for the axiom count. | Developed, §6 |
| The reply `responses_glm.md`: image versus kernel, a finite-list cost, cycles of length `n`, uniqueness from generation, `ℤ[1/2]`, and a constant authority field. | Argument in aleph §14. The probe was not compiled. This package's excerpts are unchanged. | aleph developed, §14 |

## What stays open

- The text of `canonicalLabels_eq_iff`. The owner is cited and not vendored. Aleph §14 separates a kernel word from a word that returns values.
- A proof that `Observer` matches `DiffObs`. Cited, not vendored.
- Existence of the Grothendieck extension, and the localization property. Uniqueness given generation, and initiality of `ℤ[1/2]`, are arguments in aleph §14.
- Exactness for a complex other than one oriented cycle. The criterion for every cycle length is aleph §14.
- A theorem that `eliminate`, `minimalLift`, and `stuck` exhaust a declared admissibility class. The finite-list dichotomy in aleph §14 is a different statement.
- The side-width price theorem. Named from `FiberWidth`, which is not in this package.
- Selection of the Monster. The synthesis reports a corpus countermodel. That source is not in this folder.
- `OWE-05`, and a generator derived from the bare mark.

## Receipt boundary

`src-20261213-g19-rct-build-receipt.txt` records Lean 4.33.0, `lake build` from a clean tree, exit 0, 17 jobs, 104 audited declarations, 78 axiom-free, 26 depending only on `propext`, `Quot.sound`, and `Classical.choice`, and `sorry` count 0. This pass did not rerun the build and did not re-execute `#print axioms`.

The lakefile's phrase "byte-for-byte" is narrower than the synthesis. Section 0.1 of the synthesis records two statement-preserving edits (`ReportCapacity`, `GradedFactorization`) and one module left out (`DirectedSystem`, because its `Finite` field is a Mathlib declaration). The two additive-repair witnesses are the same bytes. The manifest records their SHA-256 and the local lengths that differ from the coverage table. This pass did not diff the vendored files against the pinned revision.

## Verification

No `lake build` was run. No file under `fm/lean` was edited.
