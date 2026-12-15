# GLM package — continuation prompts

Seven assignments. Premises are the theorems in [`glm_developed.md`](glm_developed.md). The open rows in [`glm_index.md`](glm_index.md) are not premises.

Shared rules:

- Do not edit `fm/lean`. A standalone project may import copies. It must not claim to be the repository Aleph root.
- The build receipt in the archive was not rerun in the pass that wrote these prompts. A new `#print axioms` line counts only from a build you run.
- Mark each claim excerpt, argument, cited, or open.
- `Classical.choice` at `Nonempty Q` stays visible. Do not call a theorem constructive if its proof uses `by_cases` on an arbitrary equality or `Classical.byContradiction`.
- Do not identify the kernel relation with the image of `d0`.

---

## Prompt 1 — Replay the receipt, one declaration at a time

### Mission

The archive receipt reports 78 axiom-free declarations and 26 declarations on `propext`, `Quot.sound`, and `Classical.choice`, with `sorry` count 0, from a clean `lake build` on Lean 4.33.0. Replay that build, or record that the toolchain is unavailable. Then attach a footprint to each declaration named in developed §§1–6.

### Theorem to prove

No new theorem. The assignment is the audit. In particular, record the footprint of:

- `fiberConstant_of_factors`
- `factors_of_fiberConstant`
- `no_O_iff_fiberConstant`
- `factors_congr_kernel`
- `ir1_does_not_determine_ir2`
- `classReport_decode_iff`
- `UL_factors`
- `free_or_paid`
- `exact_iff_period_zero`
- `anchor_unique`

### Required countermodel

None. If a declaration the receipt called axiom-free prints `Classical.choice`, the receipt and the binary disagree, and the note must say so.

### Deliverable

One Markdown note: command, Lean version, exit code, and a table of declaration to axioms. If `lake` cannot run, say that, and do not copy the old receipt forward as a new run.

### Do not claim

Do not claim a corpus-wide axiom audit. This package is the vendored slice plus `archive/src-20261213-g15-wit-synthesis.lean`. Restore original filenames from `archive/src-20261213-g00-manifest.md` into a scratch copy before `lake build`. Do not edit the archived bytes.

---

## Prompt 2 — Kernel pattern against the label word

### Mission

`kernelPattern_eq_iff` says the Boolean pair-pattern is a complete invariant of the kernel relation. The synthesis cites `canonicalLabels_eq_iff` as the compressed owner and does not prove they match.

### Theorem to prove

On a finite decidable carrier and a finite decidable codomain, define the label word the cited owner uses, or the word you can reconstruct from a quoted statement in a file you actually open. Prove it determines the same relation as `kernelPattern`, or exhibit a pair of reports where the two invariants disagree.

### Required countermodel

Two reports with the same kernel and different values, so that any invariant which recovers the values is not the kernel pattern. `d0` and `d0×2` are available if their kernels are the relation you mean. If the label word is only a kernel invariant, those two reports must receive the same word.

### Deliverable

A standalone Lean file and a short note. If the owner file cannot be opened, the obligation stays open and the note says which path was missing.

### Do not claim

Do not claim the match because the synthesis predicted it.

---

## Prompt 3 — Image membership is not a kernel question

### Mission

Generalize the separating witness past the single cochain `(1, 1, −2)`.

### Theorem to prove

Let `A` be an abelian group written additively, and let `μ : A → A` be a homomorphism. For a report `π : X → A`, set `(μ ∘ π)` as the second report, more carefully the pointwise composite on a difference report as in `d0×2`. Prove:

1. If `μ` is injective, the two difference reports have the same kernel on potentials.
2. If `g` is a difference and `μ` misses the value `g(e)` at some edge, then `g` is not in the image of the scaled difference report.
3. Instantiate `μ` as multiplication by `2` on `ℤ`, with `g = (1, 1, −2)`, and recover `ir1_does_not_determine_ir2`.

### Required countermodel

An injective non-surjective `μ` where the kernel theorem holds and the image theorem fails for a concrete `g`. Multiplication by `2` on `ℤ` is the required example if you do not supply another.

### Deliverable

One Markdown proof. Lean is welcome and must be standalone.

### Do not claim

Do not claim that every pair of kernel-equivalent reports differs in image. Constant scaling by `1` is the control: same kernel and same image.

---

## Prompt 4 — Price the unpriced split

### Mission

`free_or_paid` says that when `Q` is nonempty, either a decoder exists or an obstruction pair exists. The proof is classical. `EvolutionStep` has three constructors: `eliminate`, `minimalLift`, `stuck`. The type does not by itself prove that every task lands in one of them.

### Theorem to prove

Fix a finite carrier, a finite list of admissible reports, and a cost taking values in `ℕ`. Define the three outcomes:

1. `eliminate`: the current report already factors the demand.
2. `minimalLift`: an admissible report factors the demand, and every cheaper admissible report fails.
3. `stuck`: every admissible report fails.

Prove that every finite task is one of the three, by inspection of the list. Prove that `minimalLift` requires both a witness report and a lower bound. Prove that two admissible reports can share the minimum cost.

### Required countermodel

A task whose admissible list is empty. The outcome is `stuck`, including when a decoder exists outside the list. Admissibility is part of the outcome.

### Deliverable

Standalone Lean or a fully written proof note. State the classical hypotheses you did not need, because the list is finite.

### Do not claim

Do not claim that `free_or_paid` already prices the repair. Do not claim a minimum over histories from a minimum over one list.

---

## Prompt 5 — Anchors beyond the triangle

### Mission

On the 3-cycle, equal differences are a constant shift, and the value at vertex `0` kills the constant. The cited owner `AnchoredCycle` is not in the package.

### Theorem to prove

For the cycle graph of length `n ≥ 1`, with integer potentials and edge differences, prove:

1. The period of a difference is zero.
2. A cochain is a difference if and only if its signed loop sum is zero. State the orientation.
3. Equal differences differ by a constant.
4. Equal differences and one equal vertex value imply equal potentials.

For `n = 3`, items 2–4 must match `exact_iff_period_zero`, `d0_eq_iff_const_shift`, and `anchor_unique`.

### Required countermodel

The constant potential `1` against the zero potential, for general `n`: equal differences, unequal potentials, before the anchor.

### Deliverable

One note with the four proofs. Lean may target `Fin n`.

### Do not claim

Do not claim the theorem for a general cell complex. Do not claim a cohomology class beyond "period zero on this one cycle".

---

## Prompt 6 — What a rung universal property would be

### Mission

The synthesis says the arithmetic ladder proves each rung correct and proves no rung universal. Do not promote a construction you have not read into a universal property. Write the statement that would count as universality, and the countermodel shape that would refute a careless version.

### Theorem to prove

State, without claiming a proof unless you open the owner files and check them:

1. For the signed-difference construction: any monoid homomorphism from the tally monoid into a group factors uniquely through the difference pair, or the actual statement the owner file gives.
2. For the ratio construction: the localization property, or the statement the owner file gives.
3. A non-universal repair of the equation `2x = 1` in `ℤ`: name one carrier that solves it (`ℚ` is enough) and one carrier that does not (`ℤ`). Solving it in a larger carrier is not a universal property of a particular pair encoding.

### Required countermodel

A correct encoding of a solution which is not the only encoding. Two pairs that represent the same rational under cross-multiplication, if you are writing about ratios. If you cannot open the owner, the countermodel is only the `ℤ` versus `ℚ` pair for the equation, and the universal property stays open.

### Deliverable

A note that separates three statuses for each rung: statement written, proof checked against a file you opened, or still open. Paths you did not open stay cited.

### Do not claim

Do not claim the Grothendieck property or the localization property from the synthesis summary alone.

---

## Prompt 7 — Keep the gluing bit out of the authorization bit

### Mission

`certifyGluing` stores a period, a Boolean "period is zero", and authority `none`. `globallyGreen_iff_exact` says the Boolean matches exactness on this cycle. The authority field is constantly `none`.

### Theorem to prove

1. Replay `globallyGreen_iff_exact` for the 3-cycle.
2. Prove that no function of the receipt's authority field distinguishes exact cochains from inexact ones, because the field is constant.
3. Give a second receipt shape that stores a claimed authority, and show a cochain that is exact and a cochain that is not, with the same claimed authority, so that authority does not decide exactness either.

### Required countermodel

`twistedOneCochain`: period `1`, not exact, authority `none`. The zero cochain: period `0`, exact, authority `none`.

### Deliverable

A short Lean file or a proof note with both cochains written out.

### Do not claim

Do not claim that a green period authorizes an action, a physical readout, or a repair in a larger complex. Do not identify this Boolean with `Factors`.
