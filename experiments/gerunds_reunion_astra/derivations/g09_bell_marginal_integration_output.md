# G09 — Finite Bell integration: reuse, no patch

**The requested probability-marginal model already exists at the supplied revision.** `ChshRepairFloor.IsLocal` asks whether one list of nonnegative weights on the sixteen local response tables reproduces every cell of all four contexts. The negative fixture is exactly `isoT 3 2` at denominator 12. The positive fixture is exactly `uniformT` at denominator 16, with the requested weight \(1/16\) on each response table.

The distinction is numerical: **the two fixtures have identical supports and identical single-wing marginals, but only one has a common nonnegative completion.** No new Bell module, probability framework, or solver is needed. **Focused Lean verification: NOT RUN.**

## 1. Sources, terms, and maps

The source pin throughout is `omega_codex@c2459e8700cea40e0d9287dcf48fd0f267dbc50c`, as supplied. **CHECKED — STRUCTURAL RESULT** below means checked against the supplied declaration bodies or the identified finite receipt, not a fresh checkout or kernel build. G05 is the earlier planning output at `40baab7b09c37182eba90b447afddadae48c2daa`; its proposed implementation is not evidence that the implementation is missing at the newer pin.

Unless qualified otherwise, declaration names below belong to `WitnessedDifference.ChshRepairFloor` in `lean4/WitnessedDifference/ChshRepairFloor.lean`.

| Terms | Contribution | Evidence; role |
|---|---|---|
| **CHOSEN:** two settings and two signed outcomes per wing; `Assign` with fields `a0`, `a1`, `b0`, `b1` | Gives four contexts and sixteen candidate response tables. A table is a mathematical coupling, not four registrations on one trial. | ASSUMED; STRUCTURAL RESULT |
| **CHOSEN:** positive common denominator \(D\), `Nat` weight numerators, `Int` cell and score arithmetic | Represents exact rational probabilities. Normalization is `total m = D`; nonnegativity comes from the weight type. \(D\) is a numerical scale, not a clock or physical calibration. | ASSUMED; STRUCTURAL RESULT |
| **CHOSEN:** one weighting for every setting pair; each wing reads only its selected coordinate | Expresses the common-mixture and local-response terms of G05. Four independently chosen context weightings are not a completion. | ASSUMED; STRUCTURAL RESULT |
| **CHOSEN:** product readout and CHSH signs \(+,+,+,-\). **FORCED_FROM**(`agree`, `marg`, common weighting, these signs): score and deficit | Tests the weights, not just which outcomes are possible. No distribution of setting frequencies is needed to score the four conditional laws. | PROVED on paper; STRUCTURAL RESULT |
| **OWED** for an experimental reading: preparation, trial selection, calibration and causal audit. **OWED** separately: phenomenal identification | Neither obligation is discharged by a marginal table. No offset, phase, spacetime, or physical boundary term enters this calculation. | PHYSICAL BENCHMARK and BRIDGE CLAIM, respectively; NOT_PROVED here |

**Cell map.** Encode a positive outcome as bit 1 (`sgn true = 1`), a negative outcome as bit 0. For settings \(x,y\) and outcome bits \(u,v\), the context and cell are
\[
c=2x+y,\qquad j=4c+2u+v<16.
\]
Thus the requested display order \((++,+-,-+,--)\) uses offsets **\(3,2,1,0\)**, not \(0,1,2,3\). For list \(m\), `marg m j` adds precisely the numerators whose `alice` and `bob` outputs equal the cell bits. Dividing by \(D\) gives the context probability. Normalization is **per context**: `local_context_total` gives `ctxTotal l c = D` for \(c<4\) when `IsLocal D l`.

**Global-completion map.** Given rational \(w\), clear its denominators and list each `Assign` with numerator \(D w(t)\). Conversely, from a list, sum the numerators of all entries with the same assignment and divide by \(D\); omitted assignments have weight zero. This handles repetitions without treating them as additional response tables. `IsLocal D p` is exactly existence of such a list at scale \(D\), with `p j = marg m j` required only for \(j<16\).

**Overlap maps.** Put \(Q(x,y,u,v)=p(8x+4y+2u+v)\) on bits. For shared \(A_x\), sum over \(v\) and compare across \(y\); for shared \(B_y\), sum over \(u\) and compare across \(x\). These are exactly `aliceMarg 2 Q` and `bobMarg 2 Q` in `lean4/WitnessedDifference/NoSignallingCore.lean`, namespace `WitnessedDifference.NoSignallingCore`. Disjoint contexts restrict to total mass on the empty overlap. `NoSignalling` expresses the single-wing equalities; it does **not** assert `IsLocal`.

## 2. Sign certificate and fixtures

**PROVED on paper — STRUCTURAL RESULT.** `K` is G05’s \(g(t)\): it is `chshInt (toGlobal t)` from `lean4/WitnessedDifference/EmpiricalModel.lean`. The exact disjunction, rather than just the upper bound, is `deterministic_chsh` in `lean4/WitnessedDifference/SignedBellReconstruction.lean`, under the field-for-field map from `Assign` to its `Assignment`.

With the four assignment bits read most significant first in order \(A_0,A_1,B_0,B_1\), `deterministic_scores` in `lean4/CognitiveWarfare/ProbabilisticGluing.lean` gives the \(+2\) indices
\[
0,1,4,6,9,11,14,15.
\]
The complementary eight have score \(-2\). The supplied receipt independently records `basis_identity_2_minus_g_eq_4_indicator_all_16` for these sixteen rows. `score_cons` supplies the step from a point score to a weighted-list score. Consequently, with \(M_-\) the **numerator mass on rows of score \(-2\)**, not the mass of negative weights,
\[
2\,\texttt{total}(m)-\texttt{score}(\texttt{marg}\ m)=4M_-.
\]
Dividing by \(D=\texttt{total}(m)>0\) gives the requested normalized certificate. No separate named gap theorem in the repository is needed for this reuse result.

| Fixture | Context probabilities in requested order | Single-wing probabilities | \(E_{00},E_{01},E_{10},E_{11}\) | \(S\) |
|---|---|---|---|---:|
| `isoT 3 2`, \(D=12\) | \(00,01,10:(5,1,1,5)/12;\quad 11:(1,5,5,1)/12\) | \(6/12,6/12\) on either wing | \(2/3,2/3,2/3,-2/3\) | \(8/3\) |
| `uniformT`, \(D=16\) | All four: \((4,4,4,4)/16\) | \(8/16,8/16\) on either wing | \(0,0,0,0\) | \(0\) |

**Worked negative fixture.** `isoT 3 2` has numerator `3 + 2 * coeff j`, hence every cell is strictly positive. Each context sums to 12. In context \(00\) the correlation numerator is \(5-1-1+5=8\); in \(11\) it is \(1-5-5+1=-8\). Equivalently, `iso_score 3 2` gives score numerator 32. A completion would therefore require normalized mass \((2-8/3)/4=-1/6\) on the eight minus-score rows. This contradicts nonnegativity. At the native scale the direct source specialization is `iso_not_local 3 2 (by decide) 12`.

**Positive control.** The first conjunct `uniform_extension_not_matched.1` is `IsLocal 16 uniformT`. Its proof supplies **`allAssign.map (1, ·)`**, not merely a list with the same score. `uniform_marg 1 j` gives numerator 4 in each cell: fixing the two selected responses leaves four choices for the other two. The minus-score mass is \(8/16=1/2\), so the same certificate reads \(2-0=4(1/2)\). This establishes existence, not unique reconstruction.

Both fixture rows are **CHECKED — STRUCTURAL RESULT** against `section7_bell_rational_fixtures` in the supplied receipt. The implication “full support and consistent overlaps imply a common nonnegative weighting” is **REFUTED — STRUCTURAL RESULT** by the first row.

**Strongest implementation objection: exclusion at denominator 12 alone could be a lattice artifact.** In particular, the `D` in `iso_not_local 3 2 … D` varies while the *numerator table stays fixed*. That quantifier alone is not a rescaling argument. For any purported rational completion, choose a common denominator \(12k\), \(k>0\), clearing all sixteen weights. Its numerator table must agree on the sixteen cells with `scaleT k (isoT 3 2)`. By `score_scale` and `iso_score` its score is \(32k\); by `local_score_bound` it is at most \(24k\). This excludes **all rational completions**, not merely those whose denominators divide 12. It is not a report of a Lean theorem over `Real`.

## 3. Fit to the existing obstruction machinery

The following is a field-level mapping to `LocalGlobalSystem` in `lean4/WitnessedDifference/LocalGlobalObstructionSchema.lean`, for fixed valid numerator data \(p\) at scale \(D>0\). It is a reuse specification, **NOT_IMPLEMENTED** here as a new wrapper.

| Schema field | Finite Bell interpretation |
|---|---|
| `Idx` | `Fin 4`, the setting-pair index \(c\). |
| `LocalSec c` | A vector \(v:\mathrm{Fin}\ 4\to\mathrm{Int}\) with \(v(o)=p(4c+o)\) for each outcome offset. It is inhabited by the specified context itself. |
| `GlobalSec` | The subtype of lists \(m\) with `total m = D` and `∀ j, j < 16 → p j = marg m j`. Its `Nonempty` proposition is equivalent to `IsLocal D p` by unpacking and repacking the witness. |
| `restrict c` | Return \(o\mapsto\texttt{marg}\ m\ (4c+o)\), using the global cell equations. |
| `ObstructionWitness` | `PLift (2 * (D : Int) < score p)`, a type as required by the schema. |
| `sound_obstruction` | Unpack a purported global list; the upper half of `local_score_bound D p` contradicts the strict witness. |

`LocalGlobalSystem.no_global_of_obstruction` packages this last implication. There is **no overlap field** in the schema: one must still compare the single-wing sums. Nor does absence of this one oriented witness construct a global list. For example, reversing Alice’s outcome signs in the negative fixture gives \(S=-8/3\): it passes the upper test but violates the lower bound. A `CompleteLocalGlobalSystem` with this witness would be incorrect for general context tables.

Two nearby results clarify the distinction. `FiniteSupportGluing.Supported` in `lean4/CognitiveWarfare/Source/FiniteSupportGluing.lean` asks whether a global assignment uses permitted local outcomes. Here **every** assignment does so, for both fixtures. `OmegaCodex.Reasoning.ReportDescent.descends_iff_fibre_constant` in `lean4/Reasoning/ReportDescent.lean` asks whether a readout is determined by a specified report. Even receiving every probability cell exactly would leave the negative fixture obstructed. Neither result needs modification.

## 4. Focused verification record

- **Fresh Lean command:** none — **NOT RUN**. **Exit status:** unavailable; no process was started. **Revision:** supplied pin above. **Repository patch:** none. **Fresh `#print axioms` output:** unavailable.
- **Governance:** supplied root `AGENTS.md` read. `CONTRIBUTING.md`, any additional applicable proof policy, the actual checkout and installed toolchain were **NOT_INSPECTED**; no shell or repository tool was available. The source identifies a Lean 4.33 core host; that is not an observed runtime configuration.
- **Prior finite check:** `independent_verification_receipt.json` records `pwsh -NoProfile -File experiments/gerunds_reunion_astra/verify_independent_claims.ps1`, checker SHA-256 `70f1950430918001d1a2da15444950324ce63ad013ed6a8d5a1720dd76292518`. The relevant groups are `g05_16_row_chsh_sign_certificate` and `section7_bell_rational_fixtures`. Neither the command nor the hash was independently rerun here; the receipt expressly excludes a Lean build.
- No tracked edits, delegated calls, gate changes, or publication actions. Spend, elapsed time and actual model configuration: unavailable.

**One bounded next action:** after checking the contribution instructions in an isolated checkout at the pin, run the following **unverified scratch check**, not a new repository module. It tests the common-denominator objection as well as the two source specializations. Proposed command from the pinned Lake project directory, with the text below saved outside the repository as `/tmp/G09Review.lean`:

```sh
lake build +WitnessedDifference.ChshRepairFloor +WitnessedDifference.NoSignallingCore &&
  lake env lean /tmp/G09Review.lean
```

```lean
import WitnessedDifference.ChshRepairFloor
import WitnessedDifference.NoSignallingCore

namespace G09Review
open WitnessedDifference.ChshRepairFloor
open WitnessedDifference.NoSignallingCore (aliceMarg bobMarg)

private def q (x y a b : Nat) : Int := isoT 3 2 (8*x + 4*y + 2*a + b)

theorem negativeCells : ∀ x y : Fin 2,
    ctxTotal (isoT 3 2) (2*x.val + y.val) = 12 ∧
    (∀ a b : Fin 2, 0 < q x.val y.val a.val b.val) ∧
    (∀ a : Fin 2, aliceMarg 2 q x.val y.val a.val = 6) ∧
    (∀ b : Fin 2, bobMarg 2 q x.val y.val b.val = 6) ∧
    (q x.val y.val 1 1 - q x.val y.val 1 0 -
     q x.val y.val 0 1 + q x.val y.val 0 0 =
       if x.val = 1 ∧ y.val = 1 then -8 else 8) := by decide

theorem controls :
    (∀ D, ¬ IsLocal D (isoT 3 2)) ∧ IsLocal 16 uniformT ∧
    score (isoT 3 2) = 32 ∧ score uniformT = 0 :=
  ⟨iso_not_local 3 2 (by decide), uniform_extension_not_matched.1,
   iso_score 3 2, by decide⟩

theorem scaledExclusion (k : Nat) (hk : 0 < k) :
    ¬ IsLocal (12*k) (scaleT k (isoT 3 2)) := by
  intro hl
  have h := (local_score_bound _ _ hl).2
  rw [score_scale, iso_score, Int.natCast_mul] at h
  change (k : Int) * 32 ≤ 2 * (12 * (k : Int)) at h
  omega

#print axioms negativeCells
#print axioms controls
#print axioms scaledExclusion
end G09Review
```

## Executive handoff

**Stop at reuse.** The existing `marg` map and `IsLocal` predicate already express the requested completion problem. The negative fixture has no rational nonnegative completion at any common denominator; the positive control has precisely the requested uniform sixteen-row witness. What remains is a focused kernel receipt, not new Bell mathematics.

This is a **STRUCTURAL RESULT**. The reunion and the **FIRST-PERSON ANCHOR** of distinguishing as an occurring act, including its particular manner of being present, are Jeremy’s. The G05 protocol is a planning proposal; neither commentary attributed to Claude Fable 5.2 nor the unattributed Track P proposal is evidence for the algebra. On route P, experiential presence is a chosen **PHENOMENAL STARTING TERM**. On the serious alternative U, occurring distinction has priority in the *order of specification*, not in physical time; the proposed physical and phenomenal readings remain a **CONJECTURE — BRIDGE CLAIM**. Route D would owe a derivation from terms not already experiential. Presence, particular character, felt unity, participation and continuity are **NOT_DERIVABLE_UNDER_STATED_TERMS** from these probability tables. The result neither establishes a quantum preparation nor changes Jeremy’s stated objection to AGI/ASI as undefined absolutes.