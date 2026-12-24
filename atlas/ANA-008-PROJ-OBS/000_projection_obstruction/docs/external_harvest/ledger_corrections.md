# PR #1512 repair Slice C — corrected ledger claims

AuthorityEffect: None. Base `f1a65822` (SUPPLIED). These rows correct
staged ledger/snippet/receipt claims; they do not overwrite any ledger.
Relationship and verification status are separate columns throughout.
Evidence classes: KERNEL = Lean 4.33.0 core-only theorem as stated;
FIXTURE = kernel-checked arithmetic/finite instance, disconnected from
the headline conclusion; EXACT = exact Python check; WRITTEN = analytic
proof in staged section; SUPPLIED = not re-fetched/recomputed here.

## Graded descent (LPC-6 correction)

| ID | Relationship | Verification | Corrected statement | Boundary / does not establish |
|---|---|---|---|---|
| LPC-6a | Structured residue beside ANA-051 `fiberConstant_iff_factors` (canonical set-level owner) | KERNEL, sufficiency only | `Descent.graded_descends`: section `s` of `q` + fibre-respecting homogeneous `f` (degree shift `d`) + homogeneous preimage for every `y` ⇒ descended `g` homogeneous of degree shift `d`. **Not an iff**; necessity and the degree-mixing counterexample are EXACT/WRITTEN, not Lean. | Without homogeneous preimages the conclusion fails (degree-mixing `q`); no claim for direct-sum grading machinery beyond the stated hypotheses. |
| LPC-6b | Same | KERNEL, sufficiency only | `LinMap.linear_descends` / `algebra_descends`: kernel inclusion `ker q ⊆ ker f` + explicit section ⇒ descended linear/algebra map exists. Ledger LPC-6's "iff" is **downgraded**: necessity not stated in Lean; uniqueness on `im q` / non-unique extension off `im q` are WRITTEN. | Non-surjective `q` without section data: choice/complement is a Term, not proved. |
| LPC-6c | Same | KERNEL iff (section form) | `descends_iff`, `dynamics_descends_iff`, `partial_descends_iff`, `operator_descends_iff`, `joint_descends_iff` are genuine iffs **under explicit-section hypothesis**; ANA-051 Image-form needs no section and remains canonical for sets. `joint_descends_iff` proves descent through the joint report, **not** Aleph `joint_least` minimality. | No leastness, no polynomial shortest-family claim (greedy counterexample EXACT only). |

## Born (D-07 / 010 snippet correction)

| ID | Relationship | Verification | Corrected statement | Boundary |
|---|---|---|---|---|
| D-07a | Refutes Lipschitz sharpening of Born redundancy; does not derive Born rule | FIXTURE (Lean) + EXACT + WRITTEN | Lean proves only `normSq` entries: proportions `(9/25,16/25)` collide for `(3/5,±4/5)`, mixed unnormalised entries `49/25,1/25` swap. `born_tv_counterexample` is the disconnected identity `49/50−1/50=24/25 ∧ 0=0`. TV `24/25` from pre-mixing TV `0`, hence no finite Lipschitz constant for post-mixing proportion TV, is WRITTEN/EXACT (`born_phase_fiber_family`), **not** a Lean theorem as stated. | No Born/Gleason/continuum claim; valid direction is proportions as Lipschitz image of amplitudes (`proportion_lipschitz_identity`, KERNEL). |
| D-08a | Local data without joint witness (010/011) | KERNEL entries + EXACT | Bell/mixture reductions `I/2` both sides and global entry difference are KERNEL; `dephasing_kills_joint_witness` proves two entry values only — dephasing as a CPTP channel is a priced Term. | Channel status, AQFT continuum: not established. Diff vs 011 `SheafBornCausalCore` owed before insertion. |

## Taxonomy (separation verdict correction)

| ID | Relationship | Verification | Corrected statement | Boundary |
|---|---|---|---|---|
| SEP-1 | One schema (ANA-051) + mechanism individuation by witness type | WRITTEN taxonomy; FIXTURE separations | "4 mechanisms + coefficient axis" is an individuation **proposal**, not a theorem; staged REPORT already fences minimality under different individuation — keep that fence in any ledger row. Pairwise separations constructed are EXACT models + Lean fixtures; algebraic-descent effectiveness separation is **not constructed** (theory fence). | Do not ledger as "proved exactly four mechanisms". |
| SEP-2 | Triangle obstruction, three staged homes | KERNEL each, different statements | Canonical general owner: 004 `SignedGraphGauge` (complete-graph triangle criterion + walk holonomy invariance). `LocalDescentBorn.triangle_no_global`/`sign_cocycle_no_trivialisation` and SliceE `odd_triangle_*_not_removable` are FIXTURE instances citing 004, not independent owners. | Sparse-graph cycle criterion: prose + EXACT only (see SG correction). |
| SG-BALANCE-CRITERION (corr.) | Mechanizes general form behind `FSP-SWITCHING-NORMAL-FORM` | KERNEL complete-graph; EXACT sparse | Lean iff is over **triangles on a complete sign function** `σ : V → V → Bool`; "every cycle holonomy" sparse form is prose proof + exhaustive EXACT on 8 graphs. Ledger statement column must not present cycle form as kernel-checked. | Efficiency, determinant/auxiliary-field sign, Trotter: not established. |

## Hodge / DDA (correction)

| ID | Relationship | Verification | Corrected statement | Boundary |
|---|---|---|---|---|
| HODGE-Z | Tests DDA paper's integral decomposition `Δ=ΔE+ΔC+ΔH` in `C¹(K;Z)` | FIXTURE (Lean) + EXACT + WRITTEN | `d⁰=[2]`: `1` not exact over `Z` (`torsion_not_exact`), `2` exact, `1=2·(1/2)` over `Rat`, harmonic `ker δ` trivial — elementary fixtures. General claim "false in general / torsion invisible to harmonic representatives" is WRITTEN from this counterexample; no general Hodge theorem is Lean-proved. Over `Q` orthogonal decomposition is WRITTEN/EXACT (triangle+face dims), metric choice is a Term. | DDA must work over `Q` (denominators in loss ledger) or carry torsion separately; neither paper nor F2 code currently owns a Hodge theorem (SUPPLIED code reading in inventory). |
| HODGE-F2 | Coefficient axis | FIXTURE | `exactF2` and `coexactF2` are **definitionally identical** (`∃ x, v=(x,x)`), so `f2_exact_eq_coexact` is `Iff.rfl` — it does not compute a coexact image from a differential. `f2_exact_eq_harmonic` + `f2_overlap_nonzero` are genuine finite checks. "No Hodge direct sum over F2" rests on WRITTEN/EXACT model, with Lean as fixture. | `d¹d⁰=2≠0` over `Z`: not an integral complex; do not quote as integral Hodge failure. |
| HODGE-SIGN | Sign-removal = F2-exactness `s=d⁰φ` | WRITTEN + EXACT; KERNEL triangle fixture | BFS certificate / odd-cycle witness `O(V+E)` is WRITTEN/EXACT; Lean covers triangle removability only. Coexact `im δ¹` (face-local corrections, DDA `ΔC`) is not gauge freedom — keep distinct from exact `ΔE`. | No Lean graph-cohomology theorem claimed. |

## Receipt / count corrections (base `f1a65822`)

- Majorana module: **47** theorems (receipt §7 said 48).
- DescentSeparation: **18** theorems; LocalDescentBorn 17;
  SignedGraphGauge 17; LinearProjectionCore 42. **Total 141.**
- Axiom audit (recomputed, `AXIOM_AUDIT.tsv`): 70/141 axiom-free;
  20 propext-only; 15 propext+Quot.sound; 1 Quot.sound-only
  (`Descent.descends_unique`); 35 all three standard axioms.
  No `sorryAx`, no declared axioms, zero imports, all compile
  Lean 4.33.0 exit 0; joint concatenation co-import exit 0.
- Receipt should record base `f1a65822`; external inventory ref
  `e47dfa4f` is a different pin — do not conflate.
- Python counts re-verified: 679 / 1873 / 841 / 17 / models asserts,
  all exit 0.
