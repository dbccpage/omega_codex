# J011 vs the estate paper — comparison for the J008 decision

**AuthorityEffect:** None.
**Does not edit the estate paper.**
**Does not edit the claim ledger.**
**J008 is declined.** The estate paper stays v6.2.

`PAPER_OVERCLAIMS_CANDIDATE` is **withdrawn as a charge against the
estate paper.** The paper is a later-host paper (H + G + I) and the
author accepts it as that. J011 remains a support-folder unit. This
page records the comparison that was used for that decision.

Estate paper:
`coda_university/coda_research/002_projection_obstruction/000_projection_obstruction/projection_obstruction.md`
(v6.2, 2026-08-10)

Claim ledger:
`.../projection_obstruction_claim_ledger.md`
and `.../projection_obstruction_claim_ledger.yaml`

J011 Lean receipt:
`J011_receipt.md`

---

## 0. What J011 is, in the author’s words

J011 is a proposed **minimal explicit assumption chain** / **mandatory
trunk for the projection theorem**:

1. report-fiber quotient (`p x = p y`);
2. split presentation / retraction (`p ∘ i = id`);
3. descent iff fiber preservation (`∃! T̄, T̄ ∘ p = p ∘ T` iff
   `p x = p y → p(T x) = p(T y)`);
4. six leftover predicates kept separate
   (escape, descent failure, motion, compose leftover,
   literal invariance, observational Zero).

`p`, `i`, `T`, graphs, cohomology, norms, observers, and quantum
hosts are **supplied**. They do not follow from a raw distinction.
This page does not use “forced” for those imports.

---

## 1. Exact estate-paper claims alleged to overreach

Last week’s tag was one sentence: the estate paper “is Banach / RE /
quantum (3.1 / 4.2 / 5.1), not this unit.” That is too coarse. Split
it.

### 1.1 What the paper does **not** do (so these are **not** the overreach)

The paper already says, in its own front matter:

- It does not derive Hilbert space, Born, dynamics, GR, or authority
  (lines 78–80, “What this does not claim” and “Import / Oracle
  boundary”).
- Banach space, `C_0` semigroup, `C^2` manifold, local Hilbert spaces,
  CPTP are **declared imports** (A6; lines 80, 28–29 of the ledger).
- Theorem 3.1 is chart-conditional, not a global no-linearization
  claim (C3; lines 322–361).
- Theorem 4.2 is conditional on RE1–RE5; those axioms are not
  consequences of graph structure (lines 92, 434).
- Theorem 5.1 is inside an imported finite quantum host
  (“Genesis-Bias Fence”, ledger E4).
- Residual, cochain, and coboundary stay distinct (G1, A2, A3).
- `S_t = Π ∘ T_t|_M` need not be a semigroup (B3, lines 260–261).
- Proposition 3.B: leaving `M` is not the same as projected motion
  (lines 283–283).

Those fences already match the author’s reading. The candidate finding
is **not** “3.1 / 4.2 / 5.1 pretend to follow from a raw mark.”

### 1.2 What *is* alleged (publication unit, not hypothesis theft)

Quoted from the paper. Each is a claim about **what this paper is**,
not a false math statement under its own hypotheses.

| # | Location | Exact wording | Why J011 treats it as overreach *as a J011 unit* |
| --- | --- | --- | --- |
| P1 | Title / subtitle | “Projection Obstruction for Factorized States” / “Nonlinear Dynamics, Conditional ℓ¹ Diagnostics, and Exact Short-Time Defect Bounds” | Names the object as projection obstruction, then identifies it with Banach dynamics, RE diagnostics, and short-time quantum bounds. The J011 trunk is none of those. |
| P2 | Lines 76–76, **Main claim** | “product-state projection produces a local normal residual. A separately declared observation map may place that residual in a 1-cochain space… For a finite one- and two-local quantum lattice Hamiltonian, an active product-state edge has an exact short-time raw trace-norm defect lower bound…” | The lead theorem is the I-branch residual + F/D adapter + I-branch bound. No fiber-quotient, no descent-iff, no six-word split. |
| P3 | Abstract, line 88 | “The release-critical results are the corrected replica-extensive measurement hierarchy and the exact short-time defect theorem.” | Release-critical = Theorem 4.2 and Theorem 5.1. J011’s release-critical surface is E005 / E012–E014 / E021. |
| P4 | Intro, lines 108–112 | “We retain one geometry criterion and establish two release-critical theorems: (1) Affine Chart Criterion (Theorem 3.1)… (2) Corrected Measurement Hierarchy (Theorem 4.2)… (3) Exact Short-Time Density Production (Theorem 5.1)…” | The theorem map is H / G / I. The J011 chain is absent from this list. |
| P5 | Lines 168–174, “narrowest kernel” | Three implication chains: nonconstant Jacobian → affine-coordinate nonlinearity; declared cochain + RE → conditional ℓ¹; raw rates + double commutators → short-time density. | The paper’s own “narrowest kernel” is C1 + D + E4. It is not the report-fiber / split / descent-iff / six-predicate chain. |
| P6 | Mechanism inventory, lines 22–23 | “Carriers / Structure: A finite covering-edge Banach diagram over a finite poset; §5 additionally imports a finite-dimensional… quantum lattice host.” | The inventory’s carrier is already F+H, then I. No row for a supplied `p : X → M` and section `i`. |
| P7 | Entire body | No statement of: class equality iff `p x = p y`; `p ∘ i = id` as the split law; unique `T̄` iff fiber preservation; the four Bool×Bool separators. | J001’s walk log already recorded this: “Paper has no spine vocabulary.” That is an **absence**, not a false theorem. |

### 1.3 Adjacent sentences that are *close* to the trunk, and stay distinct

| Paper sentence | Nearby J011 predicate | Why they are not the same claim |
| --- | --- | --- |
| B3: `S_t = Π T_t\|_M` need not be a semigroup | compose leftover (E016 / E020) | Paper’s `S_t` is the selected map on a `C^2` submanifold of a Banach space. E020 is a discrete Bool×Bool action. Same *shape*, different host. |
| Prop 3.B: `T_t(M) ⊄ M` does not imply `Π(T_t m) ≠ m` | escape vs motion (E017 / E019) | Paper is continuous-time, imported semigroup. The discrete models prove the same *non-implication* without that host. |
| §3.4 residual 1 / 2 / 3 (normal leakage, finite-time residual, semigroup defect) | escape / observational Zero / compose leftover | Three Banach residuals, not the six discrete predicates. E021’s walk note already said the paper does not overclaim a 6×6 matrix here. |

### 1.4 Candidate finding, narrowed

`PAPER_OVERCLAIMS_CANDIDATE` is **not** “Theorems 3.1, 4.2, 5.1 are
false or under-hypothesized.”

It is: **if J011 is the first publishable unit of the projection
theorem, then this paper is not that unit.** It is a later-host paper
(H + G + I) whose title, main claim, abstract, and “narrowest kernel”
present those hosts as the projection-obstruction result.

The author declined J008. That candidate is withdrawn as a charge
against the paper. 3.1 / 4.2 / 5.1 are not withdrawn.

---

## 2. Proposed trunk / branch disposition

These are proposals for a J008 rewrite. They are not ledger edits.

| Paper theorem / claim | Ledger ID | Proposed disposition if J008 is accepted | Stay as-is if J008 is refused |
| --- | --- | --- | --- |
| Report-fiber quotient; split; descent iff; six predicates | *(absent)* | **Add** as the mandatory trunk for the projection theorem. New IDs, say T1–T4 (or bind E003 / E004 / E012–E014 / E021). First in abstract and theorem map. | Remain only in this support folder. Paper stays a later-host paper. |
| Thm 3.1 Affine Chart Criterion | C1 / P001-G1 | **Branch H.** Keep the statement. Mark `C^2` retraction, `C_0` semigroup, affine chart as imported. Not a trunk theorem. | Keep as geometry criterion. Already chart-conditional. |
| Lemma 3.2 parallel tensor | C2 / P001-L1 | **Branch H.** Auxiliary to 3.1. | Keep. |
| Prop 3.B motion witness | (in C1 neighborhood) | **Branch H**, with a cross-cite that the discrete E017/E019 models show the same non-implication without Banach data. | Keep as qualified. |
| Thm 4.2 Measurement hierarchy | D1–D5 / P001-D1 | **Branch G.** RE1–RE5 stay declared observer axioms. Mechanized cores D2, D5 stay algebraic cores of that branch. | Keep as release-critical of *this* paper. |
| D6–D7 independence / withdrawal | D6, D7 | Stay with branch G. D7 remains withdrawn. | Keep. |
| D8 raw `I` vs `Φ` | D8 | **Branch D/F.** Type distinction, not trunk. | Keep. |
| Thm 5.1 short-time bound | E4 / P001-R1 | **Branch I.** Imported finite quantum host. | Keep as release-critical of *this* paper. |
| E4-second, E4-commutator, E5, E9 | E4-second, E4-commutator, E5, E9 / P001-DP1 | **Branch I.** | Keep. |
| E8 reverse-triangle transfer | E8 | **Branch H.** Abstract metric fact; not descent-iff. | Keep. |
| B1–B4 covering-edge / `d_0` / native `d_1` refusal | B1–B4 | **Branch F.** | Keep. |
| A1 product projection → residual + density | A1 | **Branch I** (uses E4/E5). Demote from CORE-of-the-projection-theorem to CORE-of-this-host-paper. | Keep CORE for this paper. |
| A2–A3 residual vs cochain vs coboundary | A2, A3 | **Branch D/F.** Adapter fence. Compatible with J011 (those words stay extra). | Keep. |
| A5–A6 refusals and import register | A5, A6 | Keep in front matter either way. They already say the hosts are imported. | Keep. |
| H1–H7 observer visibility | H1–H7 | **Branch G.** | Keep. |
| F1–F3 worked examples | F1–F3 | **Branch I** examples. | Keep. |
| G3, G4 companion PO-004 / PO-005 | G3, G4 | Stay companions, not this trunk. | Keep. |

Nothing in 3.1 / 4.2 / 5.1 needs to be *deleted* for J008. The rewrite
J008 asked for is order and labeling: trunk first, hosts marked as
priced branches.

---

## 3. Claim-ledger rows that would change

Not edited. If J008 is accepted, these are the rows that would have to
move. YAML `release_criticality` is cited where it exists.

### 3.1 Rows that would be **added**

The markdown ledger and the YAML currently have **no** row for:

- fiber quotient ≡ report (`p x = p y`);
- split law `p ∘ i = id`;
- unique descended `T̄` iff fiber preservation;
- the six-predicate / four-model suite.

J008 would add those rows and point them at
`lean4/genx/_work_review_queue/grok_pd_night_20260814/`
(`E005`, `E004`, `E012`/`E014`, `E021`, `J001`, `J011`)
and at the paper’s own
`lean4/po000_authorization_boundary.lean` for the
“report cannot recover a fiber-splitting valid.”

The YAML `lean_sources_directory` still says
`omega_engine/lean4/research_programs/004_projection_obstruction/000_projection_obstruction/`.
That path is gone. A J008 ledger pass would retarget it to
`coda_university/coda_research/002_projection_obstruction/000_projection_obstruction/lean4/`.
That retarget is **not** done here.

### 3.2 Existing rows whose **role**, not statement, would change

| ID | Current type / criticality | Change under J008 |
| --- | --- | --- |
| A1 | PROVEN CONDITIONAL; YAML `CORE`, `blocker_if_invalid: true` | Statement stays. Criticality becomes host-paper-core, not trunk-core. |
| A2, A3 | construction / fence | Relabel as branch D/F adapter. Statement stays. |
| A6 | imported oracle | Keep. Would also list `p`, `i`, `T` as trunk supplies. |
| B1–B4 | definitions / refusal | Relabel branch F. |
| C1, C2, C3, C4 | geometry | Relabel branch H. C4 stays OPEN. |
| D1–D5 | observer axioms / mechanized cores | Relabel branch G. D2/D5 stay mechanized algebraic cores. |
| D8 | type distinction | Relabel branch D/F. |
| E1–E9 | quantum defect | Relabel branch I. E4 stays the host-paper theorem. |
| F1–F3 | computations | Stay examples of branch I. |
| H1–H7 | observer visibility | Stay branch G. |
| P001-G1, P001-D1, P001-R1, P001-DP1 | proof-packet aliases of 3.1 / 4.2 / 5.1 / density | Aliases stay; they would no longer be “the” packet of the projection theorem. |

### 3.3 Rows that would **not** change

A4 (authority none), A5 (refusals), A7 (Python ceiling), D7 (withdrawn
independence), E6 (Lieb–Robinson superseded), E7 (global vs edge OPEN),
G2 (higher differential refused), D8a (`R` out of scope).

---

## 4. J011 Lean receipt

See `J011_receipt.md` for hashes and the `#print axioms` table.

Summary, this machine, 2026-08-18, `leanprover/lean4:v4.32.2`,
`lake build J011_minimal_publication` from `lean4/genx/`, exit 0,
33 jobs.

| Surface | Theorem | Axioms | What the falsifier is |
| --- | --- | --- | --- |
| Mini pack flags | `canon_minimal` | none | `inject_f_fails`, `inject_cohom_fails`, `inject_q_fails` (Bool flags) |
| Fiber classes agree | `mini_quot` | `propext`, `Quot.sound` | — |
| Selected map factors on toggle | `mini_factor` | none | — |
| Four Bool×Bool separators | `mini_four` | none | The four models *are* the separators |
| Punchline | `minimal_publication` | `propext`, `Quot.sound` | same inject flags |

**Ceiling of this receipt.** `J011.trunk_first` is
`J008.abstract_ok`: a campaign-local Bool about a *fake* abstract
structure inside `J008_paper_branch_rewrite.lean`. It is **not** a
proof that the estate abstract was rewritten. The estate paper was
not opened by this build.

**Build isolation (repaired on this branch).** J011 no longer imports
J008/J009/J010. `lake build J011_minimal_publication` is 23 jobs
(Core + E003–E021 + J001 + J011). F001 and G030 are gone from that
closure. A003 remains Fable’s.

---

## 5. Decision

The author declined J008. The estate paper stays v6.2. Ledger rows in
§3 do **not** move. 3.1 / 4.2 / 5.1 stay the public theorems of that
paper. J011 stays in this support folder.

Estate close of any B–J note is still not decided here.
