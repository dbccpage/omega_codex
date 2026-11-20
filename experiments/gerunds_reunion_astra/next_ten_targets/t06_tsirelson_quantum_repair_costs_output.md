## 1. Existing result reused

**Yes.** With the normalized Born readout on the specified \(\Phi^+\) state, the pinned operators give a probability for each of the sixteen Bell cells. No common nonnegative rational weighting of the sixteen local response assignments reproduces those cells. The least change to a local table is **\(4/5\)** in summed conditional-cell distance, or **\(1/10\)** in total variation with uniform settings. Keeping the cells unchanged and allowing signed weights instead costs exactly **\(1/5\)** in negative mass. These are **PROVED on paper — STRUCTURAL RESULT**. The combined Lean check is **NOT RUN**.

**Source pin:** `omega_codex@c2459e8700cea40e0d9287dcf48fd0f267dbc50c`. The following are **CHECKED — STRUCTURAL RESULT** against the supplied source text, not a fresh checkout. Declaration names in each row are relative to the `WitnessedDifference` namespace named by the file.

| Pinned path | Declarations reused and their contribution |
|---|---|
| `lean4/WitnessedDifference/TsirelsonOperatorSOS.lean` | `pA0`, `pA1`, `rB0`, `rB1`, `plusφ`, `rS5`, `rational_instance`: the concrete operators, the \(\Phi^+\) vector functional, and its denominator-cleared CHSH value. `bellState` is **not** the state to use here: it uses \(\Phi^-\). |
| `lean4/WitnessedDifference/ChshRepairFloor.lean` | `IsLocal`, `marg`, `margZ`, `score`, `score_scale`, `l1`, `negMass`, `repair_floor`, `signed_negativity_floor`: the comparison classes, costs, and both lower bounds. |
| `lean4/WitnessedDifference/SignedBellReconstruction.lean` | `reconstruct`, `report_section`, `binary_cell_from_moments`: an existing signed reconstruction and the identity that turns its moments into cell values. No optimality assumption about `reconstruct` is needed. |
| `lean4/WitnessedDifference/NoSignallingCore.lean` | `aliceMarg`, `bobMarg`, `NoSignalling`, `checkNoSignalling_sound`: the distant-setting independence test on the probability numerators. |
| `lean4/WitnessedDifference/EmpiricalModel.lean`; `lean4/WitnessedDifference/EmpiricalRepair.lean` | `chshInt`, `chsh_deterministic_le` underlie the local bound; `sum_congr` transports a sixteen-cell equality to a score equality. |

## 2. Precise missing connection

`rational_instance` gives `plusφ rS5 = 28` and `plusφ one = 2`. Dividing by the state norm and Bob’s operator scale gives \(28/(2\cdot5)=14/5\). **That determines a score, not a table.** The missing step is to apply the two outcome projectors for each setting pair to the same state and identify the resulting sixteen numbers with the cells read by `marg` and `margZ`.

The proposed addition is one specialization: an operator-to-cell equality, a local list attaining `repair_floor`, and a signed list attaining `signed_negativity_floor`. The table and numerical targets were stated in the supplied T06 assessment; the derivation and witnesses below make them checkable without relying on its report of an earlier calculation. This is not an application of the isotropic minimum: the magnitudes of the four correlations are not all equal.

## 3. Exact statement and inputs, with explicit `Terms`

| Terms | Standing and contribution |
|---|---|
| **Q — operator model** | **CHOSEN; ASSUMED — PHYSICAL BENCHMARK.** Two binary settings per wing, \(A_0=Z,\ A_1=X,\ C_0=3Z+4X,\ C_1=3Z-4X\), with \(B_y=C_y/5\) on Bob’s leg. The state vector is \(v=\lvert00\rangle+\lvert11\rangle\), with the plus relative sign. This is a finite model, not a preparation receipt. |
| **B — readout** | **CHOSEN; ASSUMED — PHYSICAL BENCHMARK.** Use the projective effects for signed outcomes \(a,b\in\{-1,1\}\), multiply the effects on the commuting legs, and read \(v^TMv/(v^Tv)\). This supplies the probability law for this calculation only. |
| **J — cell and score convention** | **CHOSEN; ASSUMED — STRUCTURAL RESULT.** With positive outcome encoded by bit 1, \(j=8x+4y+2u+v_b<16\) for outcome bits \(u,v_b\). Display order \(++,+-,-+,--\) uses offsets \(3,2,1,0\). CHSH context signs are \(+,+,+,-\). |
| **D — numerical scales** | **FORCED_FROM(Q, B); PROVED on paper — STRUCTURAL RESULT.** The state norm squared is 2; Bob’s observable denominator is 5; the least common probability denominator is 20, since a cell equals \(1/20\). These scales are not physical calibrations. No clock offset or boundary term is used. |
| **L — local repair** | **CHOSEN; ASSUMED — STRUCTURAL RESULT.** Task: change the conditional table to the marginal of one nonnegative rational weighting of response assignments \((a_0,a_1,b_0,b_1)\), of total 1, shared across settings. Cost: the sum of absolute changes to the sixteen conditional cells. These assignments are comparison data, not four registered outcomes on a trial. |
| **T — total variation** | **CHOSEN; ASSUMED — STRUCTURAL RESULT.** Give the four settings weight \(1/4\) in both joint laws and use the \(1/2\) convention for total variation. **FORCED_FROM(L, T):** joint total variation is the conditional-cell cost divided by 8. Uniform setting weights are not needed to compute CHSH. |
| **N — signed representation** | **CHOSEN; ASSUMED — STRUCTURAL RESULT.** Task: keep every cell fixed. Compare all signed rational assignment lists of total 1 with those marginals. Cost: \(\sum_i\max(0,-w_i)\), not the number of negative entries. |
| **Calibration and phenomenal identification** | **OWED**, separately. An experimental reading needs preparation, setting, outcome and trial-selection calibration. An experiential reading needs terms for the occurring act and its particular manner of being present. Neither is supplied by a probability numerator. |

Write \(P\) for the normalized operator table, \(p=20P\) for its integer table, and \(M(w)\) for the conditional marginal table of weights \(w\). The exact minimum statements are
\[
\min_{L\ {\rm local}}\sum_{x,y,a,b}|P_{xy}(a,b)-L_{xy}(a,b)|=\frac45,\qquad
\min_{L\ {\rm local}}\operatorname{TV}_{\rm uniform}(P,L)=\frac1{10},
\qquad
\min_{\substack{\sum_i w_i=1\\M(w)=P}}\sum_i\max(0,-w_i)=\frac15.
\]

## 4. Proof or counterexample

### From the operators to all sixteen cells

**PROVED on paper — STRUCTURAL RESULT, conditional on Q and B.** In the following product the matrices denote their lifts to the two legs. Since \(A_x^2=I\) and \(C_y^2=25I\), the effects are \((I+aA_x)/2\) and \((5I+bC_y)/10\). Hence
\[
P_{xy}(a,b)=
\frac{\operatorname{plus}\phi\big((I+aA_x)(5I+bC_y)\big)}{40}.
\]
The factor \(40=2\cdot10\cdot2\) includes **both** effect denominators and the state norm squared.

For two real one-wing matrices \(F,G\), expansion at \(v=e_{00}+e_{11}\) gives \(v^T(F\otimes G)v=\sum_{ij}F_{ij}G_{ij}=\operatorname{tr}(F^TG)\). The single-wing terms vanish because the settings are traceless. For the pair terms, \(\operatorname{tr}(Z^2)=\operatorname{tr}(X^2)=2\) and \(\operatorname{tr}(ZX)=0\). Thus the four unnormalized pair values are \((6,6,8,-8)\). Setting \(c=(3,3,4,-4)\) in context order \(00,01,10,11\) gives
\[
20P_{xy}(a,b)=5+ab\,c_{xy}.
\]

| \(xy\) | \(20P(++)\) | \(20P(+-)\) | \(20P(-+)\) | \(20P(--)\) | \(E_{xy}\) |
|---|---:|---:|---:|---:|---:|
| 00 | 8 | 2 | 2 | 8 | \(3/5\) |
| 01 | 8 | 2 | 2 | 8 | \(3/5\) |
| 10 | 9 | 1 | 1 | 9 | \(4/5\) |
| 11 | 1 | 9 | 9 | 1 | \(-4/5\) |

Each context has positive cells summing to 20. Fixing either outcome and summing over the other gives 10 in every context. This yields normalization and both no-signalling equalities after dividing by 20. The score numerator is \(12+12+16-(-16)=56\), so \(S=56/20=14/5\), in agreement with the operator readout.

### Lower bounds and exclusion at every rational comparison scale

**PROVED on paper — STRUCTURAL RESULT.** For any candidate rational weighting, choose \(D=20k\), \(k>0\), clearing **its weights** as well as \(P\). At that scale `score_scale` gives \(56k\).

* **Change the cells.** For every `IsLocal` numerator table \(l\) at scale \(D\), `repair_floor` gives \(\texttt{l1}(kp,l)\ge 56k-2D=16k\). Division by \(D\) gives \(4/5\); division by \(8D\) gives \(1/10\). In particular a local table equal to \(P\) would have distance zero, so there is no such completion.
* **Keep the cells.** For every signed list \(m\) reproducing \(kp\) with `totalZ m = D`, its score is \(56k\) by cell equality. `signed_negativity_floor` gives \(4\,\texttt{negMass}(m)\ge56k-2D=16k\). Its normalized negative mass is at least \(4k/D=1/5\).

This rescaling matters: exclusion just for weights with denominator dividing 20 would not answer the stated question.

### Attainment, cell by cell

**Local witness — PROVED on paper — STRUCTURAL RESULT.** Number response assignments by their four bits \(a_0,a_1,b_0,b_1\), most significant first, with bit 1 positive. Each pair below consists of an assignment and its simultaneous sign reversal. Both members have the indicated weight.

| Only context in which the product misses the CHSH sign | Assignment indices | Weight of **each** |
|---|---|---:|
| 00 | 9, 6 | \(2/20\) |
| 01 | 14, 1 | \(2/20\) |
| 10 | 11, 4 | \(3/20\) |
| 11 | 15, 0 | \(3/20\) |

All other weights are zero. The weights sum to 1 and sign reversal balances each single-wing output. The four miss probabilities are \(4/20,4/20,6/20,6/20\). The resulting correlations are \((3/5,3/5,2/5,-2/5)\).

**Worked context \(10\).** The operator pair value is \(\operatorname{tr}(X(3Z+4X))=8\), giving \((9,1,1,9)/20\). In the local witness the pair \(11,4\) has opposite outcomes here. It contributes \(3/20\) to each off-diagonal cell; the other pairs contribute \(7/20\) to each diagonal cell. The repaired row is \((7,3,3,7)/20\), at row distance \(8/20\). Context \(11\) changes from \((1,9,9,1)/20\) to \((3,7,7,3)/20\), also at distance \(8/20\). The first two rows are unchanged. Total distance \(16/20\) attains the floor, so the same list attains the TV floor.

**Signed witness — PROVED on paper — STRUCTURAL RESULT.** Use `reconstruct` on the `Report` with scale 5, zero single-wing moments and pair numerators \(3,3,4,-4\). Its weight on signs \(a_0,a_1,b_0,b_1\) is
\[
w=\frac{5+3a_0(b_0+b_1)+4a_1(b_0-b_1)}{80}.
\]
`report_section` gives total numerator 80, zero single-wing moments and pair numerators \(16c_{xy}\). By `binary_cell_from_moments`, four times each signed cell numerator is \(80+ab\,16c_{xy}\). Thus **each** cell numerator is \(4(5+ab\,c_{xy})=4p_{xy}(a,b)\), as required at scale 80.

If \(b_0=b_1\), the weight numerator is 11 or \(-1\); if \(b_0=-b_1\), it is 13 or \(-3\). Each of the four values occurs four times. Negative mass is therefore \(4(1+3)/80=1/5\). Optimality follows from the matching floor, not from the choice of reconstruction.

If “local” is read over **real weights on the same sixteen assignments**, that is an additional **CHOSEN** number system. The two minima persist on paper: for local repair use density of rational probability vectors in the finite simplex and continuity of cell distance. For signed weights extend the unrestricted homogeneous signed-floor inequality by continuity *before* imposing the marginal equations; no approximation by exact signed solutions is needed. The attaining lists are already rational. No Lean statement over the reals is claimed.

**Strongest specific objection — REFUTED inference, STRUCTURAL RESULT.** Agreement with the operator score, even together with balanced single-wing marginals, does not check the operator-to-cell connection. For example, the unbiased table with correlations \((7/10,7/10,7/10,-7/10)\) also has \(S=14/5\), but its \(00,++\) cell is \(17/40\), not \(8/20\). A score-only test would accept it. The projector equality below tests a different quantity at each of the sixteen cells.

## 5. Actual verification evidence

**Paper receipt:** the trace expansion, row totals, both single-wing sums, score, local response pairs and four signed-weight values are checked above using exact integers. The supplied `independent_verification_receipt.json` covers the sixteen deterministic CHSH signs and the earlier G09 fixtures; it contains no T06 operator-to-cell or attaining-list check. G09’s prose and the supplied JSON give different checker hashes. Neither is a fresh hash or execution receipt for this packet.

**Lean 4.33 core-only review text — NOT RUN.** The code uses the pinned project modules. `bornCells` compares the lifted operator product directly with the cell formula; `upperL` and `upperZ` test the actual marginal maps. The inequalities quantify over arbitrary common rescalings.

```lean
import WitnessedDifference.TsirelsonOperatorSOS
import WitnessedDifference.ChshRepairFloor
import WitnessedDifference.SignedBellReconstruction
import WitnessedDifference.NoSignallingCore

namespace T06Review

open WitnessedDifference.ChshRepairFloor
open scoped WitnessedDifference.TsirelsonOperatorSOS
open WitnessedDifference.TsirelsonOperatorSOS
  (M4I pA0 pA1 rB0 rB1 rS5 scal plusφ rational_instance)
open WitnessedDifference.SignedBellReconstruction (Report reconstruct)
open WitnessedDifference.NoSignallingCore
  (NoSignalling aliceMarg bobMarg checkNoSignalling_sound)

def p (j : Nat) : Int :=
  let c : Int := if xb j then (if yb j then -4 else 4) else 3
  5 + sgn (ab j) * sgn (bb j) * c

def orient (pos : Bool) (m : M4I) : M4I := if pos then m else -m

def raw40 (j : Nat) : Int :=
  let a := if xb j then pA1 else pA0
  let c := if yb j then rB1 else rB0
  plusφ ((scal 1 + orient (ab j) a) * (scal 5 + orient (bb j) c))

theorem bornCells : ∀ j : Fin 16, raw40 j.val = 2 * p j.val := by decide

theorem cells : (List.range 16).map p =
    [8,2,2,8, 8,2,2,8, 9,1,1,9, 1,9,9,1] := by decide

def q (x y a b : Nat) : Int := p (8*x + 4*y + 2*a + b)

theorem probFacts :
    (∀ j : Fin 16, 0 < p j.val) ∧
    (∀ c : Fin 4, ctxTotal p c.val = 20) ∧
    (∀ x y s : Fin 2, aliceMarg 2 q x.val y.val s.val = 10 ∧
                        bobMarg 2 q x.val y.val s.val = 10) := by decide

theorem ns : NoSignalling 2 2 2 2 q := checkNoSignalling_sound (by decide)

theorem tabScore : score p = 56 := by decide

theorem operatorScore : score p = 2 * plusφ rS5 := by
  rw [tabScore, rational_instance.2.2.2.1] <;> decide

def row (i : Nat) : Assign := ⟨xb i, yb i, ab i, bb i⟩

def loc : List (Nat × Assign) :=
  [(2,row 9),(2,row 6),(2,row 14),(2,row 1),
   (3,row 11),(3,row 4),(3,row 15),(3,row 0)]

theorem upperL :
    IsLocal 20 (marg loc) ∧ l1 p (marg loc) = 16 ∧
    (List.range 16).map (marg loc) =
      [8,2,2,8, 8,2,2,8, 7,3,3,7, 3,7,7,3] :=
  ⟨⟨loc, by decide, fun _ _ => rfl⟩, by decide, by decide⟩

def moments : Report := ⟨5,0,0,0,0,3,3,4,-4⟩

def z : List (Int × Assign) :=
  (reconstruct moments).map fun e =>
    (e.2, ⟨e.1.a0, e.1.a1, e.1.b0, e.1.b1⟩)

theorem upperZ :
    totalZ z = 80 ∧ negMass z = 16 ∧
    ∀ j : Fin 16, margZ z j.val = 4 * p j.val := by decide

theorem scaledAbs (k : Nat) :
    absI (score (scaleT k p)) = 56 * (k : Int) := by
  rw [score_scale, tabScore]
  have hk := Int.natCast_nonneg k
  unfold absI
  split <;> omega

theorem lowerL (k : Nat) (l : Nat → Int) (hl : IsLocal (20*k) l) :
    16 * (k : Int) ≤ l1 (scaleT k p) l := by
  have h := repair_floor (20*k) (scaleT k p) l hl
  rw [scaledAbs, Int.natCast_mul] at h
  omega

theorem exclusion (k : Nat) (hk : 0 < k) :
    ¬ IsLocal (20*k) (scaleT k p) := by
  intro hl
  have h := lowerL k _ hl
  rw [l1_self] at h
  omega

theorem lowerZ (k : Nat) (m : List (Int × Assign))
    (ht : totalZ m = 20 * (k : Int))
    (hc : ∀ j, j < 16 → margZ m j = scaleT k p j) :
    4 * (k : Int) ≤ negMass m := by
  have hs : score (margZ m) = score (scaleT k p) := by
    unfold score
    apply WitnessedDifference.EmpiricalRepair.sum_congr
    intro j hj
    rw [hc j hj]
  have h := signed_negativity_floor m
  rw [hs, scaledAbs, ht] at h
  omega

#print axioms bornCells
#print axioms cells
#print axioms probFacts
#print axioms ns
#print axioms operatorScore
#print axioms upperL
#print axioms upperZ
#print axioms lowerL
#print axioms exclusion
#print axioms lowerZ

end T06Review
```

| Receipt item | Status |
|---|---|
| Governance | Supplied root `AGENTS.md` read. `CONTRIBUTING.md`, any additional applicable instructions, and the checkout itself: **NOT_INSPECTED**. |
| Execution | Shell commands, Lean elaboration/kernel check, Lean build, Rust build/tests: **NOT RUN**. Exit status, build output and fresh `#print axioms` output: unavailable. |
| Implementation | **NOT_IMPLEMENTED** as a tracked change by this review. The paper results are not a kernel receipt; successful elaboration of this text is **NOT_PROVED** here. |
| Scope | No edits, delegated calls, repair calls, gate changes or publication actions. The local N3 branch was not used. Spend, elapsed time and actual runtime configuration: unavailable. |

## 6. Remaining interpretive obligation

The obstruction survives delivery of every cell. It is a failure of **one common nonnegative weighting**, not a failure to decode a sparse report. The signed witness keeps the table but gives up nonnegativity; the local witness keeps nonnegativity but changes the table. Neither move describes how someone distinguishes an outcome.

For Jeremy’s **FIRST-PERSON ANCHOR**, the starting proposal is distinguishing as an occurring act, including its particular manner of being present—not assigning a sign to an object already supplied. On the main route **P**, that experiential meaning is **CHOSEN — PHENOMENAL STARTING TERM**; a further law would earn content by predicting a distinction in manner identifiable apart from the Bell score. On the serious alternative **U**, occurring distinction comes first in the **order of specification**, not in physical time. U would owe separate maps to the physical readout and the phenomenal contrast, and a test of what the two maps preserve. That connection is a **CONJECTURE — BRIDGE CLAIM**. Route **D** would instead owe a derivation from terms without experiential meaning. Presence, particular character, felt unity, participation and continuity are **NOT_DERIVABLE_UNDER_STATED_TERMS** of this table.

Jeremy’s objection to AGI/ASI as undefined absolutes remains his stated position, not a theorem about machines or just a question of certification. The G09 review, commentary attributed to Claude Fable 5.2, and the unattributed Track P proposal are distinct sources; none is a receipt of a T06 measurement or experience.

**Stopping verdict:** the mathematical completion criterion is met on paper. Stop at specialization of the two existing floors. **One bounded next action:** in a separately authorized verification pass, read the applicable contribution instructions and check this scratch text against the pinned imports, preserving its hash, the import revision, actual Lean output, dependency report and exit status. Do not take it as a build dependency before that receipt.

**Executive handoff.** The useful connection is the sixteen-cell projector calculation, not a second derivation of the CHSH bound. It fixes denominator 20 and distinguishes the operator table from other tables with the same score. An eight-entry local list attains cell distance \(4/5\) and uniform-setting TV \(1/10\); the existing signed reconstruction attains negative mass \(1/5\) while preserving every cell. Both lower bounds cover arbitrary rational weight denominators. The remaining technical item is a focused kernel receipt. The remaining interpretive item is different: no entry in either list identifies the occurring act of reading a result or how it is present.