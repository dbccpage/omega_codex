## 1. Existing result reused

**Counting every scheduled trial fixes the denominator. It does not fix how often the two detectors click together.** On the supplied \(S_0=8/3\) table, two detectors that each click on half the trials give an all-trial CHSH score of \(7/6\) under independent erasure and \(7/3\) under shared all-or-none erasure. Only the second score exceeds \(2\). Neither calculation discards a trial.

**CHECKED — STRUCTURAL RESULT**, against the supplied source text at `omega_codex@c2459e8700cea40e0d9287dcf48fd0f267dbc50c`:

| Path | Declarations reused | What they supply |
|---|---|---|
| `lean4/WitnessedDifference/ChshRepairFloor.lean` | `Assign`, `ind`, `marg`, `total`, `IsLocal`, `marg_append`, `total_append`, `local_score_bound` | Locality is a single nonnegative weighting of response rows reproducing every cell. Its score lies between \(-2D\) and \(2D\) at integer scale \(D\). |
| Same path | `isoT`, `iso_score`, `ctxTotal`, `score` | `isoT 3 2` has context mass \(12\) and score numerator \(32\). The controls below transform its cells, not a hardcoded score. |
| `lean4/WitnessedDifference/NoSignallingCore.lean` | `applyBobKernel`, `local_bob_kernel_marginal`, `add_noSignalling`, `scale_noSignalling` | A normalized one-wing channel preserves the distant marginal after accounting for scale. This is not by itself preservation of `IsLocal`. |
| `lean4/WitnessedDifference/EmpiricalModel.lean` | `chsh`, `chsh_deterministic_le` | Supplies the \(+,+,+,-\) orientation and the deterministic-row bound underlying the mixture bound. |

G05 supplied the scheduled-slot and local \(+1\)-latch protocol in `experiments/gerunds_reunion_astra/G05_output.md` against its earlier baseline `40baab7b09c37182eba90b447afddadae48c2daa`. G09 identified the rational fixture. The team report supplied the singlet threshold calculation; the assigned T08 assessment supplied the two half-efficiency controls. The proposal here is the **cell transformation and its explicit local witness**, with the joint flag law kept visible from input to score. No new Bell bound or completion framework is needed.

## 2. Precise missing connection

Three independence statements do different jobs:

1. **The joint flag law is fixed across setting pairs.** The same four branch weights enter all four correlations.
2. **Within each setting pair, the flag pair is independent of the underlying outcome pair.** A branch uses the original outcome table, not a table selected by which detectors clicked.
3. **The two flags are independent of each other.** Only this additional term licenses computing the double-detection probability as the product of the efficiencies.

The first two specify the channel reviewed here. The third selects one member of that channel family. Unbiased signs remove the single-detection terms from the correlation; unbiased signs do not supply any of the three independence statements.

## 3. Exact statement and inputs, with explicit `Terms`

| Terms | Contribution | Evidence; role |
|---|---|---|
| **CHOSEN:** scheduled attempt as trial unit; two settings per wing; signs \(\pm1\); local \(+1\) latch on a miss | One sign per wing per slot, including a double miss. A lost report is not a miss in the detector gate. | ASSUMED; PHYSICAL BENCHMARK |
| **CHOSEN:** nonnegative conditional table \(P_{xy}(a,b)\) of mass one for each of the four contexts | Supplies the ideal sign law in a scoped probability model. It need not have a local completion. | ASSUMED; STRUCTURAL RESULT |
| **CHOSEN:** detection bits \(u,v\) and nonnegative weights \(q_{uv}\) summing to one, with \(\Pr(a,b,u,v\mid x,y)=P_{xy}(a,b)q_{uv}\) | Supplies the joint weighting law, independent of settings and of the sign pair within each context. Bit \(1\) means detect. | ASSUMED; STRUCTURAL RESULT |
| **CHOSEN for the simplified score:** both ideal sign means vanish **in each context** | Eliminates the two single-detection contributions. Not required for normalization or locality preservation. | ASSUMED; STRUCTURAL RESULT |
| **FORCED_FROM**(joint weights, latch, ideal table, CHSH signs): transformed table and score | Gives the all-trial prediction. For rational inputs at scales \(D,K>0\), the output scale is \(DK\). These denominators are numerical scales, not clock calibrations. | PROVED on paper; STRUCTURAL RESULT |
| **CHOSEN only for the independent control:** product flag law. **CHOSEN only for the shared control:** \(u=v\) | Gives two different channels on the same ideal table. | ASSUMED control inputs; STRUCTURAL RESULT |
| **OWED:** physical calibration of slots, clicks, signs, and loss law; **OWED separately:** phenomenal identification | No timing offset, dynamical phase, or physical boundary term enters the channel identity. A probability weight supplies none of these. | PHYSICAL BENCHMARK; BRIDGE CLAIM, respectively |

Define the local map \(L_1(a)=a,\ L_0(a)=+1\). The output table is
\[
 P'_{xy}(i,j)=
 \sum_{a,b,u,v} P_{xy}(a,b)q_{uv}
       \mathbf1_{i=L_u(a)}\mathbf1_{j=L_v(b)} .
\]
This is a mixture of four pairs of local maps, not necessarily a product of two independently randomized maps.

Write \(\eta_A=\Pr(u=1)\), \(\eta_B=\Pr(v=1)\), \(p=\Pr(u=v=1)\). In the order **both detect, A only, B only, neither**, the weights are
\[
 (q_{11},q_{10},q_{01},q_{00})
 =(p,\eta_A-p,\eta_B-p,1-\eta_A-\eta_B+p).
\]
The exact admissible interval is
\[
 I=\big[\max(0,\eta_A+\eta_B-1),\,\min(\eta_A,\eta_B)\big].
\]
Indeed, these are precisely the four nonnegativity constraints, and every \(p\in I\) gives a normalized flag law.

**Claim — PROVED on paper; STRUCTURAL RESULT.** The channel preserves normalization and takes local input tables to local output tables. With unbiased ideal signs and \(S_0=E_{00}+E_{01}+E_{10}-E_{11}\), the possible all-trial scores at fixed efficiencies are **exactly**
\[
 \boxed{\ \big\{\,2(1-\eta_A-\eta_B)+(S_0+2)p:\ p\in I\,\big\}.\ }
\]
Thus the efficiencies determine an interval rather than, in general, one score. This formulation also handles the cases where the interval collapses or \(S_0=-2\).

## 4. Proof or counterexample

**Normalization and locality.** Every summand contributing mass \(P_{xy}(a,b)q_{uv}\) has exactly one destination \((L_u(a),L_v(b))\). Output masses are nonnegative and their sum is \(1\) in each context. In particular,
\[
 P'^A_{xy}(i)=\eta_A P^A_{xy}(i)+(1-\eta_A)\mathbf1_{i=+1};
\]
the corresponding Bob formula interchanges the wings. Hence a no-signalling input stays no-signalling.

For the stronger locality statement, take an `IsLocal` witness at scale \(D\). For each of its entries \((n,t)\), where \(t=(A_0,A_1,B_0,B_1)\), and each flag pair with numerator \(k_{uv}=Kq_{uv}\), emit the entry
\[
 \left(nk_{uv},
   (L_u(A_0),L_u(A_1),L_v(B_0),L_v(B_1))\right).
\]
The new list has total \(DK\). Reading coordinates \(x,y\) of a transformed row gives exactly the same signs as reading \(x,y\) first and latching afterward. Summing the matching entries therefore gives \(DK P'_{xy}(i,j)\) for **every** cell. Repeated rows can stay in the list. This constructs the witness without inferring locality from a nonviolating score. With probability weights instead of integer numerators the same construction assigns mass \(w(t)q_{uv}\).

**Score.** Let \(\mu^A_{xy},\mu^B_{xy}\) be the two ideal sign means. The product readout on the four branches is respectively \(ab,a,b,1\), so
\[
 E'_{xy}=q_{11}E_{xy}+q_{10}\mu^A_{xy}
                       +q_{01}\mu^B_{xy}+q_{00}.
\]
This step uses the factorization in §3; equal click rates do not justify using the original \(E_{xy}\) on the first branch. Under the unbiased-sign terms the middle terms vanish. Since the CHSH signs sum to \(2\),
\[
 S'=q_{11}S_0+2q_{00}
    =pS_0+2(1-\eta_A-\eta_B+p).
\]
Every \(p\in I\) is realized by drawing the corresponding flag pair independently of the input, establishing the stated range.

**Worked example — CHECKED by exact arithmetic on paper; STRUCTURAL RESULT.** In sign order \((++,+-,-+,--)\), `isoT 3 2` has counts \((5,1,1,5)\) for \(00,01,10\) and \((1,5,5,1)\) for \(11\), each out of \(12\). Both single-wing counts are \(6:6\). Use denominator \(4\) for both flag laws:

| Flag weights out of 4 | \((\eta_A,\eta_B,p)\) | Output counts for each of \(00,01,10\), out of 48 | Output counts for \(11\), out of 48 | All-trial \(S'\) |
|---|---|---|---|---:|
| Independent: \((1,1,1,1)\) | \((1/2,1/2,1/4)\) | \((29,7,7,5)\) | \((25,11,11,1)\) | \((3\cdot20-4)/48=7/6\) |
| Shared all-or-none: \((2,0,0,2)\) | \((1/2,1/2,1/2)\) | \((34,2,2,10)\) | \((26,10,10,2)\) | \((3\cdot40-8)/48=7/3\) |

For example, the independent \(00,++\) count is \(5+6+6+12=29\): both signs positive, Alice positive with Bob defaulted, Bob positive with Alice defaulted, or both defaulted. The different scores are not a coincidence-window effect. At these margins the score is \(14p/3\); it exceeds \(2\) exactly when \(p>3/7\). The claim that marginal efficiency suffices is **REFUTED — STRUCTURAL RESULT**. Passing this one oriented score test in the independent row is not a completion certificate.

**Singlet benchmark — PROVED on the imported model terms; PHYSICAL BENCHMARK.** For the task \(S'>2\), vary only the common efficiency \(\eta\) in G05's ideal \(S_0=2\sqrt2\), unbiased, independent-erasure comparison, with efficiency as the cost. Then
\[
 S'-2=\eta\big[(2\sqrt2+2)\eta-4\big].
\]
The strict boundary is \(\eta>2(\sqrt2-1)\), about \(82.84\%\); equality at that boundary is not a violation. For shared all-or-none erasure, the same ideal input instead gives \(S'=2+\eta(S_0-2)\). These are ensemble scores, not finite-run rejections. For a different efficiency task that varies state preparation and considers background, see P. H. Eberhard, [*Background level and counter efficiencies required for a loophole-free Einstein-Podolsky-Rosen experiment*](https://doi.org/10.1103/PhysRevA.47.R747) (1993). Its text was **NOT_INSPECTED** in this call and no numerical result from it is used here.

**Strongest specific objection: even measuring all four flag frequencies does not establish the channel terms.** Start with independent fair signs \(a,b\) at every context (\(S_0=0\)). Share an independent fair sign \(r\); locally click just when \(a=r\) or \(b=r\), respectively. The four flag pairs each have probability \(1/4\). Even conditioning on \(a,b\), *each flag separately* still has detection probability \(1/2\). Yet when \(r=+1\) both latched outputs are \(+1\), and when \(r=-1\) the latched pair is the original \((a,b)\). Thus \(E'_{xy}=1/2\) and \(S'=1\), whereas inserting \(p=q_{00}=1/4\) into the simplified formula gives \(1/2\). The **pair** of flags selects outcome information. This local counterexample counts every trial; it distinguishes testing marginal fairness from supplying joint outcome independence.

## 5. Actual verification evidence

**Receipt for this call.** The supplied `AGENTS.md`, module excerpts, G05, G09, and team-report text were read. The cell arithmetic, flag construction, and witness argument above are paper checks. The team report describes earlier isolated Lean checks on G09; those are reported prior results, not a T08 kernel receipt. `CONTRIBUTING.md`, further applicable instructions, the checkout, and the installed toolchain were **NOT_INSPECTED**. Lean, Rust, shell commands, and dependency inspection: **NOT RUN**. No tracked implementation (**NOT_IMPLEMENTED** in this call), edits, pilot, gate changes, or delegated calls. Spend, elapsed time, and actual runtime configuration: unavailable.

**Lean 4.33 core-only review text — NOT RUN.** A list of \(K\) equally weighted masks represents a rational joint law by repetition. `moments` states normalization and the product readout for each branch; `lossLocal` constructs the weighted-list lift at the output scale. `controls` computes the flag counts, context totals and scores from the transformed repository fixture. The dependency queries are included, not reported as output.

```lean
import WitnessedDifference.ChshRepairFloor

namespace T08
open WitnessedDifference.ChshRepairFloor
open WitnessedDifference.EmpiricalModel (chsh)

abbrev Flag := Bool × Bool

structure Terms where
  flags : List Flag
  positive : 0 < flags.length

structure Row where
  pp : Int
  pm : Int
  mp : Int
  mm : Int

def read4 (p : Nat → Int) (c : Nat) : Row :=
  ⟨p (4*c+3), p (4*c+2), p (4*c+1), p (4*c)⟩

def atSign (r : Row) (a b : Bool) : Int :=
  if a then (if b then r.pp else r.pm) else (if b then r.mp else r.mm)

def mass (r : Row) := r.pp + r.pm + r.mp + r.mm
def corr (r : Row) := r.pp - r.pm - r.mp + r.mm
def meanA (r : Row) := r.pp + r.pm - (r.mp + r.mm)
def meanB (r : Row) := r.pp + r.mp - (r.pm + r.mm)

def branch : Flag → Row → Row
  | (true, true), r   => r
  | (true, false), r  => ⟨r.pp + r.pm, 0, r.mp + r.mm, 0⟩
  | (false, true), r  => ⟨r.pp + r.mp, r.pm + r.mm, 0, 0⟩
  | (false, false), r => ⟨mass r, 0, 0, 0⟩

theorem moments (d : Flag) (r : Row) :
    mass (branch d r) = mass r ∧
    corr (branch d r) =
      (if d.1 then (if d.2 then corr r else meanA r)
       else (if d.2 then meanB r else mass r)) := by
  rcases d with ⟨u,v⟩
  cases u <;> cases v <;> constructor <;>
    simp [branch, mass, corr, meanA, meanB] <;> omega

-- b counts double detections; z counts double misses.
-- The e's are ideal correlation numerators at scale D.
theorem unbiasedSum (b z D e f g h : Int) :
    chsh (b*e+z*D) (b*f+z*D) (b*g+z*D) (b*h+z*D) =
      b * chsh e f g h + 2*(z*D) := by
  simp only [chsh, Int.mul_add, Int.mul_sub] <;> omega

def push (d : Flag) (p : Nat → Int) (j : Nat) : Int :=
  atSign (branch d (read4 p (j/4))) (ab j) (bb j)

def loss : List Flag → (Nat → Int) → Nat → Int
  | [], _, _ => 0
  | d :: ds, p, j => push d p j + loss ds p j

def latch (d s : Bool) : Bool := if d then s else true

def maskRow (d : Flag) (t : Assign) : Assign :=
  ⟨latch d.1 t.a0, latch d.1 t.a1, latch d.2 t.b0, latch d.2 t.b1⟩

theorem basis (d : Flag) (t : Assign) (j : Fin 16) :
    push d (ind t) j.val = ind (maskRow d t) j.val := by
  rcases d with ⟨u,v⟩
  rcases t with ⟨a,b,c,e⟩
  cases u <;> cases v <;> revert a b c e j <;> decide

theorem consCell (w : Nat) (t : Assign) (m : List (Nat × Assign)) (j : Nat) :
    marg ((w,t)::m) j = (w : Int) * ind t j + marg m j := by
  cases h : agree t j <;> simp [marg, ind, h]

theorem pushCons (d : Flag) (w : Nat) (t : Assign)
    (m : List (Nat × Assign)) (j : Nat) :
    push d (marg ((w,t)::m)) j =
      (w : Int) * push d (ind t) j + push d (marg m) j := by
  rcases d with ⟨u,v⟩
  cases u <;> cases v <;> cases ha : ab j <;> cases hb : bb j <;>
    simp [push, atSign, branch, read4, mass, ha, hb, consCell, Int.mul_add] <;>
    omega

def liftRows (d : Flag) (m : List (Nat × Assign)) :=
  m.map (fun e => (e.1, maskRow d e.2))

theorem totalLift (d : Flag) (m : List (Nat × Assign)) :
    total (liftRows d m) = total m := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    rcases e with ⟨w,t⟩
    change w + total (liftRows d m) = w + total m
    rw [ih]

theorem margLift (d : Flag) (m : List (Nat × Assign)) (j : Fin 16) :
    marg (liftRows d m) j.val = push d (marg m) j.val := by
  induction m with
  | nil =>
    rcases d with ⟨u,v⟩
    cases u <;> cases v <;> simp [liftRows, marg, push, atSign, branch, read4, mass]
  | cons e m ih =>
    rcases e with ⟨w,t⟩
    change marg ((w,maskRow d t)::liftRows d m) j.val =
      push d (marg ((w,t)::m)) j.val
    rw [consCell, pushCons, ih, basis d t j]

theorem pushLocal {D : Nat} {p : Nat → Int} (hp : IsLocal D p) (d : Flag) :
    IsLocal D (push d p) := by
  obtain ⟨m, hm, h⟩ := hp
  refine ⟨liftRows d m, (totalLift d m).trans hm, ?_⟩
  intro j hj
  have hr : read4 p (j/4) = read4 (marg m) (j/4) := by
    unfold read4
    rw [h (4*(j/4)+3) (by omega), h (4*(j/4)+2) (by omega),
        h (4*(j/4)+1) (by omega), h (4*(j/4)) (by omega)]
  calc
    push d p j = push d (marg m) j := by simp only [push, hr]
    _ = marg (liftRows d m) j := (margLift d m ⟨j,hj⟩).symm

theorem lossLocal {D : Nat} {p : Nat → Int} (hp : IsLocal D p) (ds : List Flag) :
    IsLocal (D * ds.length) (loss ds p) := by
  induction ds with
  | nil => exact ⟨[], by simp [total], fun _ _ => rfl⟩
  | cons d ds ih =>
    obtain ⟨m, hm, h⟩ := pushLocal hp d
    obtain ⟨n, hn, k⟩ := ih
    refine ⟨m ++ n, ?_, ?_⟩
    · simp only [total_append, hm, hn, List.length_cons, Nat.mul_succ] <;> omega
    · intro j hj
      change push d p j + loss ds p j = marg (m ++ n) j
      rw [marg_append, h j hj, k j hj]

def independent : Terms :=
  ⟨[(true,true), (true,false), (false,true), (false,false)], by decide⟩
def shared : Terms :=
  ⟨[(true,true), (true,true), (false,false), (false,false)], by decide⟩

def counts (t : Terms) : Nat × Nat × Nat × Nat :=
  let ds := t.flags
  (ds.length, (ds.filter (fun z => z.1)).length,
   (ds.filter (fun z => z.2)).length, (ds.filter (fun z => z.1 && z.2)).length)

def out (t : Terms) := loss t.flags (isoT 3 2)

theorem controls :
    counts independent = (4,2,2,1) ∧ counts shared = (4,2,2,2) ∧
    (∀ c : Fin 4, ctxTotal (out independent) c.val = 48 ∧
                  ctxTotal (out shared) c.val = 48) ∧
    score (out independent) = 56 ∧ score (out shared) = 112 := by decide

#print axioms moments
#print axioms unbiasedSum
#print axioms lossLocal
#print axioms controls
end T08
```

## 6. Remaining interpretive obligation

**Physical and record scope.** To score an actual run, retain each wing's run/slot key, setting, detection flag, latched sign, gate time, and protocol version. The decoder uses the shared slot list and flag/sign codebook; an irrecoverable row leaves the fixed-run analysis incomplete. The signs suffice for the score, but not for reconstructing the flag law. Even a complete flag tally does not reveal the ideal signs on missed trials. Applicability of the channel to hardware is **NOT_PROVED**.

No elapsed-time or transmission bound enters T08. G01's V and H compare a two-planet-hour **dwell** with 40 Julian years (\(R=175{,}320\)) and 40 hours (\(R=20\)), respectively. With \(d=2\,\mathrm h\), round-trip readings retain the travel terms \(Rd+T_M,\ d+T_P\). In the scoped stationary spacetime calculation, reception during \([t_1,t_2]\) maps to ship emission during \([\tau_M(t_1-\mathcal T),\tau_M(t_2-\mathcal T)]\). This does not set a detector efficiency or a file-transfer duration. A transfer budget for the keyed rows would need usable bandwidth on the receiving clock, including information-bearing timing and other side channels.

**Phenomenal scope.** Jeremy's **FIRST-PERSON ANCHOR** is naming or distinguishing as an occurring act, including its particular manner of being present. On the main route P that manner is **CHOSEN, ASSUMED — PHENOMENAL STARTING TERM**. Reading a default sign now is not undergoing the missed registration. A presented absence, no click in a specified gate, missing evidence, and a proposed absence of experience are distinct. On alternative U the occurring distinction has priority **in the order of specification**, not in physical time; a law connecting its physical and phenomenal readings remains a **CONJECTURE — BRIDGE CLAIM**. Route D owes an identification from terms not already experiential. Presence, particular character, felt unity, participation, and continuity are **NOT_DERIVABLE_UNDER_STATED_TERMS** from the flag table. Neither the commentary attributed to Claude Fable 5.2 nor the unattributed Track P proposal supplies that identification. Jeremy's objection to AGI/ASI as undefined absolutes remains his stated position, not a theorem about devices or just a certification concern.

**Stopping verdict:** the T08 completion criterion is met on paper. Reject a product substitution without the flag-independence term. **One bounded next action:** in a later authorized verification slice, read the applicable contribution instructions and kernel-check only the displayed review text against the pinned modules in isolation, retaining the exact text hash, dependency output, and exit status. Until then it is not an implementation dependency.

### Executive handoff

Keep the joint detection probability in the prediction. With a fixed joint flag law independent of the ideal sign pair in each context, single detections contribute zero correlation for unbiased signs, double detections carry \(S_0\), and double misses contribute \(2q_{00}\). The same four-way split gives a direct locality witness: replace the missed wing’s two response coordinates by \(+1\) and weight the resulting row by the branch probability.

The half-efficiency controls give \(56/48\) and \(112/48\) on the same input. That difference survives complete delivery of every latched sign. Conversely, even complete delivery of both **flags** does not establish independence from the ideal outcomes. Record the flags to distinguish the two loss laws; supply separate physical terms for why either law applies. Use \(82.84\%\) only for the stated independent-erasure singlet comparison. The paper result is ready for review; the Lean text has no fresh kernel receipt.