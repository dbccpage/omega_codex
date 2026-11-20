## 1. Existing result reused

**A tally counts elapsed time here because each forward edge is calibrated against an ideal clock on a specified timelike segment.** Addition then extends the calibration to a history. Subtraction enters only when comparing two histories. In the control, the traveller’s return adds **4** proper units; the traveller accumulates **8**, the stationary reference accumulates **10**, and reference minus traveller is **+2**.

The following source receipt is **CHECKED · STRUCTURAL RESULT** against the supplied text at `omega_codex@c2459e8700cea40e0d9287dcf48fd0f267dbc50c`, not against a fresh build.

| Pinned path and declarations | Reuse in T03 |
|---|---|
| `lean4/Reasoning/WalkHolonomy.lean`: `Graph`, `Walk`, `Walk.tally`, `Walk.tally_append`, `Walk.tally_reverse` | Use the existing walk and tally unchanged. The tally of \(p\) followed by the formal reverse of \(q\) is \(W(p)-W(q)\). |
| Same path: `reunion`, `reunion_tallies`, `reunion_scream` | Reuse only the three-vertex incidence pattern from `reunion`. Its weights give \(40-2=38\) in its own common unit; they are **not** the weights of the moving-clock control. |
| `lean4/WitnessedDifference/PathAction.lean`: `action_append`, `additive_is_action`, `additive_unique` | On the declared finite paths, an additive value zero on empty paths is the sum of its one-step values. T03 needs a physical reason for the **one-step values**, not another path-sum theorem. |
| `lean4/WitnessedDifference/ClockComparison.lean`: `Tick.readout_advances`, `EventMatch.offset`, `EventMatch.equalized_iff`, `closed_sum_shiftOrigin` | Increasing readings, corrections to matched readings, and invariance of a closed offset sum are distinct from a clock-rate law. None selects the proper duration of a moving leg. |

## 2. Precise missing connection

The missing connection is an **edgewise calibration that survives subdivision**. Matching the final difference is too weak: even matching *both final clock totals* can conceal wrong durations on the individual legs.

For a calibrated graph \(G\), let \(H_G(a,b)\) contain only forward histories from \(a\) to \(b\). There is an inclusion \(i:H_G(a,b)\to\mathrm{Walk}_G(a,b)\), but no physical reverse operation is needed on \(H_G\). With \(\epsilon>0\) the physical duration represented by one graph tick, the proposed interface is
\[
\begin{aligned}
\tau(p)&=\epsilon W(i(p))\ \ge 0,\\
\tau(p\cdot q)&=\tau(p)+\tau(q),\\
\Delta\tau(p,q)&=\epsilon W\!\left(i(p)\cdot i(q)^{-1}\right)
                 =\tau(p)-\tau(q) \qquad (p,q\in H_G(a,b)).
\end{aligned}
\]
The first line needs the metric, trajectories, and ideal-clock interpretation. The last line then uses `Walk.tally_append` and `Walk.tally_reverse`. The signed loop lives in `Walk`, **not** in \(H_G\).

**New proposal:** the typed restriction to calibrated forward edges and its map into the existing signed comparison. **Not new:** proper time in special relativity, path addition, or sign reversal. The moving-clock rate is a physical input; see Einstein, [*Zur Elektrodynamik bewegter Körper* (1905), §4](https://doi.org/10.1002/andp.19053221004).

## 3. Exact statement and inputs (with explicit `Terms`)

| Terms | Choice or dependence; contribution | Evidence | Role |
|---|---|---|---|
| Metric, future direction, clock law | **CHOSEN:** a scoped \(1+1\) inertial chart, \(c=1\), \(d\tau^2=dt^2-dx^2\), \(dt>0\) on nonempty legs. An ideal clock records the positive proper increment. The chart is not a starting term for occurring distinction. | ASSUMED | PHYSICAL BENCHMARK |
| Histories and matches | **CHOSEN:** departure \(A=(0,0)\), turn \(B=(5,3)\), reunion \(C=(10,0)\), with coordinates ordered \((t,x)\). Each edge is straight; the turn is a corner with no dwell. Both histories start at \(A\) and finish at \(C\). | ASSUMED | PHYSICAL BENCHMARK |
| Unit, scale, origins | **CHOSEN:** one common physical time unit and a positive integer \(D\) for encoding; \(\epsilon=1/(5D)\) in that unit. A leg is one undecomposed instance at the selected resolution; its *number of ticks* comes from calibration. For instrument readings \(r_i=b_i+s_i\tau_i\), origins \(b_i\) cancel in increments; positive scales \(s_i\) must be supplied to convert the increments. | ASSUMED | PHYSICAL BENCHMARK |
| `Rate`, edge size \(k\), `Terms` | **CHOSEN:** represent a leg by \((\Delta t,\Delta x)=\epsilon k(5,d)\), \(k>0\). **FORCED_FROM(metric, future direction, \(d\)):** positive \(h\) satisfying \(h^2+d^2=25\), when it exists in the tick encoding. The graph weight is \(hk\), not a freely fitted integer. | PROVED on these terms | PHYSICAL BENCHMARK |
| Forward history, inclusion, ordered comparison | **CHOSEN:** the forward subtype, common ends and numerator order. **FORCED_FROM(edge calibration, `Walk.tally_append`, `Walk.tally_reverse`):** the three equations in §2. | PROVED on paper | STRUCTURAL RESULT |
| Boundary, phase, weighting | An endpoint term \(b(v)-b(u)\) is **CHOSEN** only for the counterexample below. It is not a constant clock origin. No phase or probability weighting law is used. | CHECKED in the construction | STRUCTURAL RESULT |
| Link to actual clocks or experienced duration | **OWED:** instrument fidelity for a measured trip; a separate identification for any claim about how long an act felt or how it was present. | ASSUMED only for the ideal clock; phenomenal link NOT_PROVED | PHYSICAL BENCHMARK / BRIDGE CLAIM, respectively |

**Subdivision statement.** Split an edge of size \(i+j\) at the point reached after size \(i\), using the same velocity on both pieces. The displacements add, and the duration in ticks is \(h(i+j)=hi+hj\). This replaces one edge by two in a refined graph; it does not assert equality of the walk syntax. For any finite rational subdivision of the control, choose a common \(D\) for the coordinate durations before constructing the two walks. Increasing \(D\) by a factor multiplies every tick count by that factor and divides \(\epsilon\) by it. No rounding, and no discreteness of physical time, is required.

## 4. Proof or counterexample

**Worked control — PROVED on paper · PHYSICAL BENCHMARK.**

| Physical edge | \((\Delta t,\Delta x)\) | Positive proper increment | Graph ticks at \(D=1\) |
|---|---:|---:|---:|
| Reference \(A\to C\) | \((10,0)\) | \(10\) | \(50\) |
| Outward \(A\to B\) | \((5,3)\) | \(\sqrt{25-9}=4\) | \(20\) |
| Homeward \(B\to C\) | \((5,-3)\) | \(\sqrt{25-9}=4\) | \(20\) |

For example, splitting the outward coordinate duration as \(2+3\) gives proper increments \(8/5+12/5=4\). The homeward edge reverses **spatial velocity**, not time orientation: it ends at \(C\), whereas the formal reverse of \(A\to B\) ends at \(A\). Their tallies are \(+20\) and \(-20\) ticks respectively.

On the forward subtype, every summand is nonnegative. Joining histories preserves that subtype, and `Walk.tally_append` gives additivity. The reference-first comparison loop tallies \(50-(20+20)=10\) ticks, or **+2 proper units**. Swapping the histories gives **−2**, without changing either clock’s elapsed time.

**Strongest specific objection — REFUTED · PHYSICAL BENCHMARK:** “Positive additive weights with the right reunion readings suffice for calibration.” Add the endpoint term \(b(v)-b(u)\), where \(b(t,x)=x/3\) in the chosen units. The three physical edge values in table order become **10, 5, 3**. They stay positive, add under subdivision, and give the same reunion readings **10 and 8** and the same signed difference **2**. Yet the moving edges fail the metric test: neither \(5^2\) nor \(3^2\) equals \(5^2-3^2=16\). This is why the interface checks each rate, not just the loop.

**Lean 4.33 candidate proof text — NOT RUN.** The only import is the supplied core-only repository walk module. `Rate.metric` is a field to be discharged for each rate; the three concrete rates supply its proof. Tick arithmetic below is integral; division by the shared \(5D\) interprets it in physical units.

```lean
import Reasoning.WalkHolonomy

set_option autoImplicit false
namespace T03
open OmegaCodex.Reasoning.WalkHolonomy

structure Rate where
  dx5 : Int
  tau5 : Nat
  positive : 0 < tau5
  metric : (tau5 : Int) * (tau5 : Int) + dx5 * dx5 = 25

def restRate : Rate := ⟨0, 5, by decide, by decide⟩
def outRate  : Rate := ⟨3, 4, by decide, by decide⟩
def homeRate : Rate := ⟨-3, 4, by decide, by decide⟩

def ticks (r : Rate) (k : Nat) : Nat := r.tau5 * k

theorem subdivide (r : Rate) (i j : Nat) :
    ticks r (i + j) = ticks r i + ticks r j :=
  Nat.mul_add r.tau5 i j

structure Terms (n m : Nat) where
  D : Nat
  Dpos : 0 < D
  src : Fin m → Fin n
  dst : Fin m → Fin n
  t : Fin n → Int
  x : Fin n → Int
  rate : Fin m → Rate
  k : Fin m → Nat
  kpos : ∀ e, 0 < k e
  timeFit : ∀ e, t (dst e) - t (src e) = 5 * (k e : Int)
  spaceFit : ∀ e, x (dst e) - x (src e) = (rate e).dx5 * (k e : Int)

variable {n m : Nat}

def Terms.graph (T : Terms n m) : Graph n m where
  src := T.src
  tgt := T.dst
  w := fun e => Int.ofNat (ticks (T.rate e) (T.k e))

def OnlyFwd {G : Graph n m} : {a b : Fin n} → Walk G a b → Prop
  | _, _, .nil _   => True
  | _, _, .fwd _ p => OnlyFwd p
  | _, _, .bwd _ _ => False

abbrev History (T : Terms n m) (a b : Fin n) :=
  {p : Walk T.graph a b // OnlyFwd p}

theorem fwd_nonneg (T : Terms n m) {a b : Fin n} (p : Walk T.graph a b) :
    OnlyFwd p → 0 ≤ Walk.tally p := by
  induction p with
  | nil v => intro _; exact Int.le_refl 0
  | fwd e p ih =>
      intro h
      have ht : 0 ≤ Walk.tally p := ih h
      change 0 ≤ Int.ofNat (ticks (T.rate e) (T.k e)) + Walk.tally p
      omega
  | bwd e p ih => intro h; exact False.elim h

def elapsed (T : Terms n m) {a b : Fin n} (p : History T a b) :
    {z : Int // 0 ≤ z} :=
  ⟨Walk.tally p.1, fwd_nonneg T p.1 p.2⟩

theorem fwd_append {G : Graph n m} {a b : Fin n} (p : Walk G a b) :
    ∀ {c : Fin n} (q : Walk G b c),
      OnlyFwd p → OnlyFwd q → OnlyFwd (Walk.append p q) := by
  induction p with
  | nil v => intro c q _ hq; exact hq
  | fwd e p ih => intro c q hp hq; exact ih q hp hq
  | bwd e p ih => intro c q hp _; exact False.elim hp

def join (T : Terms n m) {a b c : Fin n}
    (p : History T a b) (q : History T b c) : History T a c :=
  ⟨Walk.append p.1 q.1, fwd_append p.1 q.1 p.2 q.2⟩

theorem elapsed_join (T : Terms n m) {a b c : Fin n}
    (p : History T a b) (q : History T b c) :
    (elapsed T (join T p q)).1 = (elapsed T p).1 + (elapsed T q).1 :=
  Walk.tally_append p.1 q.1

def loopWalk (T : Terms n m) {a b : Fin n} (p q : History T a b) :
    Walk T.graph a a :=
  Walk.append p.1 (Walk.reverse q.1)

theorem comparison_ticks (T : Terms n m) {a b : Fin n} (p q : History T a b) :
    Walk.tally (loopWalk T p q) = (elapsed T p).1 - (elapsed T q).1 := by
  change Walk.tally (Walk.append p.1 (Walk.reverse q.1)) =
    Walk.tally p.1 - Walk.tally q.1
  rw [Walk.tally_append, Walk.tally_reverse] <;> omega

-- t and x below are numerators in units of 1/5.
def demo : Terms 3 3 where
  D := 1
  Dpos := by decide
  src := reunion.src
  dst := reunion.tgt
  t := fun v => if v.val = 0 then 0 else if v.val = 1 then 25 else 50
  x := fun v => if v.val = 1 then 15 else 0
  rate := fun e => if e.val = 2 then restRate else
                   if e.val = 0 then outRate else homeRate
  k := fun e => if e.val = 2 then 10 else 5
  kpos := by decide
  timeFit := by decide
  spaceFit := by decide

def refH : History demo 0 2 :=
  ⟨Walk.fwd (G := demo.graph) 2 (Walk.nil 2), True.intro⟩
def outH : History demo 0 1 :=
  ⟨Walk.fwd (G := demo.graph) 0 (Walk.nil 1), True.intro⟩
def homeH : History demo 1 2 :=
  ⟨Walk.fwd (G := demo.graph) 1 (Walk.nil 2), True.intro⟩
def tripH : History demo 0 2 := join demo outH homeH

theorem demo_values :
    (elapsed demo outH).1 = 20 ∧
    (elapsed demo homeH).1 = 20 ∧
    Walk.tally (Walk.reverse outH.1) = -20 ∧
    (elapsed demo tripH).1 = 40 ∧
    (elapsed demo refH).1 = 50 ∧
    Walk.tally (loopWalk demo refH tripH) = 10 ∧
    Walk.tally (loopWalk demo tripH refH) = -10 := by
  decide

end T03
```

## 5. Actual verification evidence

| Receipt item | Status and limit |
|---|---|
| Instructions and repository sources | **CHECKED:** supplied `AGENTS.md` and the three module excerpts at the §1 SHA. `CONTRIBUTING.md`, unexcerpted imports, and the checkout itself: **NOT_INSPECTED**. No N3 dependency. |
| Arithmetic | **CHECKED on paper:** \(4^2+(\pm3)^2=25\); \(5^2+0^2=25\); edge displacements in fifths \((50,0),(25,15),(25,-15)\); physical increments \(10,4,4\); split \(8/5+12/5\); both loop signs; endpoint-term counterexample. These are calculations, not clock observations. |
| Proof scope | **PROVED on paper:** subdivision for a fixed velocity, additivity of forward duration, and signed comparison under the stated calibration. A physical calibration from walk addition and reversal alone is **NOT_DERIVABLE_UNDER_STATED_TERMS**; §4 exhibits the ambiguity. |
| Execution | Lean elaboration, kernel check, `#print axioms`, `lake build`, Rust tests, and all shell commands: **NOT RUN**. There is no fresh dependency listing, build output, or artifact hash. The candidate is **NOT_PROVED by a kernel run in this call**; repository integration was **NOT_IMPLEMENTED in this call**. |
| Work limit | No edits, pilot, delegated calls, automatic repair, or branch operations. Spend, elapsed time, and runtime configuration: unavailable. |

## 6. Remaining interpretive obligation

**Keep the reunion contract separate.** G01’s supplied stationary GR benchmark imports a spacetime; the flat control above neither constructs that spacetime nor calibrates its lapses. For stationary readings \(\tau_i(t)=N_it+\beta_i\) and a steady path of coordinate delay \(\mathcal T\), planet reception on \([t_1,t_2]\) represents ship emission on **\([\tau_M(t_1-\mathcal T),\tau_M(t_2-\mathcal T)]\)**, provided the source is stationary and emitting there. The rate is \(R=N_M/N_P\); the emission-reading offset is \(\beta_M-R\beta_P-N_M\mathcal T\). These are **ASSUMED inputs; PROVED conditional map · PHYSICAL BENCHMARK**.

| Case | Planet dwell | Retarded ship interval length | Reunion elapsed: planet traveller; ship reference |
|---|---:|---:|---|
| V, \(R=175{,}320\) | 2 h | 40 Julian years = 350,640 h | \(2\,\mathrm h+T_P;\quad350{,}640\,\mathrm h+T_M\) |
| H, \(R=20\) | 2 h | 40 h | \(2\,\mathrm h+T_P;\quad40\,\mathrm h+T_M\) |

Here \(T_P,T_M\) are the respective travel contributions. Neither row treats the two hours as the complete trip. For a concrete record task, retain one light/dark distinction per ship-second on a shared slot schedule, use the binary identity codebook, and decode in slot order. An error-free bandwidth of \(R\) usable bits per **planet proper second** suffices for those slots. A lower bound for \(M\) distinct required answers at fixed decoder side information needs transcript capacity at least \(\log_2 M\) bits, including informative timing, silence, endings and other side channels, or fixing them independently of the data. Source age does not supply that bound. A copied tally answers a tally question; a collision through that report does not rule out recovery through a richer one.

**What this leaves of Jeremy’s question.** On main route **P** (**ASSUMED · PHENOMENAL STARTING TERM**), the relevant example is *her comparing the two readings, thus*—the occurring distinguishing with its particular manner of being present. It is not the attachment of a label to a clock or a previously supplied subject. Renaming the comparison creates no act; an occurring account of it can misdescribe what happened. Sitting and being Jeremy is Jeremy’s **FIRST-PERSON ANCHOR**, not evidence for a metric. Neither a missing reading nor the absence of a specified tick entails a presented absence or an absence of experience.

The serious alternative **U** gives occurring distinction priority **in the order of specification**, not earlier coordinate time. To advance, it would need a law of that distinction that constrains an independently identifiable manner of comparing, not just the sign of the clock difference (**CONJECTURE · BRIDGE CLAIM**). **D** would instead need an identification from terms without experiential starting meaning. T03 supplies neither bridge. Felt unity, participation in the earlier history, and continuity of the person are separate obligations. Jeremy’s objection to AGI and ASI as undefined absolutes is his stated position about those notions, not a theorem of this calculation or just a concern about certification. The route recommendation here is not attributed to the unattributed Track P note; assistant proposals and commentary attributed to Claude Fable 5.2 are not proof receipts.

**Stopping verdict:** the bounded physical interface meets the completion criterion on paper. General clock calibration and phenomenal identification remain **OWED**. **One bounded next action:** if separately authorized, check this single candidate against the pinned core-only import, retaining its exact source hash, build and dependency output, and the subdivision and return-versus-reverse controls before using it as a dependency.

**Executive handoff.** Jeremy, the useful test is at the turn, not just at reunion. Two positive additive assignments can agree that the clocks finish at 10 and 8 while disagreeing about whether the homeward leg took 4 or 3. The ideal-clock metric selects 4 on that leg independently of the final comparison. Once the forward legs have that calibration, Omega’s existing walk operations already do the rest: add to obtain elapsed time, then formally reverse one record to subtract it from the other. No clock runs backward. This supplies a paper calibration for the specified benchmark, not a build receipt or an account of how the reunion was present to either person.