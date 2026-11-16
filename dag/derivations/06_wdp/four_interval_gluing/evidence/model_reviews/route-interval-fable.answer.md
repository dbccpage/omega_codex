# Finite shared-overlap repair: verification of the partial answer and completed construction

**Status.** Nothing below was compiled or run. The Lean and Rust are written for Lean 4 core and stable Rust, but they are unexecuted proposals. The partial answer contains no code at all, so its "acceptance checks" refer to files that were never produced. I cannot see your `SplitCycle`, cost, or `JointAttainment` definitions. The gluing theorem is therefore stated against an explicit interface (§3, §7), and the arc-by-arc substitution is done in a labelled stand-in model (§4).

## 0. Verdict on the partial answer

| Partial claim | Verdict | Note |
|---|---|---|
| Pairwise ⇔ common point, reflexive pairs | Correct | The max-lower-bound witness is right and constructive. |
| Distinct pairs fail only for a singleton empty interval | Correct | Minimal case `[closed 1 0]`. |
| A1–A4 gluing with first-owner `glue` | Correct | I re-derived agreement on each chart, including `r = v`. |
| "r ≠ v needed only for clause (b)" | Correct | With `r = v`, `glue δ v = 0`, so only δ = 0 is realised. |
| All 12 cross-inequalities needed, for every n | Correct, but unproved in the visible text | Countermodel supplied in §1. |
| A3 cannot be dropped | Correct | This is your equality/equality/opposition example. |
| "Smallest break is two triangles sharing r, v, w" | Plausible, not shown | Realised and hand-checked in §5 inside the stand-in model. |
| Names `ZSet`, `icc`, `Opt_i`, "DER-9152" | Do not match your Lean | Yours are `MinimumInterval.all/closed`, `Contains`, `JointAttainment`. |
| Cost-level substitution | Missing | The partial stops at an abstract `Opt` predicate; no cost is ever evaluated on the glued potential. |

## 1. Finite-family theorem

Let `F` be a finite list of `MinimumInterval`. `closed l h` with `h < l` denotes ∅ ("invalid"). `Meets S T` means `∃ x, S.Contains x ∧ T.Contains x`.

**Theorem F.**

1. `(∃ x, ∀ S ∈ F, S.Contains x) ↔ (∀ S ∈ F, ∀ T ∈ F, Meets S T)`. Pairs include `S = T`.
2. **Witness.** Take `x* = max` of the lower bounds of the closed members, or `0` if there are none. If the right side holds, `x*` is a common point, and the least one when a closed member exists.
3. **Common set.** It is ℤ if there is no closed member, otherwise `[max l, min h]`.
4. **Endpoint form.** The right side is equivalent to `l ≤ h'` for every ordered pair of closed members, diagonal included.

**Proof of (⇐).** By induction on `F`, with the invariant "either every member contains every integer, or some `closed m h ∈ F` has `m` in every member".

- Head `all`: keep the invariant.
- Head `closed l h`: the pair (head, head) gives `l ≤ h`.
  - If the tail is all-ℤ, the witness is `l`.
  - Otherwise compare `l` with `m` using `Int.le_total`.
  - If `l ≤ m`, keep `m`. The pair (`closed m h'`, head) gives `m ≤ h`.
  - If `m ≤ l`, switch to `l`. For a tail member `closed l₂ h₂`, we have `l₂ ≤ m ≤ l`, and the pair (head, member) gives `l ≤ h₂`. ∎

**Edge cases.**

- **Empty family.** Both sides hold; the witness is 0 and the common set is ℤ.
- **Singleton.** The reflexive pair is exactly "the member is nonempty", so the theorem holds with no side condition.
- **Distinct pairs only.** The equivalence holds for n = 0 and n ≥ 2. For n = 1 it fails exactly when the member is invalid.
- **Invalid intervals.** They are handled as ∅ by the reflexive pair. If invalid should mean "error", reject it at input; that is a separate interface obligation (I8 in §7).

**Necessity of every cross-inequality.** Fix n ≥ 2 and i ≠ j. Set `S_i = [1,1]`, `S_j = [0,0]`, and every other member `[0,1]`.

- Every `l_a ≤ h_b` with `(a,b) ≠ (i,j)` holds.
- `l_i ≤ h_j` fails, and `S_i ∩ S_j = ∅`.

So each of the n(n−1) off-diagonal inequalities is individually necessary. For n = 4 that is 12, and the unique sufficient subset is the full one. This fits inside your box, assuming it is the 15 nonempty intervals in `{0..4}` (15⁴ = 50625; this is my inference). The count 12 is relative to this grammar: `max l ≤ min h` is a single condition in a richer one. If invalid intervals are allowed, the n diagonal inequalities are also needed.

## 2. Lean 4 core sketches

These use only `Int.le_trans`, `Int.le_refl`, `Int.le_total`, `List.mem_cons`, `List.mem_map` and `List.pairwise_cons`, with no `omega`, `simp` or `by_cases`. Replace my `MinimumInterval` with yours. If your `Contains` is not definitionally a `match`, reprove the two bridging lemmas.

```lean
namespace FamilyRepair

inductive MinimumInterval where
  | all : MinimumInterval
  | closed (low high : Int) : MinimumInterval

def MinimumInterval.Contains : MinimumInterval → Int → Prop
  | .all, _ => True
  | .closed low high, x => low ≤ x ∧ x ≤ high

theorem contains_all (x : Int) : MinimumInterval.all.Contains x := True.intro
theorem contains_closed {l h x : Int} :
    (MinimumInterval.closed l h).Contains x ↔ l ≤ x ∧ x ≤ h := Iff.rfl

abbrev Meets (S T : MinimumInterval) : Prop := ∃ x, S.Contains x ∧ T.Contains x

theorem family_helly_core (F : List MinimumInterval) :
    (∀ S, S ∈ F → ∀ T, T ∈ F → Meets S T) →
    (∀ S, S ∈ F → ∀ x, S.Contains x) ∨
    (∃ m h, MinimumInterval.closed m h ∈ F ∧ ∀ S, S ∈ F → S.Contains m) := by
  induction F with
  | nil => intro _; exact Or.inl (fun _ hS => nomatch hS)
  | cons A F ih =>
    intro hp
    have hpF : ∀ S, S ∈ F → ∀ T, T ∈ F → Meets S T := fun S hS T hT =>
      hp S (List.mem_cons.mpr (Or.inr hS)) T (List.mem_cons.mpr (Or.inr hT))
    cases A with
    | all =>
      cases ih hpF with
      | inl hall =>
        refine Or.inl (fun S hS x => ?_)
        cases List.mem_cons.mp hS with
        | inl e => rw [e]; exact contains_all x
        | inr hS' => exact hall S hS' x
      | inr hw =>
        match hw with
        | ⟨m, h, hmem, hm⟩ =>
          refine Or.inr ⟨m, h, List.mem_cons.mpr (Or.inr hmem), fun S hS => ?_⟩
          cases List.mem_cons.mp hS with
          | inl e => rw [e]; exact contains_all m
          | inr hS' => exact hm S hS'
    | closed l h =>
      have hA : MinimumInterval.closed l h ∈ MinimumInterval.closed l h :: F :=
        List.mem_cons.mpr (Or.inl rfl)
      have hlh : l ≤ h :=
        match hp _ hA _ hA with
        | ⟨_, hy, _⟩ => Int.le_trans (contains_closed.mp hy).1 (contains_closed.mp hy).2
      cases ih hpF with
      | inl hall =>
        refine Or.inr ⟨l, h, hA, fun S hS => ?_⟩
        cases List.mem_cons.mp hS with
        | inl e => rw [e]; exact contains_closed.mpr ⟨Int.le_refl l, hlh⟩
        | inr hS' => exact hall S hS' l
      | inr hw =>
        match hw with
        | ⟨m, h', hmem, hm⟩ =>
          have hmem' : MinimumInterval.closed m h' ∈ MinimumInterval.closed l h :: F :=
            List.mem_cons.mpr (Or.inr hmem)
          cases Int.le_total l m with
          | inl hlm =>
            have hmh : m ≤ h :=
              match hp _ hmem' _ hA with
              | ⟨_, hy1, hy2⟩ =>
                Int.le_trans (contains_closed.mp hy1).1 (contains_closed.mp hy2).2
            refine Or.inr ⟨m, h', hmem', fun S hS => ?_⟩
            cases List.mem_cons.mp hS with
            | inl e => rw [e]; exact contains_closed.mpr ⟨hlm, hmh⟩
            | inr hS' => exact hm S hS'
          | inr hml =>
            refine Or.inr ⟨l, h, hA, fun S hS => ?_⟩
            cases List.mem_cons.mp hS with
            | inl e => rw [e]; exact contains_closed.mpr ⟨Int.le_refl l, hlh⟩
            | inr hS' =>
              cases S with
              | all => exact contains_all l
              | closed l2 h2 =>
                have h1 : l2 ≤ m := (contains_closed.mp (hm _ hS')).1
                have h2' : l ≤ h2 :=
                  match hp _ hA _ (List.mem_cons.mpr (Or.inr hS')) with
                  | ⟨_, hy1, hy2⟩ =>
                    Int.le_trans (contains_closed.mp hy1).1 (contains_closed.mp hy2).2
                exact contains_closed.mpr ⟨Int.le_trans h1 hml, h2'⟩

theorem family_helly (F : List MinimumInterval) :
    (∃ x, ∀ S, S ∈ F → S.Contains x) ↔ (∀ S, S ∈ F → ∀ T, T ∈ F → Meets S T) :=
  ⟨fun ⟨x, hx⟩ S hS T hT => ⟨x, hx S hS, hx T hT⟩,
   fun hp => match family_helly_core F hp with
     | Or.inl hall => ⟨0, fun S hS => hall S hS 0⟩
     | Or.inr ⟨m, _, _, hm⟩ => ⟨m, hm⟩⟩

/-- Singleton invalid interval: the distinct-pairs failure. -/
example : ¬ ∃ x, (MinimumInterval.closed 1 0).Contains x :=
  fun ⟨_, hx⟩ => absurd
    (Int.le_trans (contains_closed.mp hx).1 (contains_closed.mp hx).2) (by decide)

/-! ### Charts over a declared carrier -/

structure Chart (V : Type) where
  verts    : List V
  cost     : (V → Int) → Nat
  minCost  : Nat
  interval : MinimumInterval
  wit      : Int → V → Int          -- witness as DATA, not ∃

structure ChartOK {V : Type} (r v : V) (c : Chart V) : Prop where
  lower    : ∀ π, c.minCost ≤ c.cost π
  local_   : ∀ π ρ, (∀ u, u ∈ c.verts → π u = ρ u) → c.cost π = c.cost ρ
  sound    : ∀ π, c.cost π = c.minCost → c.interval.Contains (π v - π r)
  wit_cost : ∀ δ, c.interval.Contains δ → c.cost (c.wit δ) = c.minCost
  wit_r    : ∀ δ, c.interval.Contains δ → c.wit δ r = 0
  wit_v    : ∀ δ, c.interval.Contains δ → c.wit δ v = δ

def Sep {V : Type} (r v : V) (c d : Chart V) : Prop :=
  ∀ u, u ∈ c.verts → u ∈ d.verts → u = r ∨ u = v

def glueAux {V : Type} [DecidableEq V] (δ : Int) : List (Chart V) → V → Int
  | [], _ => 0
  | c :: cs, u => if u ∈ c.verts then c.wit δ u else glueAux δ cs u

def glue {V : Type} [DecidableEq V] (r v : V) (cs : List (Chart V)) (δ : Int) (u : V) : Int :=
  if u = r then 0 else if u = v then δ else glueAux δ cs u

theorem glueAux_agree {V : Type} [DecidableEq V] {r v : V} (δ : Int)
    (cs : List (Chart V)) (hsep : cs.Pairwise (Sep r v)) (c : Chart V) (hc : c ∈ cs)
    (u : V) (hu : u ∈ c.verts) (hr : u ≠ r) (hv : u ≠ v) :
    glueAux δ cs u = c.wit δ u := by
  induction cs with
  | nil => exact nomatch hc
  | cons d ds ih =>
    have hp := List.pairwise_cons.mp hsep
    cases List.mem_cons.mp hc with
    | inl e =>
      rw [← e]
      show (if u ∈ c.verts then c.wit δ u else glueAux δ ds u) = c.wit δ u
      exact if_pos hu
    | inr hc' =>
      cases (inferInstance : Decidable (u ∈ d.verts)) with
      | isTrue hd =>
        cases hp.1 c hc' u hd hu with
        | inl h => exact absurd h hr
        | inr h => exact absurd h hv
      | isFalse hd =>
        show (if u ∈ d.verts then d.wit δ u else glueAux δ ds u) = c.wit δ u
        rw [if_neg hd]
        exact ih hp.2 hc'

theorem glue_agree {V : Type} [DecidableEq V] {r v : V} (δ : Int)
    (cs : List (Chart V)) (hsep : cs.Pairwise (Sep r v)) (c : Chart V) (hc : c ∈ cs)
    (hr : c.wit δ r = 0) (hv : c.wit δ v = δ) :
    ∀ u, u ∈ c.verts → glue r v cs δ u = c.wit δ u := by
  intro u hu
  unfold glue
  cases (inferInstance : Decidable (u = r)) with
  | isTrue h => rw [if_pos h, h, hr]
  | isFalse h =>
    rw [if_neg h]
    cases (inferInstance : Decidable (u = v)) with
    | isTrue h' => rw [if_pos h', h', hv]
    | isFalse h' => rw [if_neg h']; exact glueAux_agree δ cs hsep c hc u hu h h'

/-- The substitution step: every original cost, evaluated on the ONE glued potential. -/
theorem glue_attains {V : Type} [DecidableEq V] {r v : V} (cs : List (Chart V))
    (hok : ∀ c, c ∈ cs → ChartOK r v c) (hsep : cs.Pairwise (Sep r v))
    (δ : Int) (hδ : ∀ c, c ∈ cs → c.interval.Contains δ) :
    ∀ c, c ∈ cs → c.cost (glue r v cs δ) = c.minCost := by
  intro c hc
  have ok := hok c hc
  have hin := hδ c hc
  rw [ok.local_ (glue r v cs δ) (c.wit δ)
        (glue_agree δ cs hsep c hc (ok.wit_r δ hin) (ok.wit_v δ hin))]
  exact ok.wit_cost δ hin

theorem family_joint_iff {V : Type} [DecidableEq V] {r v : V} (cs : List (Chart V))
    (hok : ∀ c, c ∈ cs → ChartOK r v c) (hsep : cs.Pairwise (Sep r v)) :
    (∃ π : V → Int, ∀ c, c ∈ cs → c.cost π = c.minCost) ↔
    (∀ c, c ∈ cs → ∀ d, d ∈ cs → Meets c.interval d.interval) := by
  constructor
  · intro ⟨π, hπ⟩ c hc d hd
    exact ⟨π v - π r, (hok c hc).sound π (hπ c hc), (hok d hd).sound π (hπ d hd)⟩
  · intro hp
    have hF : ∀ S, S ∈ cs.map (fun c => c.interval) →
        ∀ T, T ∈ cs.map (fun c => c.interval) → Meets S T := by
      intro S hS T hT
      match List.mem_map.mp hS, List.mem_map.mp hT with
      | ⟨c, hc, ec⟩, ⟨d, hd, ed⟩ => subst ec; subst ed; exact hp c hc d hd
    match (family_helly _).mpr hF with
    | ⟨δ, hδ⟩ =>
      exact ⟨glue r v cs δ, glue_attains cs hok hsep δ
        (fun c hc => hδ _ (List.mem_map.mpr ⟨c, hc, rfl⟩))⟩

end FamilyRepair
```

**Acceptance check.** `#print axioms FamilyRepair.family_joint_iff` should list at most `propext` and `Quot.sound`. Likely touch-up spots are the two `show` lines (definitional unfolding of `glueAux`), `subst ec`, and `nomatch`.

**Statement-only sketches** (same induction, not written out):

- `maxLow : List MinimumInterval → Option Int` and `familyWitness F := (maxLow F).getD 0`, with `familyWitness_spec : pairwise → ∀ S ∈ F, S.Contains (familyWitness F)`. Invariant: `maxLow F = none` and all members are ℤ, or `maxLow F = some m` with `closed m h ∈ F` and `m` in every member.
- The general-n countermodel `cm i j k := if k = i then closed 1 1 else if k = j then closed 0 0 else closed 0 1`, proved by case split on `k = i` and `k = j`.

## 3. Joint potential under explicit hypotheses

**Hypotheses.**

- **H0.** A declared carrier `V` with decidable equality, and `r ≠ v`.
- **H1.** A finite list of charts, all with the same root `r` and overlap `v` in the same orientation, so δ = π(v) − π(r) has one sign convention.
- **H2 (no further overlaps).** Distinct charts share no vertex other than `r` and `v` (`cs.Pairwise (Sep r v)`).
- **H3.** Each chart satisfies `ChartOK`: lower bound, locality, soundness, and a gauge-normalised witness given as data.

**Construction.** Let δ* = `familyWitness` of the intervals. Then:

- π*(r) = 0 and π*(v) = δ*.
- π*(u) = `wit_i(δ*)(u)` for the unique chart `i` owning `u`.
- π*(u) = 0 off all charts.

**Substitution.** By H2 and gauge normalisation, π* agrees with `wit_i δ*` on `verts_i`. By locality, `cost_i(π*) = cost_i(wit_i δ*) = minCost_i`. The residual `cost_i(π*) − minCost_i` is 0 for every `i`.

For n = 0 this gives π* ≡ 0. For n = 1 it is the single witness. `r ≠ v` is used only so that every δ in the common set is realised.

**Where a residual would appear.** These are the analogue of the amplitude term you found earlier:

- **Un-normalised witness.** Pinning π*(r) = 0 then changes the arcs at `r` and `v`.
- **Shared interior vertex.** The second owner sees the first owner's value.
- **Mixed orientation.** One chart's δ has the wrong sign.
- **Costs checked on local pieces.** This is the state of your three-chart theorem (§8).

## 4. Direct substitution in a stand-in model

**Model R is my reconstruction, not your definition.** I chose it because it yields exactly `all | closed low high` and has zero-price arcs and ties.

- Chart `i` is a simple directed cycle split as `P_i : r ⇝ v` and `Q_i : v ⇝ r`, both nonempty.
- Each arc has a weight `w ∈ ℤ` and a price `p ∈ ℕ`.
- `cost_i(π) = Σ_a p_a·|π(head) − π(tail) − w_a|`.

Write `A = W_P`, `B = −W_Q`, with `p`, `q` the least prices on `P`, `Q`.

- **Lower bound.** By the triangle inequality, `cost_i(π) ≥ f_i(δ) = p|δ−A| + q|δ−B|`.
- **Minimum.** `m_i = min(p,q)·|A−B|`.
- **Interval.**
  - `all` if `p = q = 0`.
  - `closed (min A B) (max A B)` if `p = q > 0` (tie).
  - `closed A A` if `p > q`.
  - `closed B B` if `p < q`.
- **Witness.** One cheapest arc per path absorbs the whole discrepancy; every other arc is exact.

**Substituting π\* into `cost_i`, arc class by arc class:**

| Arc class | Contribution |
|---|---|
| Non-absorbing arc, any price including 0 | `p_a·0 = 0` |
| Absorbing arc of `P` | `p·|δ*−A|` |
| Absorbing arc of `Q` | `q·|δ*−B|` |
| Zero-price absorbing arc | 0, whatever the discrepancy |
| Arc with both endpoint potentials 0 | `p_a·|w_a|`, already covered by the rows above |

The total is `f_i(δ*)`, which equals `m_i` because δ* ∈ `S_i`. A price tie (`p = q > 0`) gives `p|A−B|` anywhere in `[A,B]`. A tie among cheapest arcs changes π* but not the cost.

**Worked example.** Vertices r, v, x, y, z.

- **Chart 1.** `r→x (w2,p1)`, `x→v (w1,p3)`; `v→r (w−1,p1)`. Tie: `S₁ = [1,3]`, `m₁ = 2`.
- **Chart 2.** `r→v (w5,p0)`; `v→y (w0,p0)`, `y→r (w−2,p4)`. Zero prices on both paths: `S₂ = all`, `m₂ = 0`.
- **Chart 3.** `r→v (w2,p2)`; `v→z (w1,p1)`, `z→r (w0,p1)`. `p > q`: `S₃ = [2,2]`, `m₃ = 3`.

Here δ* = 2 and π* = (r,v,x,y,z) = (0,2,1,2,0). Substituting:

- **Chart 1:** 1·|1−0−2| + 3·|2−1−1| + 1·|0−2+1| = 1 + 0 + 1 = 2.
- **Chart 2:** 0·|2−0−5| + 0·|2−2−0| + 4·|0−2+2| = 0.
- **Chart 3:** 2·|2−0−2| + 1·|0−2−1| + 1·|0−0−0| = 0 + 3 + 0 = 3.

All three residuals are 0.

- **Tie-break variant.** z = 3 gives 0 + 0 + 3 = 3.
- **Gauge error.** x = 2 gives chart 1 a cost of 0 + 3 + 1 = 4, a residual of 2.

## 5. Counterexamples

- **Singleton invalid.** `[closed 1 0]`: distinct pairs hold vacuously, and there is no common point.
- **Omitted inequality.** This is the §1 countermodel.
- **Locality dropped.** Binary x_a = x_b, x_b = x_c, x_a ≠ x_c: every pair is satisfiable, the triple is not.
- **CX-A: the interval test is no longer the coupling invariant.** Two triangles share r, v, w, all prices 1.
  - Chart 1: `r→w 0`, `w→v 0`, `v→r 0`.
  - Chart 2: `r→w 1`, `w→v −1`, `v→r 0`.
  - Both have `S = [0,0]` and `m = 0`, so the intervals meet.
  - Chart 1 forces π(w) − π(r) = 0 and chart 2 forces it to be 1.
  - The best joint total is 2, not 0. The glued potential gives residuals (0, 2). H2 fails.
- **CX-B: even true pairwise joint attainment is not enough.** Three 2-cycles on r, w, v, all prices 1.
  - A on {r,w} with weights 0; B on {r,v} with weights 0; C on {w,v} with weights `w→v 1`, `v→w −1`.
  - Costs are 2|a|, 2|b|, 2|b−a−1| with a = π(w) − π(r), b = π(v) − π(r).
  - Every pair is jointly attainable; the triple is not (minimum total 2).

**Why general overlap fails.** With one shared pair the coupling is a single integer δ, and integer intervals need only pairwise checks. With more shared vertices the coupling lives in ℤ^k. Projecting to δ loses information (CX-A), and the overlap pattern can contain a cycle with nonzero total offset (CX-B: 0 + 1 − 0 ≠ 0).

## 6. Rust oracle

It is separate from the Lean, exact (integers only), bounded, and unexecuted. Its brute force never uses the formulas it tests. A joint optimum lying outside the box `[-4,4]` would be missed; under the theory none exists.

```rust
// oracle.rs — build: rustc -O oracle.rs && ./oracle
const R: usize = 0;
const V: usize = 1;
const K: i64 = 4; // potentials in [-K, K], pi[R] = 0 (cost is translation-invariant)
const D: i64 = 3; // delta window compared against formulas

#[derive(Clone, Copy, PartialEq, Debug)]
enum Iv { All, Closed(i64, i64) }

fn contains(s: Iv, x: i64) -> bool {
    match s { Iv::All => true, Iv::Closed(l, h) => l <= x && x <= h }
}

fn family_witness(f: &[Iv]) -> i64 {
    let mut m: Option<i64> = None;
    for s in f {
        if let Iv::Closed(l, _) = *s {
            m = Some(match m { None => l, Some(x) => x.max(l) });
        }
    }
    m.unwrap_or(0)
}

// ---------- Part A: Helly incl. `All`, invalid intervals, n = 0..4 ----------
fn part_a() {
    let mut universe = vec![Iv::All];
    for l in 0..=3i64 { for h in 0..=3i64 { universe.push(Iv::Closed(l, h)); } }
    let u = universe.len();
    let meets = |a: Iv, b: Iv| (0..=3i64).any(|x| contains(a, x) && contains(b, x));
    let mut distinct_failures = 0u64;
    for n in 0..=4usize {
        for code in 0..u.pow(n as u32) {
            let mut c = code;
            let mut f = Vec::with_capacity(n);
            for _ in 0..n { f.push(universe[c % u]); c /= u; }
            let common = (0..=3i64).any(|x| f.iter().all(|s| contains(*s, x)));
            let refl = (0..n).all(|i| (0..n).all(|j| meets(f[i], f[j])));
            let dist = (0..n).all(|i| (0..n).all(|j| i == j || meets(f[i], f[j])));
            assert_eq!(common, refl, "reflexive Helly: {:?}", f);
            let x = family_witness(&f);
            assert_eq!(common, f.iter().all(|s| contains(*s, x)), "witness: {:?}", f);
            if common && f.iter().any(|s| *s != Iv::All) {
                assert!((0..x).all(|y| !f.iter().all(|s| contains(*s, y))), "least: {:?}", f);
            }
            if dist != common {
                distinct_failures += 1;
                assert!(n == 1 && matches!(f[0], Iv::Closed(l, h) if l > h), "{:?}", f);
            }
        }
    }
    assert_eq!(distinct_failures, 6); // the six invalid singletons
}

// ---------- Part B: 4096 subsets x 50625 configurations ----------
fn part_b() {
    let mut ivs = Vec::new();
    for l in 0..=4i64 { for h in l..=4i64 { ivs.push((l, h)); } }
    assert_eq!(ivs.len(), 15);
    let mut pairs = Vec::new();
    for i in 0..4usize { for j in 0..4usize { if i != j { pairs.push((i, j)); } } }
    let mut bad = vec![false; 4096];
    let mut configs = 0u64;
    for code in 0..15usize.pow(4) {
        let mut c = code;
        let mut f = [(0i64, 0i64); 4];
        for k in 0..4 { f[k] = ivs[c % 15]; c /= 15; }
        configs += 1;
        let mut mask = 0usize;
        for (b, &(i, j)) in pairs.iter().enumerate() {
            if f[i].0 <= f[j].1 { mask |= 1 << b; }
        }
        let common = (0..=4i64).any(|x| f.iter().all(|&(l, h)| l <= x && x <= h));
        if common { assert_eq!(mask, 0xFFF); } else { bad[mask] = true; }
    }
    assert_eq!(configs, 50625);
    let survivors: Vec<usize> = (0..4096usize)
        .filter(|&t| !(0..4096usize).any(|m| bad[m] && (m & t) == t))
        .collect();
    assert_eq!(survivors, vec![0xFFF]);
    for b in 0..12 { assert!(bad[0xFFF ^ (1usize << b)]); } // each omission has a countermodel
}

// ---------- Model R ----------
#[derive(Clone, Copy, Debug)]
struct Arc { tail: usize, head: usize, w: i64, p: i64 }
#[derive(Clone, Debug)]
struct Chart { p: Vec<Arc>, q: Vec<Arc> }

fn arc(tail: usize, head: usize, w: i64, p: i64) -> Arc { Arc { tail, head, w, p } }

fn cost(c: &Chart, pi: &[i64]) -> i64 {
    c.p.iter().chain(c.q.iter())
        .map(|a| a.p * (pi[a.head] - pi[a.tail] - a.w).abs()).sum()
}

fn formula(c: &Chart) -> (i64, Iv) {
    let a: i64 = c.p.iter().map(|x| x.w).sum();
    let b: i64 = -c.q.iter().map(|x| x.w).sum::<i64>();
    let p = c.p.iter().map(|x| x.p).min().unwrap();
    let q = c.q.iter().map(|x| x.p).min().unwrap();
    let m = p.min(q) * (a - b).abs();
    let s = if p == 0 && q == 0 { Iv::All }
        else if p == q { Iv::Closed(a.min(b), a.max(b)) }
        else if p > q { Iv::Closed(a, a) }
        else { Iv::Closed(b, b) };
    (m, s)
}

fn fill(path: &[Arc], start: i64, end: i64, pi: &mut [i64]) {
    let pmin = path.iter().map(|a| a.p).min().unwrap();
    let s = path.iter().position(|a| a.p == pmin).unwrap(); // first cheapest arc absorbs
    pi[path[0].tail] = start;
    let mut acc = start;
    for a in &path[..s] { acc += a.w; pi[a.head] = acc; }
    pi[path[path.len() - 1].head] = end;
    let mut acc = end;
    for a in path[s + 1..].iter().rev() { acc -= a.w; pi[a.tail] = acc; }
}

fn witness(c: &Chart, delta: i64, pi: &mut [i64]) {
    fill(&c.p, 0, delta, pi);
    fill(&c.q, delta, 0, pi);
}

fn glue(cs: &[Chart], delta: i64, nverts: usize) -> Vec<i64> {
    let mut pi = vec![0i64; nverts];                           // default 0 off all charts
    for c in cs.iter().rev() { witness(c, delta, &mut pi); }   // first owner wins
    pi[R] = 0;
    pi[V] = delta;
    pi
}

fn for_each_pi<F: FnMut(&[i64])>(nverts: usize, mut f: F) {
    let mut pi = vec![-K; nverts];
    pi[R] = 0;
    loop {
        f(&pi);
        let mut i = 1;
        while i < nverts && pi[i] == K { pi[i] = -K; i += 1; }
        if i == nverts { return; }
        pi[i] += 1;
    }
}

/// Independent brute force: per-chart minima, attained-subset masks, min of total cost.
fn brute(cs: &[Chart], nverts: usize) -> (Vec<i64>, Vec<bool>, i64) {
    let n = cs.len();
    let mut mins = vec![i64::MAX; n];
    let mut min_sum = i64::MAX;
    for_each_pi(nverts, |pi| {
        let mut s = 0i64;
        for i in 0..n { let c = cost(&cs[i], pi); mins[i] = mins[i].min(c); s += c; }
        min_sum = min_sum.min(s);
    });
    let mut seen = vec![false; 1usize << n];
    for_each_pi(nverts, |pi| {
        let mut mask = 0usize;
        for i in 0..n { if cost(&cs[i], pi) == mins[i] { mask |= 1 << i; } }
        seen[mask] = true;
    });
    (mins, seen, min_sum)
}

fn paths(s: usize, t: usize, mid: Option<usize>) -> Vec<Vec<Arc>> {
    let ws = [-1i64, 0, 1];
    let ps = [0i64, 1, 2];
    let mut out = Vec::new();
    for &w in &ws { for &p in &ps { out.push(vec![arc(s, t, w, p)]); } }
    if let Some(m) = mid {
        for &w1 in &ws { for &p1 in &ps { for &w2 in &ws { for &p2 in &ps {
            out.push(vec![arc(s, m, w1, p1), arc(m, t, w2, p2)]);
        }}}}
    }
    out
}

// ---------- Part C1: every single chart (8100), formula vs brute force ----------
fn part_c_single() {
    let ps = paths(R, V, Some(2));
    let qs = paths(V, R, Some(3));
    let mut count = 0u64;
    for p in &ps { for q in &qs {
        let c = Chart { p: p.clone(), q: q.clone() };
        let (m, s) = formula(&c);
        let mut best = i64::MAX;
        for_each_pi(4, |pi| { best = best.min(cost(&c, pi)); });
        assert_eq!(best, m, "min cost: {:?}", c);
        let mut arg = vec![false; (2 * K + 1) as usize];
        for_each_pi(4, |pi| { if cost(&c, pi) == best { arg[(pi[V] + K) as usize] = true; } });
        for d in -D..=D {
            assert_eq!(arg[(d + K) as usize], contains(s, d), "argmin: {:?} delta {}", c, d);
            if contains(s, d) {
                let mut pi = vec![0i64; 4];
                witness(&c, d, &mut pi);
                assert!(pi[R] == 0 && pi[V] == d && cost(&c, &pi) == m, "witness: {:?}", c);
            }
        }
        count += 1;
    }}
    assert_eq!(count, 8100);
}

// ---------- Part C2: families sharing only R and V ----------
fn check_family(cs: &[Chart]) {
    let n = cs.len();
    let nverts = 2 + n; // R, V, one private interior slot per chart
    let (mins, seen, _) = brute(cs, nverts);
    let joint = seen[(1usize << n) - 1];
    let pair = |i: usize, j: usize|
        (0..(1usize << n)).any(|m| seen[m] && ((m >> i) & 1) == 1 && ((m >> j) & 1) == 1);
    let pairwise = (0..n).all(|i| (0..n).all(|j| pair(i, j)));
    assert_eq!(joint, pairwise, "semantic pairwise vs joint: {:?}", cs);
    let f: Vec<Iv> = cs.iter().map(|c| formula(c).1).collect();
    let x = family_witness(&f);
    let common = f.iter().all(|s| contains(*s, x));
    assert_eq!(joint, common, "joint attainment vs interval intersection: {:?}", cs);
    if common {
        let pi = glue(cs, x, nverts);
        for i in 0..n {
            assert_eq!(cost(&cs[i], &pi) - mins[i], 0, "substitution residual, chart {}: {:?}", i, cs);
            assert_eq!(mins[i], formula(&cs[i]).0);
        }
    }
}

struct Lcg(u64);
impl Lcg {
    fn next(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((self.0 >> 33) as usize) % n
    }
}

fn part_c_families() {
    check_family(&[]); // empty family: pi = 0 attains vacuously
    let slots: Vec<Vec<Chart>> = (0..3usize).map(|i| {
        let mut v = Vec::new();
        for p in &paths(R, V, Some(2 + i)) { for q in &paths(V, R, None) {
            v.push(Chart { p: p.clone(), q: q.clone() });
        }}
        v
    }).collect();
    assert_eq!(slots[0].len(), 810);
    for c in &slots[0] { check_family(&[c.clone()]); } // all singletons
    let mut rng = Lcg(0x9E3779B97F4A7C15);
    for _ in 0..100_000 {
        let (a, b) = (rng.next(810), rng.next(810));
        check_family(&[slots[0][a].clone(), slots[1][b].clone()]);
    }
    for _ in 0..10_000 {
        let (a, b, c) = (rng.next(810), rng.next(810), rng.next(810));
        check_family(&[slots[0][a].clone(), slots[1][b].clone(), slots[2][c].clone()]);
    }
}

// ---------- Part D: counterexamples ----------
fn part_d() {
    const W: usize = 2;
    // CX-A: two triangles sharing R, V, W
    let c1 = Chart { p: vec![arc(R, W, 0, 1), arc(W, V, 0, 1)], q: vec![arc(V, R, 0, 1)] };
    let c2 = Chart { p: vec![arc(R, W, 1, 1), arc(W, V, -1, 1)], q: vec![arc(V, R, 0, 1)] };
    assert_eq!(formula(&c1), (0, Iv::Closed(0, 0)));
    assert_eq!(formula(&c2), (0, Iv::Closed(0, 0)));
    let cs = [c1, c2];
    let (mins, seen, min_sum) = brute(&cs, 3);
    assert_eq!(mins, vec![0, 0]);
    assert!(seen[0b01] && seen[0b10] && !seen[0b11]);
    assert_eq!(min_sum, 2);
    let pi = glue(&cs, 0, 3);
    assert_eq!((cost(&cs[0], &pi), cost(&cs[1], &pi)), (0, 2)); // residual 2 on chart 2

    // CX-B: three 2-cycles on R, W, V
    let a = Chart { p: vec![arc(R, W, 0, 1)], q: vec![arc(W, R, 0, 1)] };
    let b = Chart { p: vec![arc(R, V, 0, 1)], q: vec![arc(V, R, 0, 1)] };
    let c = Chart { p: vec![arc(W, V, 1, 1)], q: vec![arc(V, W, -1, 1)] };
    let cs = [a, b, c];
    let (mins, seen, min_sum) = brute(&cs, 3);
    assert_eq!(mins, vec![0, 0, 0]);
    assert!(seen[0b011] && seen[0b101] && seen[0b110] && !seen[0b111]);
    assert_eq!(min_sum, 2);

    // CX-C: binary equality / equality / opposition links
    let sat = |m: usize, x: [u8; 3]| ((m & 1) == 0 || x[0] == x[1])
        && ((m & 2) == 0 || x[1] == x[2]) && ((m & 4) == 0 || x[0] != x[2]);
    let any = |m: usize| (0..8u8).any(|t| sat(m, [t & 1, (t >> 1) & 1, (t >> 2) & 1]));
    assert!(any(0b011) && any(0b101) && any(0b110) && !any(0b111));
}

// ---------- Part E: worked example (ties, zero-price arcs, gauge residual) ----------
fn part_e() {
    let (x, y, z) = (2usize, 3usize, 4usize);
    let c1 = Chart { p: vec![arc(R, x, 2, 1), arc(x, V, 1, 3)], q: vec![arc(V, R, -1, 1)] };
    let c2 = Chart { p: vec![arc(R, V, 5, 0)], q: vec![arc(V, y, 0, 0), arc(y, R, -2, 4)] };
    let c3 = Chart { p: vec![arc(R, V, 2, 2)], q: vec![arc(V, z, 1, 1), arc(z, R, 0, 1)] };
    assert_eq!(formula(&c1), (2, Iv::Closed(1, 3)));
    assert_eq!(formula(&c2), (0, Iv::All));
    assert_eq!(formula(&c3), (3, Iv::Closed(2, 2)));
    let cs = [c1, c2, c3];
    let f: Vec<Iv> = cs.iter().map(|c| formula(c).1).collect();
    assert_eq!(family_witness(&f), 2);
    let pi = glue(&cs, 2, 5);
    assert_eq!(pi, vec![0, 2, 1, 2, 0]);
    let (mins, seen, min_sum) = brute(&cs, 5);
    assert_eq!(mins, vec![2, 0, 3]);
    assert!(seen[0b111]);
    assert_eq!(min_sum, 5);
    for i in 0..3 { assert_eq!(cost(&cs[i], &pi) - mins[i], 0); }
    let mut alt = pi.clone(); alt[z] = 3;               // other tie-break on chart 3
    assert_eq!(cost(&cs[2], &alt), 3);
    let mut shifted = pi.clone(); shifted[x] += 1;      // un-normalised witness
    assert_eq!(cost(&cs[0], &shifted) - mins[0], 2);    // residual appears
}

fn main() {
    part_a();
    part_b();
    part_c_single();
    part_c_families();
    part_d();
    part_e();
    println!("all oracle checks passed");
}
```

## 7. Interfaces to the existing pairwise model

I do not know the signatures of your lemmas. The "likely source" column is a guess to confirm.

| # | Needed | Likely source |
|---|---|---|
| I1 | Declared carrier `V` with `DecidableEq`, and `SplitCycle.verts : List V` | New |
| I2 | `cost : SplitCycle → (V → Int) → Nat` and `minCost` | Existing cost, lifted to functions on `V` |
| I3 | `minCost ≤ cost π` | `split_boundary_minimum` or `split_minimum_interval` |
| I4 | Locality: agreement on `verts` gives equal cost | Probably new |
| I5 | `cost π = minCost → (interval c).Contains (π v − π r)` | One direction of `interval_witness_exact` |
| I6 | Witness as a `def`, with `cost (wit δ) = minCost` | Other direction of `interval_witness_exact`. If that lemma is an `∃` in `Prop`, a `def` must be exposed, or the glue rebuilt by list induction inside the proof. |
| I7 | Gauge: `wit δ r = 0`, `wit δ v = δ`, or translation invariance of cost to normalise | New or existing |
| I8 | `interval c` is never invalid | From `split_minimum_interval` |
| I9 | Common `(r, v)` and orientation; if a chart is reversed, `closed l h ↦ closed (−h) (−l)` | New |
| I10 | Separation `cs.Pairwise (Sep r v)` | New hypothesis |
| I11 | `JointAttainment c d ↔ ∃ π, both costs minimal` on the carrier | Bridge; makes `joint_attainment_iff_intersection` the n = 2 case |
| I12 | `Meets` ↔ the intersection predicate in your pairwise lemma | Bridge |
| I13 | `triple_helly` as the n = 3 corollary of `family_helly` | Regression check |

## 8. Delta: checked three-chart theorem versus a global potential

**Checked.** Three intervals with pairwise meets have a common δ. At that δ there are six local potentials, each with its individual minimum cost.

**Not checked, and required for a global potential:**

1. A declared carrier `V` containing all chart vertices, with `r` and `v` identified across charts (I1).
2. The separation hypothesis on that carrier (I10).
3. One function `π : V → ℤ`. A common δ gives agreement of differences; agreement of values at `r` and `v` needs gauge normalisation (I7).
4. Locality, to transfer each cost from a local potential to the restriction of π (I4).
5. Re-evaluation of each original cost on π itself, with zero residual (`glue_attains`). The checked theorem evaluates costs on the pieces.
6. The step from 3 to arbitrary finite n, including n = 0 and n = 1.
7. Scope of "global": π is jointly optimal for the listed charts only. Vertices off all charts get 0, and nothing is claimed for arcs outside the charts.
8. General overlap is excluded and false in general (CX-A, CX-B).

## 9. Scope

The interval theorem is a combinatorial fact about finitely many subsets of ℤ. The earlier amplitude-residual episode is used here only as a method: assemble, substitute into every original cost, and account for every term. No continuum, wave, or physical statement follows from any of this, and none is claimed.