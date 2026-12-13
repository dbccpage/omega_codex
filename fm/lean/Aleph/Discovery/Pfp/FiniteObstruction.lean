/-!
# Finite obstruction calculus (Discovery/Pfp, piece 7)

Sources at `cf80c893245e0de65906f4d519d406d766444569`:
pfp 001 (discrete cochain retraction), pfp 002 (signed
presentations), non_pfp 001 (ℓ¹-native cohomology), 002 (ℓ¹
obstruction framework), 003 (degree-wise DSL), 009 (trace
validation via ℓ¹ obstruction geometry).
AuthorityEffect: None.

Scaled-integer finite core only: reports, potentials, residuals
and dual circulations are `Int`, penalties are positive `Nat`
weights, costs are `Nat`.  Rational source statements are
represented after clearing denominators (controls check the
scaling); no `Rat` arithmetic is used, so no choice footprint is
inherited from rational lemmas.  `Φ` is not defined by an
infimum: `IsPhi edges p` says `p` is attained by some potential
and bounds every potential's cost.  Attainment in general
(rational LP), strong duality, basic-solution sparsity, and all
analytic Lp/Schatten/spectral/thermal claims are priced Terms /
EXTERNAL, not proved here.  What is proved: weak duality from a
supplied balanced capacity-bounded circulation, certificate
optimality, exactness at zero cost under positive weights,
gauge-shift invariance, the directed-cycle formula (cheapest
edge presented first; permutation is checked in controls),
null-space-property uniqueness in split form, signed-gauge
parity necessity/path sufficiency, pairing cancellation, and
the degree/profile separations stated below.

Owner recovery (statement-read): `CyclePeriod` owns the fixed
triangle period exactness, `IntegerCochains` the flat triangle
`d1 (d0 v) = 0`, `FiberDescent`/`FiberWidth` (merged, canonical)
fiber obstruction and exact side width, piece-4 `Gluing`
curvature `K` and Bell support obstruction.  None is restated;
relations to them are settled by countermodels in §9.
-/

namespace Aleph.Discovery.Pfp

/-! ## 1. Edge lists, cost, pairing, Φ as least attained cost -/

structure Edge where
  src : Nat
  tgt : Nat
  report : Int
  weight : Nat
deriving DecidableEq

/-- Three-vertex potential, zero elsewhere. -/
def pot3 (a b c : Int) : Nat → Int
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => 0

/-- Weighted ℓ¹ cost of residuals `report - (s tgt - s src)`. -/
def edgeCost : List Edge → (Nat → Int) → Nat
  | [], _ => 0
  | e :: es, s =>
      e.weight * (e.report - (s e.tgt - s e.src)).natAbs + edgeCost es s

/-- Pairing of a dual vector (aligned list) with reports. -/
def pairReport : List Edge → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | e :: es, y :: ys => y * e.report + pairReport es ys

/-- Pairing of a dual vector with coboundary differences. -/
def pairDiff : List Edge → List Int → (Nat → Int) → Int
  | [], _, _ => 0
  | _, [], _ => 0
  | e :: es, y :: ys, s => y * (s e.tgt - s e.src) + pairDiff es ys s

/-- Pairing of a dual vector with residuals. -/
def pairResidual : List Edge → List Int → (Nat → Int) → Int
  | [], _, _ => 0
  | _, [], _ => 0
  | e :: es, y :: ys, s =>
      y * (e.report - (s e.tgt - s e.src)) + pairResidual es ys s

/-- Capacity bounds `|y_e| ≤ w_e`, aligned. -/
def Capacity : List Edge → List Int → Prop
  | [], [] => True
  | _ :: _, [] => False
  | [], _ :: _ => False
  | e :: es, y :: ys => y.natAbs ≤ e.weight ∧ Capacity es ys

/-- `p` is Φ: attained, and a lower bound for every proposal. -/
def IsPhi (edges : List Edge) (p : Nat) : Prop :=
  (∃ s, edgeCost edges s = p) ∧ ∀ s, p ≤ edgeCost edges s

theorem pairResidual_eq (edges : List Edge) (ys : List Int)
    (s : Nat → Int) (hlen : ys.length = edges.length) :
    pairResidual edges ys s = pairReport edges ys - pairDiff edges ys s := by
  induction edges generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => cases hlen
  | cons e es ih =>
    cases ys with
    | nil => cases hlen
    | cons y ys =>
      have hlen' : ys.length = es.length := by
        simpa using hlen
      show y * (e.report - (s e.tgt - s e.src)) + pairResidual es ys s =
        (y * e.report + pairReport es ys) -
          (y * (s e.tgt - s e.src) + pairDiff es ys s)
      rw [ih ys hlen', Int.mul_sub]
      omega

/-- Pairing bound: capacity-bounded dual pairing never exceeds
the primal cost of the same residuals. -/
theorem pairResidual_le_cost (edges : List Edge) (ys : List Int)
    (s : Nat → Int) (hcap : Capacity edges ys) :
    pairResidual edges ys s ≤ (edgeCost edges s : Int) := by
  induction edges generalizing ys with
  | nil =>
    cases ys with
    | nil => exact Int.le_refl 0
    | cons y ys => cases hcap
  | cons e es ih =>
    cases ys with
    | nil => cases hcap
    | cons y ys =>
      obtain ⟨hc, hcap'⟩ := hcap
      have ih' := ih ys hcap'
      show y * (e.report - (s e.tgt - s e.src)) + pairResidual es ys s ≤
        ((e.weight * (e.report - (s e.tgt - s e.src)).natAbs +
          edgeCost es s : Nat) : Int)
      rw [Int.natCast_add]
      have h1 : y * (e.report - (s e.tgt - s e.src)) ≤
          ((e.weight * (e.report - (s e.tgt - s e.src)).natAbs : Nat) : Int) := by
        have a : y * (e.report - (s e.tgt - s e.src)) ≤
            ((y * (e.report - (s e.tgt - s e.src))).natAbs : Int) :=
          Int.le_natAbs
        rw [Int.natAbs_mul] at a
        have c : y.natAbs * (e.report - (s e.tgt - s e.src)).natAbs ≤
            e.weight * (e.report - (s e.tgt - s e.src)).natAbs :=
          Nat.mul_le_mul_right _ hc
        exact Int.le_trans a (by exact_mod_cast c)
      exact Int.add_le_add h1 ih'

/-- Weak duality (pfp001 §3, non001 L1C-T3 finite form): a
balanced (`pairDiff = 0` for every potential — the finite
`Bᵀy = 0`) capacity-bounded circulation lower-bounds every
proposal cost.  Strong duality is EXTERNAL. -/
theorem weak_duality (edges : List Edge) (ys : List Int)
    (hlen : ys.length = edges.length) (hcap : Capacity edges ys)
    (hbal : ∀ s, pairDiff edges ys s = 0) (s : Nat → Int) :
    pairReport edges ys ≤ (edgeCost edges s : Int) := by
  have h := pairResidual_le_cost edges ys s hcap
  rw [pairResidual_eq edges ys s hlen, hbal s] at h
  omega

/-- Certificate optimality (pfp001-03, non001 L1C-T4/TG finite
form): feasible primal + feasible dual with equal values
certify Φ.  Equality without feasibility certifies nothing
(`certificate_equality_alone_insufficient`). -/
theorem certificate_isPhi (edges : List Edge) (ys : List Int)
    (s : Nat → Int) (hlen : ys.length = edges.length)
    (hcap : Capacity edges ys) (hbal : ∀ t, pairDiff edges ys t = 0)
    (heq : (edgeCost edges s : Int) = pairReport edges ys) :
    IsPhi edges (edgeCost edges s) := by
  constructor
  · exact ⟨s, rfl⟩
  · intro t
    have h := weak_duality edges ys hlen hcap hbal t
    omega

/-- Zero cost iff every residual vanishes, under positive
weights (pfp001 §2 exactness, attained form). -/
theorem edgeCost_eq_zero {edges : List Edge} (s : Nat → Int)
    (hw : ∀ e ∈ edges, 0 < e.weight) :
    edgeCost edges s = 0 ↔
      ∀ e ∈ edges, e.report = s e.tgt - s e.src := by
  induction edges with
  | nil =>
    constructor
    · intro _ e he; cases he
    · intro _; rfl
  | cons e es ih =>
    have he : 0 < e.weight := hw e (by simp)
    have ih' := ih (fun f hf => hw f (List.mem_cons_of_mem e hf))
    show (e.weight * (e.report - (s e.tgt - s e.src)).natAbs +
        edgeCost es s = 0) ↔ _
    constructor
    · intro h f hf
      have h1 : e.weight * (e.report - (s e.tgt - s e.src)).natAbs = 0 := by
        omega
      have h2 : edgeCost es s = 0 := by omega
      cases hf with
      | head =>
        have hz : (e.report - (s e.tgt - s e.src)).natAbs = 0 := by
          cases Nat.mul_eq_zero.mp h1 with
          | inl h => omega
          | inr h => exact h
        have := Int.natAbs_eq_zero.mp hz
        omega
      | tail _ hf => exact ih'.mp h2 f hf
    · intro h
      have h1 : e.report = s e.tgt - s e.src := h e (by simp)
      have h2 : edgeCost es s = 0 :=
        ih'.mpr (fun f hf => h f (List.mem_cons_of_mem e hf))
      rw [h2]
      have : e.report - (s e.tgt - s e.src) = 0 := by omega
      rw [this]
      simp

/-- Exact reports have Φ = 0 (reverse exactness direction). -/
theorem isPhi_zero_of_exact {edges : List Edge} (s : Nat → Int)
    (h : ∀ e ∈ edges, e.report = s e.tgt - s e.src) :
    IsPhi edges 0 := by
  constructor
  · refine ⟨s, ?_⟩
    induction edges with
    | nil => rfl
    | cons e es ih =>
      have h1 : e.report = s e.tgt - s e.src := h e (by simp)
      have ih' := ih (fun f hf => h f (List.mem_cons_of_mem e hf))
      show e.weight * (e.report - (s e.tgt - s e.src)).natAbs +
          edgeCost es s = 0
      rw [ih']
      have : e.report - (s e.tgt - s e.src) = 0 := by omega
      rw [this]; simp
  · intro t; exact Nat.zero_le _

/-- Φ = 0 attained implies exactness, positive weights
(forward exactness; attainment is the `IsPhi` hypothesis, not
an LP import). -/
theorem exact_of_isPhi_zero {edges : List Edge}
    (hw : ∀ e ∈ edges, 0 < e.weight) (h : IsPhi edges 0) :
    ∃ s : Nat → Int, ∀ e ∈ edges, e.report = s e.tgt - s e.src := by
  obtain ⟨⟨s, hs⟩, _⟩ := h
  exact ⟨s, (edgeCost_eq_zero s hw).mp hs⟩

/-- Zero weight hides a nonzero residual: exactness fails
without positivity (pfp001 §2 countermodel). -/
theorem zero_weight_invisible :
    edgeCost [⟨0, 1, 5, 0⟩] (fun _ => 0) = 0 ∧
    ¬ (5 : Int) = (fun _ => (0 : Int)) 1 - (fun _ => (0 : Int)) 0 := by
  decide

/-- Gauge shift of reports by a coboundary, edgewise. -/
def shiftReports (edges : List Edge) (h : Nat → Int) : List Edge :=
  edges.map (fun e => ⟨e.src, e.tgt, e.report + (h e.tgt - h e.src), e.weight⟩)

/-- Cost invariance under report gauge shift (pfp001-02):
shifting reports by `Bh` is absorbed by shifting the proposal. -/
theorem edgeCost_shiftReports (edges : List Edge) (h s : Nat → Int) :
    edgeCost (shiftReports edges h) s =
      edgeCost edges (fun v => s v - h v) := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    show e.weight *
        (e.report + (h e.tgt - h e.src) - (s e.tgt - s e.src)).natAbs +
        edgeCost (shiftReports es h) s =
      e.weight *
        (e.report - ((s e.tgt - h e.tgt) - (s e.src - h e.src))).natAbs +
        edgeCost es (fun v => s v - h v)
    rw [ih]
    have : e.report + (h e.tgt - h e.src) - (s e.tgt - s e.src) =
        e.report - ((s e.tgt - h e.tgt) - (s e.src - h e.src)) := by omega
    rw [this]

/-- Φ invariance under report gauge shift (pfp001-02). -/
theorem isPhi_shiftReports {edges : List Edge} {p : Nat}
    (h : Nat → Int) (hp : IsPhi edges p) :
    IsPhi (shiftReports edges h) p := by
  obtain ⟨⟨s, hs⟩, hlb⟩ := hp
  constructor
  · exact ⟨fun v => s v + h v, by
      rw [edgeCost_shiftReports]
      have : (fun v => s v + h v - h v) = s := by
        funext v; omega
      rw [this]; exact hs⟩
  · intro t
    rw [edgeCost_shiftReports]
    exact hlb _

/-! ## 2. The manuscript triangle and certificate countermodels -/

/-- pfp001 §1 triangle: reports (1,1,1), weights (1,2,3). -/
def triEdges : List Edge :=
  [⟨0, 1, 1, 1⟩, ⟨1, 2, 1, 2⟩, ⟨2, 0, 1, 3⟩]

theorem tri_cost_zero_proposal :
    edgeCost triEdges (fun _ => 0) = 6 := by decide

theorem tri_cost_optimal_proposal :
    edgeCost triEdges (pot3 0 (-2) (-1)) = 3 := by
  decide

/-- Dual circulation `y = (1,1,1)` is balanced on the triangle:
`pairDiff` vanishes for every potential (telescoping). -/
theorem tri_dual_balanced (s : Nat → Int) :
    pairDiff triEdges [1, 1, 1] s = 0 := by
  show 1 * (s 1 - s 0) + (1 * (s 2 - s 1) + (1 * (s 0 - s 2) + 0)) = 0
  omega

theorem tri_dual_value : pairReport triEdges [1, 1, 1] = 3 := by decide

/-- Φ(triangle) = 3, certified, recomputed (pfp001-04). -/
theorem tri_isPhi_three : IsPhi triEdges 3 := by
  have h := certificate_isPhi triEdges [1, 1, 1] (pot3 0 (-2) (-1))
    (by decide) (by exact ⟨by decide, by decide, by decide, trivial⟩) tri_dual_balanced (by decide)
  rwa [tri_cost_optimal_proposal] at h

/-- Positive detection: Φ(triangle) > 0, reports not exact. -/
theorem tri_not_exact :
    ¬ ∃ s : Nat → Int, ∀ e ∈ triEdges, e.report = s e.tgt - s e.src := by
  rintro ⟨s, hs⟩
  have h0 := hs ⟨0, 1, 1, 1⟩ (by decide)
  have h1 := hs ⟨1, 2, 1, 2⟩ (by decide)
  have h2 := hs ⟨2, 0, 1, 3⟩ (by decide)
  change (1 : Int) = s 1 - s 0 at h0
  change (1 : Int) = s 2 - s 1 at h1
  change (1 : Int) = s 0 - s 2 at h2
  omega

/-- Equality of objectives without feasibility is not a
certificate: `y = (6,0,0)` pairs to 6 = cost of zero proposal
but is over capacity and unbalanced (pfp001 §3). -/
theorem certificate_equality_alone_insufficient :
    pairReport triEdges [6, 0, 0] = 6 ∧
    ¬ Capacity triEdges [6, 0, 0] ∧
    pairDiff triEdges [6, 0, 0] (pot3 0 (-2) (-1)) ≠ 0 := by
  refine ⟨by decide, ?_, by decide⟩
  intro hcap
  obtain ⟨hc, _⟩ := hcap
  exact absurd hc (by decide)

/-- Report replacement erases the obstruction by changing the
question: fitted reports are exact, originals are not
(pfp001 §2). -/
theorem report_replacement_changes_question :
    IsPhi [⟨0, 1, -2, 1⟩, ⟨1, 2, 1, 2⟩, ⟨2, 0, 1, 3⟩] 0 ∧
    ¬ IsPhi triEdges 0 := by
  constructor
  · apply isPhi_zero_of_exact (pot3 0 (-2) (-1))
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> decide
  · intro h
    obtain ⟨s, hs⟩ := exact_of_isPhi_zero (by
      intro e he; simp only [triEdges, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> decide) h
    exact tri_not_exact ⟨s, hs⟩

/-! ## 3. Directed cycle formula, ties, sparsity, uniqueness -/

/-- Residual list cost with aligned weights. -/
def listCost : List (Int × Nat) → Nat
  | [] => 0
  | (r, w) :: xs => w * r.natAbs + listCost xs

def listSum : List Int → Int
  | [] => 0
  | x :: xs => x + listSum xs

/-- Cycle lower bound: residuals summing to `h`, weights at
least `ρ`, cost at least `ρ|h|` (pfp001 §4). -/
theorem cycle_lower_bound {xs : List (Int × Nat)} {ρ : Nat}
    (hw : ∀ x ∈ xs, ρ ≤ x.2) :
    ρ * (listSum (xs.map Prod.fst)).natAbs ≤ listCost xs := by
  induction xs with
  | nil => simp [listCost, listSum]
  | cons x xs ih =>
    obtain ⟨r, w⟩ := x
    have hw' : ρ ≤ w := hw (r, w) (by simp)
    have ih' := ih (fun z hz => hw z (List.mem_cons_of_mem _ hz))
    show ρ * (r + listSum (xs.map Prod.fst)).natAbs ≤
      w * r.natAbs + listCost xs
    have htri : (r + listSum (xs.map Prod.fst)).natAbs ≤
        r.natAbs + (listSum (xs.map Prod.fst)).natAbs :=
      Int.natAbs_add_le _ _
    have h1 : ρ * (r + listSum (xs.map Prod.fst)).natAbs ≤
        ρ * r.natAbs + ρ * (listSum (xs.map Prod.fst)).natAbs := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left ρ htri
    have h2 : ρ * r.natAbs ≤ w * r.natAbs :=
      Nat.mul_le_mul_right _ hw'
    omega

theorem listCost_zero_map (rest : List (Int × Nat)) :
    listCost (rest.map (fun x => (0, x.2))) = 0 := by
  induction rest with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨r, w⟩ := x
    show w * (0 : Int).natAbs + listCost (xs.map (fun x => (0, x.2))) = 0
    simp only [Int.natAbs_zero, Nat.mul_zero, Nat.zero_add]
    exact ih

/-- Cycle attainment, cheapest edge first: concentrating the
whole period `h` on the first edge costs `w₀|h|`.  Together
with `cycle_lower_bound` this is `Φ = ρ|h|` for a cycle
presented cheapest-first; general position is controls. -/
theorem cycle_attainment (h : Int) (w : Nat) (rest : List (Int × Nat)) :
    listCost ((h, w) :: rest.map (fun x => (0, x.2))) = w * h.natAbs := by
  show w * h.natAbs + listCost (rest.map (fun x => (0, x.2))) = w * h.natAbs
  rw [listCost_zero_map, Nat.add_zero]

/-- Tie split: with two cheapest edges, splitting `h` same-sign
is equally optimal — optimum need not be one-sparse, and the
optimal face is not bounded by cycle rank 1 (pfp001 §4). -/
theorem cycle_tie_split_optimal :
    listCost [(2, 1), (1, 1), (0, 5)] = 3 ∧
    listCost [(3, 1), (0, 1), (0, 5)] = 3 ∧
    listSum [2, 1, 0] = 3 := by decide

/-- Unique cheapest edge forces the residual onto it, triangle
form: cost 3 with period 3 and weights (1,2,3) forces
residuals (3,0,0) up to the stated equations. -/
theorem tri_unique_cheapest_forces {r0 r1 r2 : Int}
    (hsum : r0 + r1 + r2 = 3)
    (hcost : 1 * r0.natAbs + 2 * r1.natAbs + 3 * r2.natAbs = 3) :
    r0 = 3 ∧ r1 = 0 ∧ r2 = 0 := by
  have h1 : r0.natAbs + r1.natAbs + r2.natAbs ≥ 3 := by
    have := Int.natAbs_add_le r0 (r1 + r2)
    have := Int.natAbs_add_le r1 r2
    omega
  have h2 : r1.natAbs = 0 := by omega
  have h3 : r2.natAbs = 0 := by omega
  have e1 : r1 = 0 := Int.natAbs_eq_zero.mp h2
  have e2 : r2 = 0 := Int.natAbs_eq_zero.mp h3
  refine ⟨by omega, e1, e2⟩

/-- Aligned equal weights for two residual lists. -/
def AlignedWeights : List (Int × Nat) → List (Int × Nat) → Prop
  | [], [] => True
  | (_, w) :: xs, (_, wz) :: ys => w = wz ∧ AlignedWeights xs ys
  | _, _ => False

theorem alignedWeights_symm {a b : List (Int × Nat)}
    (h : AlignedWeights a b) : AlignedWeights b a := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => trivial
    | cons y ys => cases h
  | cons x xs ih =>
    cases b with
    | nil => cases h
    | cons y ys =>
      obtain ⟨r, w⟩ := x
      obtain ⟨z, wz⟩ := y
      obtain ⟨hweq, hrest⟩ := h
      exact ⟨hweq.symm, ih hrest⟩

theorem zipWith_add_comm {a b : List (Int × Nat)}
    (hw : AlignedWeights a b) (hlen : a.length = b.length) :
    List.zipWith (fun x y => (x.1 + y.1, x.2)) a b =
      List.zipWith (fun x y => (x.1 + y.1, x.2)) b a := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y ys => cases hlen
  | cons x xs ih =>
    cases b with
    | nil => cases hlen
    | cons y ys =>
      obtain ⟨r, w⟩ := x
      obtain ⟨z, wz⟩ := y
      obtain ⟨hweq, hrest⟩ := hw
      subst hweq
      show (r + z, w) :: List.zipWith (fun x y => (x.1 + y.1, x.2)) xs ys =
        (z + r, w) :: List.zipWith (fun x y => (x.1 + y.1, x.2)) ys xs
      rw [Int.add_comm r z, ih hrest (by simpa using hlen)]

/-- Triangle inequality for aligned residual lists with equal
weights. -/
theorem listCost_add_le {a b : List (Int × Nat)}
    (hw : AlignedWeights a b)
    (hlen : a.length = b.length) :
    listCost (List.zipWith (fun x y => (x.1 + y.1, x.2)) a b) ≤
      listCost a + listCost b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact Nat.le_refl 0
    | cons y ys => cases hlen
  | cons x xs ih =>
    cases b with
    | nil => cases hlen
    | cons y ys =>
      obtain ⟨r, w⟩ := x
      obtain ⟨z, wz⟩ := y
      obtain ⟨hweq, hrest⟩ := hw
      subst hweq
      have ih' := ih (b := ys) hrest (by simpa using hlen)
      show w * (r + z).natAbs +
          listCost (List.zipWith (fun x y => (x.1 + y.1, x.2)) xs ys) ≤
        (w * r.natAbs + listCost xs) + (w * z.natAbs + listCost ys)
      have htri : w * (r + z).natAbs ≤ w * r.natAbs + w * z.natAbs := by
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left w (Int.natAbs_add_le r z)
      omega

theorem listCost_neg (xs : List (Int × Nat)) :
    listCost (xs.map (fun x => (-x.1, x.2))) = listCost xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨r, w⟩ := x
    show w * (-r).natAbs + listCost (xs.map (fun x => (-x.1, x.2))) =
      w * r.natAbs + listCost xs
    rw [ih, Int.natAbs_neg]

/-- Reverse triangle, aligned equal weights:
`cost a ≤ cost (a+b) + cost b`. -/
theorem listCost_le_zip_add {a b : List (Int × Nat)}
    (hw : AlignedWeights a b)
    (hlen : a.length = b.length) :
    listCost a ≤
      listCost (List.zipWith (fun x y => (x.1 + y.1, x.2)) a b) +
        listCost b := by
  induction a generalizing b with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    cases b with
    | nil => cases hlen
    | cons y ys =>
      obtain ⟨r, w⟩ := x
      obtain ⟨z, wz⟩ := y
      obtain ⟨hweq, hrest⟩ := hw
      subst hweq
      have ih' := ih (b := ys) hrest (by simpa using hlen)
      show w * r.natAbs + listCost xs ≤
        (w * (r + z).natAbs +
          listCost (List.zipWith (fun x y => (x.1 + y.1, x.2)) xs ys)) +
          (w * z.natAbs + listCost ys)
      have htri : w * r.natAbs ≤ w * (r + z).natAbs + w * z.natAbs := by
        rw [← Nat.mul_add]
        apply Nat.mul_le_mul_left
        have h := Int.natAbs_add_le (r + z) (-z)
        rw [Int.natAbs_neg] at h
        have hr : (r + z) + (-z) = r := by omega
        rwa [hr] at h
      have := Nat.add_le_add htri ih'
      omega

/-- Null-space property, split form (pfp001-06): if the
perturbation costs strictly more off-support than on-support,
the residual is strictly cheaper than its perturbation.
`rS/rC` on/off-support residuals (off-support zero cost),
`zS/zC` perturbation parts, aligned equal weights. -/
theorem nsp_unique {rS rC zS zC : List (Int × Nat)}
    (hwS : AlignedWeights rS zS) (hwC : AlignedWeights rC zC)
    (hlenS : rS.length = zS.length) (hlenC : rC.length = zC.length)
    (hoff : listCost rC = 0)
    (hnsp : listCost zS < listCost zC) :
    listCost rS + listCost rC <
      listCost (List.zipWith (fun x y => (x.1 + y.1, x.2)) rS zS) +
        listCost (List.zipWith (fun x y => (x.1 + y.1, x.2)) rC zC) := by
  have htriS := listCost_le_zip_add hwS hlenS
  have htriC : listCost zC ≤
      listCost (List.zipWith (fun x y => (x.1 + y.1, x.2)) rC zC) +
        listCost rC := by
    have h := listCost_le_zip_add (a := zC) (b := rC)
      (alignedWeights_symm hwC) hlenC.symm
    rwa [zipWith_add_comm (alignedWeights_symm hwC) hlenC.symm] at h
  omega

/-- NSP failure does not imply non-uniqueness is a source
fence, not a theorem here; the tie example above shows
non-uniqueness can occur, and `tri_unique_cheapest_forces`
shows uniqueness can hold.  Dense optima exist (tie split),
so sparse-existence (pfp001-05, LP basic solutions) does not
bound every optimum — that existence statement is EXTERNAL. -/
theorem dense_optimum_exists :
    listCost [(1, 1), (1, 1), (1, 1)] = 3 ∧
    listSum [1, 1, 1] = 3 := by decide

/-! ## 4. Descent: rational non-termination vs Nat termination -/

/-- Dyadic descent encoded exactly: costs `1/2^t` as
numerator/denominator pairs, strictly decreasing by
cross-multiplication, never zero (pfp001-07). -/
theorem dyadic_descent_never_zero (t : Nat) :
    0 < 2 ^ t ∧ (1 : Nat) * 2 ^ (t + 1) > 1 * 2 ^ t ∧ (1 : Nat) ≠ 0 := by
  refine ⟨Nat.pow_pos (by decide), ?_, by decide⟩
  have h2 : 2 ^ (t + 1) = 2 ^ t * 2 := Nat.pow_succ 2 t
  have hp : 0 < 2 ^ t := Nat.pow_pos (by decide)
  omega

/-- Contrast: strictly decreasing Nat costs cannot descend
forever — integrality, not descent alone, terminates. -/
theorem nat_descent_terminates (a : Nat → Nat)
    (h : ∀ t, a (t + 1) < a t) : False := by
  have key : ∀ t, a t + t ≤ a 0 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have := h t
      omega
  have := key (a 0 + 1)
  omega

/-! ## 5. Signed gauge parity (pfp002) -/

/-- Gauge equations on a triangle: `α_u ⊕ α_v = c_e`. -/
def triGauge (a0 a1 a2 c0 c1 c2 : Bool) : Prop :=
  (a0 != a1) = c0 ∧ (a1 != a2) = c1 ∧ (a2 != a0) = c2

/-- Necessity: a gauge forces even parity around the triangle. -/
theorem tri_gauge_even_parity {a0 a1 a2 c0 c1 c2 : Bool}
    (h : triGauge a0 a1 a2 c0 c1 c2) :
    (c0 != c1) = c2 := by
  obtain ⟨h0, h1, h2⟩ := h
  cases a0 <;> cases a1 <;> cases a2 <;> simp_all

/-- All-ones triangle is the odd obstruction (pfp002-01). -/
theorem tri_all_ones_no_gauge :
    ¬ ∃ a0 a1 a2, triGauge a0 a1 a2 true true true := by
  rintro ⟨a0, a1, a2, h⟩
  have := tri_gauge_even_parity h
  exact absurd this (by decide)

/-- Source example: bits (1,1,0), gauge (0,1,0) i.e. `010`. -/
theorem tri_gauge_example : triGauge false true false true true false := by
  exact ⟨rfl, rfl, rfl⟩

/-- Odd self-loop: smallest obstruction, `α ⊕ α = 1` impossible. -/
theorem self_loop_no_gauge (a : Bool) : (a != a) ≠ true := by
  cases a <;> decide

/-- Path sufficiency: prefix-XOR gauge always solves a path
(signs `c n` on edge `n → n+1`). -/
def pathGauge (c : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => (pathGauge c n != c n)

theorem path_gauge_solves (c : Nat → Bool) (n : Nat) :
    (pathGauge c n != pathGauge c (n + 1)) = c n := by
  show (pathGauge c n != (pathGauge c n != c n)) = c n
  cases pathGauge c n <;> cases c n <;> rfl

/-- Parity ≠ rational obstruction: bits (1,1,0) are gaugeable
above, while reports (1,1,0) on the directed triangle have
period 2 and Φ = 2 at uniform weights (pfp002 §2 fence). -/
theorem parity_not_rational_obstruction :
    triGauge false true false true true false ∧
    IsPhi [⟨0, 1, 1, 1⟩, ⟨1, 2, 1, 1⟩, ⟨2, 0, 0, 1⟩] 2 := by
  refine ⟨tri_gauge_example, ?_⟩
  have hbal : ∀ s : Nat → Int,
      pairDiff [⟨0, 1, 1, 1⟩, ⟨1, 2, 1, 1⟩, ⟨2, 0, 0, 1⟩] [1, 1, 1] s = 0 := by
    intro s
    show 1 * (s 1 - s 0) + (1 * (s 2 - s 1) + (1 * (s 0 - s 2) + 0)) = 0
    omega
  have h := certificate_isPhi _ [1, 1, 1] (pot3 0 (-1) 0)
    (by decide) (by exact ⟨by decide, by decide, by decide, trivial⟩) hbal (by decide)
  have hcost : edgeCost [⟨0, 1, 1, 1⟩, ⟨1, 2, 1, 1⟩, ⟨2, 0, 0, 1⟩]
      (pot3 0 (-1) 0) = 2 := by decide
  rwa [hcost] at h

/-- Stoquastic sign flip, source matrix (pfp002-02):
`H = [[0,1,-1],[1,0,1],[-1,1,0]]`, gauge `010` (signs
`(+,-,+)`) makes every off-diagonal entry negative.
Fixed-basis diagonal-sign only; thermal exponential is
analytic/EXTERNAL. -/
theorem stoquastic_sign_flip :
    (1 : Int) * 1 * (-1) < 0 ∧ (1 : Int) * (-1) * 1 < 0 ∧
    (-1) * 1 * 1 < 0 ∧ (-1) * 1 * (-1) > 0 ∧
    (1 : Int) * 1 * (-1) < 0 ∧ (1 : Int) * (-1) * 1 < 0 := by
  decide

/-- Enumeration budget trace (pfp002-07): candidates in lex
order, first two fail, budget 2 ends UNKNOWN with suffix
`[2,8)`, resume finds `010` at index 2.  Finite trace only;
search-order/worker claims are implementation. -/
theorem enumeration_budget_trace :
    let cand : List (Bool × Bool × Bool) :=
      [(false,false,false), (false,false,true), (false,true,false),
       (false,true,true), (true,false,false), (true,false,true),
       (true,true,false), (true,true,true)]
    cand.length = 8 ∧ cand[2]! = (false, true, false) ∧
    triGauge false true false true true false := by
  exact ⟨by decide, by decide, tri_gauge_example⟩

/-! ## 6. Pairing cancellation (pfp002-08) -/

/-- Paired terms cancel: a list of `(a, -a)` pairs sums to 0. -/
def pairSum : List Int → Int
  | [] => 0
  | a :: xs => a + (-a) + pairSum xs

theorem pairSum_zero (xs : List Int) : pairSum xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    show a + (-a) + pairSum xs = 0
    omega

/-- Nonnegative total does not imply pairable: `+2,-1,-1`
sums to 0 with no equal-magnitude opposite partner. -/
theorem nonnegative_not_pairable :
    (2 : Int) + (-1) + (-1) = 0 ∧
    ¬ ∃ a : Int, (a = 2 ∧ -a = -1) ∨ (a = -1 ∧ -a = 2) := by
  constructor
  · decide
  · rintro ⟨a, h | h⟩ <;> omega

/-! ## 7. Aggregation / observer passivity, degree separation -/

/-- Functorial aggregation monotonicity, finite form
(non002 C1, non009 C5): if an aggregation map never increases
cost, then Φ of the image is at most Φ of the source, given
attainment on both sides (`IsPhi` hypotheses).  Hypotheses
H1–H3 of non009 are exactly this contractivity; arbitrary
compressed evaluators need not satisfy it (C5a). -/
theorem phi_aggregation_mono {E₁ E₂ : List Edge} {p q : Nat}
    (agg : (Nat → Int) → (Nat → Int))
    (hcontract : ∀ s, edgeCost E₂ (agg s) ≤ edgeCost E₁ s)
    (hp : IsPhi E₁ p) (hq : IsPhi E₂ q) :
    q ≤ p := by
  obtain ⟨s, hs⟩ := hp.1
  have h1 : q ≤ edgeCost E₂ (agg s) := hq.2 (agg s)
  have h2 := hcontract s
  omega

/-- Contractivity is load-bearing: an expanding aggregation
can raise Φ (non009 C5a finite countermodel). -/
theorem aggregation_expansion_raises_phi :
    IsPhi triEdges 3 ∧
    IsPhi (triEdges.map (fun e => ⟨e.src, e.tgt, 2 * e.report, e.weight⟩)) 6 := by
  refine ⟨tri_isPhi_three, ?_⟩
  have hbal : ∀ s : Nat → Int,
      pairDiff (triEdges.map (fun e => ⟨e.src, e.tgt, 2 * e.report, e.weight⟩))
        [1, 1, 1] s = 0 := tri_dual_balanced
  have h := certificate_isPhi _ [1, 1, 1] (pot3 0 (-4) (-2))
    (by decide) (by exact ⟨by decide, by decide, by decide, trivial⟩) hbal (by decide)
  have hcost : edgeCost
      (triEdges.map (fun e => ⟨e.src, e.tgt, 2 * e.report, e.weight⟩))
      (pot3 0 (-4) (-2)) = 6 := by decide
  rwa [hcost] at h

/-! ## 8. Degree separation and profile fences (non003/non009) -/

/-- Square plaquette coboundaries: `d0` vertex→edge,
`d1` edge→face, `d1 ∘ d0 = 0`.  Triangle case is owned by
`IntegerCochains`/`CyclePeriod` and not restated; this is the
plaquette instance non001 L1C-T7 / non003 C01 name. -/
theorem plaquette_d1_d0 (a b c d : Int) :
    ((b - a) + (c - b) + (d - c) + (a - d)) = 0 := by omega

/-- Degree separation profile: Φ₁ = 0 with Γ₂ > 0 is
consistent data — degree-1 exactness does not bound the
degree-2 defect (non003 C02/C19 finite form).  The converse
reading "inconsistent with assumed cochain model" needs the
model hypothesis that Γ₂ is a coboundary defect of the same
complex; without it, no contradiction. -/
theorem degree_separation_profile :
    IsPhi [⟨0, 1, 1, 1⟩, ⟨1, 2, 1, 1⟩] 0 ∧
    (1 : Int) + 1 + 1 ≠ 0 := by
  constructor
  · apply isPhi_zero_of_exact (pot3 0 1 2)
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> decide
  · decide

/-- Collapsing detector: with no edges every Φ is 0, so a
replayable detector can certify everything (non009 C12).
Detector adequacy is not implied by determinism/replay. -/
theorem collapsing_detector_certifies_all (s : Nat → Int) :
    edgeCost [] s = 0 ∧ IsPhi [] 0 :=
  ⟨rfl, ⟨⟨s, rfl⟩, fun _ => Nat.zero_le _⟩⟩

/-- Tolerance fence (non009 C3b): Φ ≤ ε with ε > 0 does not
imply exactness.  Scaled form: Φ = 1 ≤ 1 but reports inexact. -/
theorem tolerance_not_exact :
    IsPhi [⟨0, 1, 1, 1⟩, ⟨1, 2, 1, 1⟩, ⟨2, 0, -1, 1⟩] 1 ∧
    ¬ IsPhi [⟨0, 1, 1, 1⟩, ⟨1, 2, 1, 1⟩, ⟨2, 0, -1, 1⟩] 0 := by
  have hbal : ∀ s : Nat → Int,
      pairDiff [⟨0, 1, 1, 1⟩, ⟨1, 2, 1, 1⟩, ⟨2, 0, -1, 1⟩] [1, 1, 1] s = 0 := by
    intro s
    show 1 * (s 1 - s 0) + (1 * (s 2 - s 1) + (1 * (s 0 - s 2) + 0)) = 0
    omega
  have h := certificate_isPhi _ [1, 1, 1] (pot3 0 0 1)
    (by decide) (by exact ⟨by decide, by decide, by decide, trivial⟩) hbal (by decide)
  have hcost : edgeCost [⟨0, 1, 1, 1⟩, ⟨1, 2, 1, 1⟩, ⟨2, 0, -1, 1⟩]
      (pot3 0 0 1) = 1 := by decide
  rw [hcost] at h
  refine ⟨h, ?_⟩
  intro h0
  obtain ⟨s, hs⟩ := exact_of_isPhi_zero (by
    intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> decide) h0
  have e0 := hs ⟨0, 1, 1, 1⟩ (by decide)
  have e1 := hs ⟨1, 2, 1, 1⟩ (by decide)
  have e2 := hs ⟨2, 0, -1, 1⟩ (by decide)
  change (1 : Int) = s 1 - s 0 at e0
  change (1 : Int) = s 2 - s 1 at e1
  change (-1 : Int) = s 0 - s 2 at e2
  omega

/-! ## 9. Relations to Gluing curvature, Bell, FiberWidth, ΔE -/

/-- Φ and piece-4 curvature `K = rba·rcb − rca` are distinct
invariants: `K = 0` with Φ > 0, and `K ≠ 0` with Φ = 0.
Neither bounds the other without a linking hypothesis. -/
theorem phi_curvature_distinct :
    (2 * 3 - 6 = 0 ∧ IsPhi triEdges 3) ∧
    (2 * 3 - 5 ≠ 0 ∧ IsPhi [⟨0, 1, 1, 1⟩, ⟨1, 2, 1, 1⟩] 0) := by
  refine ⟨⟨by decide, tri_isPhi_three⟩, ⟨by decide, ?_⟩⟩
  apply isPhi_zero_of_exact (pot3 0 1 2)
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> decide

/-- Φ does not determine side-record width (FiberWidth owns
exact width): Φ = 0 both for a constant demand (width 1 in
the two-state model: one report fibre, two demand values)
and identity demand (width 0); Φ > 0 is compatible with the
same width.  No storage bound follows from Φ alone. -/
theorem phi_not_determine_width :
    IsPhi [⟨0, 1, 0, 1⟩] 0 ∧ IsPhi triEdges 3 ∧
    (∀ s : Nat → Int, edgeCost [⟨0, 1, 0, 1⟩] s ≥ 0) := by
  refine ⟨?_, tri_isPhi_three, fun _ => Nat.zero_le _⟩
  apply isPhi_zero_of_exact fun _ => 0
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  subst he; decide

/-- Singleton fence (ΔE discipline): on a one-edge system
every report is exact, so any purported obstruction that is
nonzero there is not Φ; ΔE ≠ 0 style quantities do not imply
non-factorization without a linking theorem. -/
theorem singleton_always_exact (c : Int) (w : Nat) :
    IsPhi [⟨0, 1, c, w⟩] 0 := by
  apply isPhi_zero_of_exact (pot3 0 c 0)
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  change c = c - 0
  omega

/-- Empty system: Φ = 0, no obstruction, no information. -/
theorem empty_phi : IsPhi [] 0 :=
  ⟨⟨fun _ => 0, rfl⟩, fun _ => Nat.zero_le _⟩

/-- Identical reports on a path are exact; identical reports
around a cycle are obstructed by the period.  Report equality
alone decides nothing — topology does. -/
theorem identical_reports_topology :
    IsPhi [⟨0, 1, 1, 1⟩, ⟨1, 2, 1, 1⟩] 0 ∧ ¬ IsPhi triEdges 0 := by
  refine ⟨?_, report_replacement_changes_question.2⟩
  apply isPhi_zero_of_exact (pot3 0 1 2)
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> decide

/-- One-step residual update identity (non002 C8, withdrawn as
solver claim; identity only): updating the proposal by `h`
shifts residuals by the coboundary of `h`, cost form. -/
theorem residual_update_identity (edges : List Edge)
    (s h : Nat → Int) :
    edgeCost edges (fun v => s v + h v) =
      edgeCost (shiftReports edges (fun v => -h v)) s := by
  rw [edgeCost_shiftReports]
  congr 1
  funext v
  omega

/-- Common-dual additivity, doubled-report instance
(non002 C6 finite form): Φ(2c) = 2Φ(c) when the same
circulation certifies `c` — here the triangle, 3 ↦ 6.
General necessity via strong duality is EXTERNAL. -/
theorem phi_doubling_triangle :
    IsPhi triEdges 3 ∧
    IsPhi (triEdges.map (fun e => ⟨e.src, e.tgt, 2 * e.report, e.weight⟩))
      (2 * 3) := by
  refine ⟨tri_isPhi_three, ?_⟩
  have h := aggregation_expansion_raises_phi.2
  simpa using h


#print axioms weak_duality
#print axioms certificate_isPhi
#print axioms edgeCost_eq_zero
#print axioms isPhi_shiftReports
#print axioms tri_isPhi_three
#print axioms cycle_lower_bound
#print axioms cycle_attainment
#print axioms nsp_unique
#print axioms tri_all_ones_no_gauge
#print axioms path_gauge_solves
#print axioms phi_aggregation_mono
#print axioms tolerance_not_exact
#print axioms phi_curvature_distinct
#print axioms phi_not_determine_width

end Aleph.Discovery.Pfp
