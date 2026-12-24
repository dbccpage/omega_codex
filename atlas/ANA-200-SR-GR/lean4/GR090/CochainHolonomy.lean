/-!
# GR090: additive cochain curvature, witness holonomy, exact dual witness

Finite mechanisms only (PO-035 R02/R03/R04, with the ledger's
`REQUIRES_CORRECTION` fences applied):

* `d1 ∘ d0 = 0` on an oriented triangle — additive cochain curvature.
  This is NOT identified with the metric Regge deficit (see
  `GR090.ReggeGaussBonnet`); R03's identity claim is not asserted here.
* Cycle holonomy (additive) is invariant under gauge repair `δ ↦ δ + d0 α`.
* Exact rational dual witness: `y ∈ ker (d0)ᵀ`, `‖y‖∞ ≤ 1` certifies
  `y·δ ≤ ‖δ - d0 α‖₁` for every `α` — a checkable certificate replacing
  floating-point LP output (OBL-R04-01).  No LP is solved and no
  "dynamical halting" is claimed (OBL-R04-02/03 remain open).

Core Lean only, exact `Rat`.  AuthorityEffect: None.

Carrier repair (PR #1529): triangle vertices/edges are `Fin 3`
(`C0`/`C1`), cycle vertices/edges are `Fin 4` (`C0Cycle`/`C1Cycle`),
NOT unrestricted `Nat → Rat`.  The old `Nat → Rat` encoding had
spurious coordinates `≥ 3` (resp. `≥ 4`): e.g. `δ` with `δ 3 = 1`
elsewhere `0` has declared triangle holonomy `0` yet is not `d0 α`
for any `α`, since old `d0 α 2 = d0 α 3`.  That legacy encoding is
retained only in the labelled regression section at the end of this
module (`legacyD0`/`legacyHolonomy`); no theorem above it uses it.
Exactness/gauge statements are now full function equalities on the
finite carrier, not equalities restricted to a coordinate list.
-/

namespace GR090.CochainHolonomy

/-- Triangle 0-cochains: potentials on the three vertices. -/
abbrev C0 := Fin 3 → Rat

/-- Triangle 1-cochains: edge data on the three edges `01, 12, 20`. -/
abbrev C1 := Fin 3 → Rat

/-- Unfilled-cycle 0-cochains: potentials on the four vertices. -/
abbrev C0Cycle := Fin 4 → Rat

/-- Unfilled-cycle 1-cochains: edge data on `01, 12, 23, 30`. -/
abbrev C1Cycle := Fin 4 → Rat

/-- Exhaustion of `Fin 3` (core Lean has no `fin_cases`). -/
theorem fin3_cases (e : Fin 3) : e = 0 ∨ e = 1 ∨ e = 2 := by
  match e with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)
  | ⟨n + 3, h⟩ => omega

/-- Exhaustion of `Fin 4`. -/
theorem fin4_cases (e : Fin 4) : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by
  match e with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr (Or.inl rfl))
  | ⟨3, _⟩ => exact Or.inr (Or.inr (Or.inr rfl))
  | ⟨n + 4, h⟩ => omega

/-- Coboundary on the oriented triangle with edges `01, 12, 20`.
The final branch is edge `2` only: on `Fin 3` there is no other
coordinate for it to alias (contrast `legacyD0` below). -/
def d0 (α : C0) : C1 := fun e =>
  if e = 0 then α 1 - α 0 else if e = 1 then α 2 - α 1 else α 0 - α 2

/-- Additive curvature / cycle holonomy on the triangle. -/
def holonomy (δ : C1) : Rat := δ 0 + δ 1 + δ 2

theorem d1_d0_zero (α : C0) : holonomy (d0 α) = 0 := by
  dsimp [holonomy, d0]
  grind

theorem holonomy_gauge_invariant (δ : C1) (α : C0) :
    holonomy (fun e => δ e + d0 α e) = holonomy δ := by
  dsimp [holonomy, d0]
  grind

/-- Exact data has zero holonomy; nonzero holonomy obstructs exactness. -/
theorem exact_holonomy_zero (δ : C1) (α : C0) (h : δ = d0 α) :
    holonomy δ = 0 := by
  rw [h]; exact d1_d0_zero α

/-- Converse on the triangle: zero holonomy gives explicit potentials,
with full equality `δ = d0 α` on `Fin 3` (previously only equality on
the listed coordinates of an unrestricted `Nat → Rat`). -/
theorem zero_holonomy_exact (δ : C1) (h : holonomy δ = 0) :
    ∃ α : C0, δ = d0 α := by
  refine ⟨fun v => if v = 0 then 0 else if v = 1 then δ 0 else δ 0 + δ 1, ?_⟩
  funext e
  rcases fin3_cases e with rfl | rfl | rfl <;>
    dsimp [holonomy, d0] at * <;> grind

/-! ### Exact L1 dual witness (triangle instance, general mechanism) -/

def l1 (δ : C1) : Rat := Rat.abs (δ 0) + Rat.abs (δ 1) + Rat.abs (δ 2)

/-- `y` in `ker (d0)ᵀ` on the triangle iff `y 0 = y 1 = y 2`
(each vertex balance is a difference of two coordinates). -/
theorem ker_d0T_triangle (y : C1)
    (h0 : y 2 - y 0 = 0) (h1 : y 0 - y 1 = 0) : y 0 = y 1 ∧ y 1 = y 2 := by
  constructor <;> grind

/-- Certified lower bound: if `y ∈ ker (d0)ᵀ` and `|y e| ≤ 1`, then
`y·δ ≤ ‖δ - d0 α‖₁` for every gauge repair `α`.  Proof: `y·d0 α = 0`
by telescoping, then `|y·r| ≤ ‖r‖₁` coordinatewise. -/
theorem dual_witness_bound (δ y : C1) (α : C0)
    (hker : y 0 = y 1 ∧ y 1 = y 2)
    (hy : Rat.abs (y 0) ≤ 1 ∧ Rat.abs (y 1) ≤ 1 ∧ Rat.abs (y 2) ≤ 1) :
    y 0 * δ 0 + y 1 * δ 1 + y 2 * δ 2 ≤ l1 (fun e => δ e - d0 α e) := by
  obtain ⟨h01, h12⟩ := hker
  have htele : y 0 * d0 α 0 + y 1 * d0 α 1 + y 2 * d0 α 2 = 0 := by
    dsimp [d0]; grind
  have key : ∀ a b : Rat, Rat.abs a ≤ 1 → a * b ≤ Rat.abs b := by
    intro a b h
    have ha1 : a ≤ 1 := by
      by_cases ha : 0 ≤ a
      · rw [Rat.abs_of_nonneg ha] at h; exact h
      · have h0 : a ≤ 0 := by grind
        exact Rat.le_trans h0 (by decide)
    have ha2 : -a ≤ 1 := by
      by_cases ha : 0 ≤ a
      · exact Rat.le_trans (by grind : -a ≤ 0) (by decide)
      · have ha' : a ≤ 0 := by grind
        rw [Rat.abs_of_nonpos ha'] at h; exact h
    by_cases hb : 0 ≤ b
    · have hle := Rat.mul_le_mul_of_nonneg_right ha1 hb
      rw [Rat.abs_of_nonneg hb]; grind
    · have hb' : b ≤ 0 := by grind
      have h2 := Rat.mul_le_mul_of_nonneg_right ha2 (show (0 : Rat) ≤ -b by grind)
      rw [Rat.abs_of_nonpos hb']; grind
  dsimp [l1, d0] at *
  have k0 := key (y 0) (δ 0 - (α 1 - α 0)) hy.1
  have k1 := key (y 1) (δ 1 - (α 2 - α 1)) hy.2.1
  have k2 := key (y 2) (δ 2 - (α 0 - α 2)) hy.2.2
  grind

/-- No manufactured stickiness: for exact `δ` every dual bound is `0`. -/
theorem dual_bound_zero_on_exact (α : C0) (y : C1)
    (hker : y 0 = y 1 ∧ y 1 = y 2) :
    y 0 * d0 α 0 + y 1 * d0 α 1 + y 2 * d0 α 2 = 0 := by
  obtain ⟨h01, h12⟩ := hker
  dsimp [d0]; grind

/-- Concrete stickiness witness: `δ = (1,1,1)`, `y = (1/3,1/3,1/3)`
certifies repair cost `≥ 1 > 0`.  Finite statement only. -/
theorem triangle_stickiness_witness (α : C0) :
    (1 : Rat) ≤ l1 (fun e => (1 : Rat) - d0 α e) := by
  have h := dual_witness_bound (fun _ => 1) (fun _ => 1 / 3) α
    ⟨rfl, rfl⟩ ⟨by rw [Rat.abs_of_nonneg (by grind)]; grind, by rw [Rat.abs_of_nonneg (by grind)]; grind, by rw [Rat.abs_of_nonneg (by grind)]; grind⟩
  grind

/-! ### Exact triangle repair cost: `min_α ‖δ - d0 α‖₁ = |δ 0 + δ 1 + δ 2|`

Over `Rat`, constructively, with no infimum/minimum operator invoked:
the identity is the conjunction of a universal lower bound (every `α`)
and an explicit attaining potential.  The lower bound is the sharp dual
certificate `y = ±(1,1,1) ∈ ker (d0)ᵀ`, `‖y‖∞ = 1` (sign chosen by the
sign of the holonomy), via `dual_witness_bound`; this sharpens the
`y = (1/3,1/3,1/3)` witness above, which certifies only `≥ 1` for
`δ = (1,1,1)`.  Attainment concentrates the whole residual on edge `0`:
`δ - d0 α = (δ 0 + δ 1 + δ 2, 0, 0)` on the triangle coordinates. -/

/-- Universal lower bound: `|holonomy δ| ≤ ‖δ - d0 α‖₁` for every `α`. -/
theorem repair_cost_lower_bound (δ : C1) (α : C0) :
    Rat.abs (holonomy δ) ≤ l1 (fun e => δ e - d0 α e) := by
  have hpos := dual_witness_bound δ (fun _ => 1) α ⟨rfl, rfl⟩
    ⟨by decide, by decide, by decide⟩
  have hneg := dual_witness_bound δ (fun _ => -1) α ⟨rfl, rfl⟩
    ⟨by decide, by decide, by decide⟩
  dsimp [holonomy] at *
  by_cases h : 0 ≤ δ 0 + δ 1 + δ 2
  · rw [Rat.abs_of_nonneg h]; grind
  · have h' : δ 0 + δ 1 + δ 2 ≤ 0 := by grind
    rw [Rat.abs_of_nonpos h']; grind

/-- Attainment: the explicit potential `α = (0, -(δ 1 + δ 2), -δ 2)`
leaves residual `(holonomy δ, 0, 0)`, so the bound is achieved. -/
theorem repair_cost_attained (δ : C1) :
    ∃ α : C0, l1 (fun e => δ e - d0 α e) = Rat.abs (holonomy δ) := by
  refine ⟨fun v => if v = 0 then 0 else if v = 1 then -(δ 1 + δ 2) else -δ 2, ?_⟩
  dsimp [l1, holonomy, d0]
  grind

/-- Exact repair-cost identity, as lower-bound-plus-attainment:
`min_α ‖δ - d0 α‖₁ = |δ 0 + δ 1 + δ 2|` over `Rat`. -/
theorem triangle_repair_cost_exact (δ : C1) :
    (∀ α : C0, Rat.abs (holonomy δ) ≤ l1 (fun e => δ e - d0 α e)) ∧
    ∃ α : C0, l1 (fun e => δ e - d0 α e) = Rat.abs (holonomy δ) :=
  ⟨fun α => repair_cost_lower_bound δ α, repair_cost_attained δ⟩

/-- `δ = (1,1,1)`: primal cost `3` (attained at `α = 0`) equals the dual
certificate `y = (1,1,1)`, `y·δ = 3`, `‖y‖∞ = 1`.  Agrees with
`|1 + 1 + 1| = 3` from `triangle_repair_cost_exact`. -/
theorem triangle_ones_repair_cost_three :
    (∀ α : C0, (3 : Rat) ≤ l1 (fun e => (1 : Rat) - d0 α e)) ∧
    ∃ α : C0, l1 (fun e => (1 : Rat) - d0 α e) = 3 := by
  constructor
  · intro α
    have h := dual_witness_bound (fun _ => 1) (fun _ => 1) α ⟨rfl, rfl⟩
      ⟨by decide, by decide, by decide⟩
    grind
  · refine ⟨fun _ => 0, ?_⟩
    have h1 : Rat.abs (1 : Rat) = 1 := by decide
    dsimp [l1, d0]
    grind

/-! ### Quotient `C¹ / im d0`, curvature `C²`, and `ker d1 / im d0`

Three distinct objects on the triangle, not to be conflated:

* `C¹ / im d0`: edge data `δ : C1 = Fin 3 → Rat` modulo gauge
  shifts `δ ↦ δ + d0 α`.  Formalized as `Quotient gaugeSetoid`.
  (Previously `δ : Nat → Rat` with only coordinates `0, 1, 2`
  inspected; the uninspected coordinates made the quotient a
  quotient of a strictly larger type than `C¹` — see the legacy
  regression at the end of this module.)
* Curvature `C² ≅ Rat` (single face): the map `d1` is the existing
  `holonomy` (no alias is introduced); `curvatureBar` is the induced
  map `d1̄ : C¹ / im d0 → C²`, well-defined by representative
  independence (`holonomy_eq_of_gaugeEquiv`, resting on `d1_d0_zero`
  via `holonomy_gauge_invariant`).
* `ker d1 / im d0`: flat classes.  This quotient is trivial on the
  triangle (`isFlat_iff_gaugeEquiv_zero`: flat iff the zero class),
  while `C¹ / im d0` itself is not zero — `curvatureBar` is a bijection
  onto `Rat` (`curvatureBar_bijective`). -/

/-- Gauge equivalence on the triangle: `δ'` differs from `δ` by a
coboundary `d0 α`, as a full equality on `Fin 3`. -/
def GaugeEquiv (δ δ' : C1) : Prop :=
  ∃ α : C0, δ' = fun e => δ e + d0 α e

theorem gaugeEquiv_refl (δ : C1) : GaugeEquiv δ δ := by
  refine ⟨fun _ => 0, ?_⟩
  funext e
  rcases fin3_cases e with rfl | rfl | rfl <;> dsimp [d0] <;> grind

theorem gaugeEquiv_symm {δ δ' : C1} (h : GaugeEquiv δ δ') :
    GaugeEquiv δ' δ := by
  obtain ⟨α, hα⟩ := h
  refine ⟨fun v => -α v, ?_⟩
  funext e
  have h' := congrFun hα e
  rcases fin3_cases e with rfl | rfl | rfl <;> dsimp [d0] at * <;> grind

theorem gaugeEquiv_trans {δ δ' δ'' : C1}
    (h : GaugeEquiv δ δ') (h' : GaugeEquiv δ' δ'') : GaugeEquiv δ δ'' := by
  obtain ⟨α, hα⟩ := h
  obtain ⟨β, hβ⟩ := h'
  refine ⟨fun v => α v + β v, ?_⟩
  funext e
  have h1 := congrFun hα e
  have h2 := congrFun hβ e
  rcases fin3_cases e with rfl | rfl | rfl <;> dsimp [d0] at * <;> grind

/-- The gauge setoid presenting `C¹ / im d0`.  A plain `def`, not an
instance, so no `Setoid C1` is imposed on downstream modules. -/
def gaugeSetoid : Setoid C1 where
  r := GaugeEquiv
  iseqv := ⟨gaugeEquiv_refl, gaugeEquiv_symm, gaugeEquiv_trans⟩

/-- Representative independence of curvature: gauge-equivalent edge data
have equal holonomy.  (Pointwise-everywhere form: `holonomy_gauge_invariant`.) -/
theorem holonomy_eq_of_gaugeEquiv {δ δ' : C1} (h : GaugeEquiv δ δ') :
    holonomy δ' = holonomy δ := by
  obtain ⟨α, hα⟩ := h
  have h0 := congrFun hα 0
  have h1 := congrFun hα 1
  have h2 := congrFun hα 2
  dsimp [holonomy, d0] at *
  grind

/-- The induced curvature map `d1̄ : C¹ / im d0 → C² = Rat`. -/
def curvatureBar : Quotient gaugeSetoid → Rat :=
  Quotient.lift holonomy
    (fun _ _ h => (holonomy_eq_of_gaugeEquiv h).symm)

theorem curvatureBar_mk (δ : C1) :
    curvatureBar (Quotient.mk gaugeSetoid δ) = holonomy δ := rfl

/-- Flat edge data: `δ ∈ ker d1`. -/
def IsFlat (δ : C1) : Prop := holonomy δ = 0

/-- Flatness is a property of the gauge class, not the representative. -/
theorem isFlat_iff_of_gaugeEquiv {δ δ' : C1} (h : GaugeEquiv δ δ') :
    IsFlat δ ↔ IsFlat δ' := by
  dsimp [IsFlat]
  rw [holonomy_eq_of_gaugeEquiv h]

/-- On the triangle, `ker d1 = im d0`: flat iff exact, with full
equality on `Fin 3`.  Forward is `zero_holonomy_exact`. -/
theorem isFlat_iff_exact (δ : C1) :
    IsFlat δ ↔ ∃ α : C0, δ = d0 α := by
  constructor
  · intro h; exact zero_holonomy_exact δ h
  · rintro ⟨α, hα⟩
    rw [hα]; exact d1_d0_zero α

/-- `ker d1 / im d0 = 0` on the triangle: a flat class is the zero class. -/
theorem isFlat_iff_gaugeEquiv_zero (δ : C1) :
    IsFlat δ ↔ GaugeEquiv δ (fun _ => 0) := by
  constructor
  · intro h
    obtain ⟨α, hα⟩ := (isFlat_iff_exact δ).mp h
    refine ⟨fun v => -α v, ?_⟩
    funext e
    have h' := congrFun hα e
    rcases fin3_cases e with rfl | rfl | rfl <;> dsimp [d0] at * <;> grind
  · intro h
    have h' := holonomy_eq_of_gaugeEquiv h
    dsimp [IsFlat, holonomy] at *
    grind

/-- Equal curvature implies gauge equivalence (the difference is flat,
hence exact): curvature separates gauge classes. -/
theorem gaugeEquiv_of_holonomy_eq {δ δ' : C1}
    (h : holonomy δ' = holonomy δ) : GaugeEquiv δ δ' := by
  have hflat : holonomy (fun e => δ' e - δ e) = 0 := by
    dsimp [holonomy] at *; grind
  obtain ⟨α, hα⟩ := zero_holonomy_exact _ hflat
  refine ⟨α, ?_⟩
  funext e
  have h' := congrFun hα e
  grind

/-- `d1̄` is injective: `C¹ / im d0` is no larger than `C²`. -/
theorem curvatureBar_injective : Function.Injective curvatureBar := by
  intro q q' h
  obtain ⟨δ, rfl⟩ := Quotient.exists_rep q
  obtain ⟨δ', rfl⟩ := Quotient.exists_rep q'
  rw [curvatureBar_mk, curvatureBar_mk] at h
  exact Quotient.sound (gaugeEquiv_of_holonomy_eq h.symm)

/-- `d1̄` is surjective: every curvature value `c` occurs, e.g. at
`δ = (c, 0, 0)`. -/
theorem curvatureBar_surjective : Function.Surjective curvatureBar := by
  intro c
  exact ⟨Quotient.mk gaugeSetoid (fun e => if e = 0 then c else 0), by
    rw [curvatureBar_mk]; dsimp [holonomy]; grind⟩

/-- `C¹ / im d0 ≅ C² = Rat` via induced curvature — in particular the
quotient is not trivial; only `ker d1 / im d0` vanishes (above). -/
theorem curvatureBar_bijective :
    Function.Injective curvatureBar ∧ Function.Surjective curvatureBar :=
  ⟨curvatureBar_injective, curvatureBar_surjective⟩

/-- The exact repair cost `|holonomy δ|` depends only on the gauge class. -/
theorem repair_cost_gauge_invariant {δ δ' : C1}
    (h : GaugeEquiv δ δ') :
    Rat.abs (holonomy δ') = Rat.abs (holonomy δ) := by
  rw [holonomy_eq_of_gaugeEquiv h]

/-- Kernel of the descended curvature on the filled triangle is exactly
`H¹ = ker d1 / im d0`, and it is trivial: `curvatureBar q = 0` iff `q`
is the zero class.  (Exact ⇒ flat is `exact_holonomy_zero` /
`isFlat_iff_exact` above; on this filled complex flat ⇒ exact too.) -/
theorem curvatureBar_eq_zero_iff (q : Quotient gaugeSetoid) :
    curvatureBar q = 0 ↔ q = Quotient.mk gaugeSetoid (fun _ => 0) := by
  obtain ⟨δ, rfl⟩ := Quotient.exists_rep q
  rw [curvatureBar_mk]
  constructor
  · intro h
    exact Quotient.sound ((isFlat_iff_gaugeEquiv_zero δ).mp h)
  · intro h
    have h' : GaugeEquiv δ (fun _ => 0) := Quotient.exact h
    exact (isFlat_iff_gaugeEquiv_zero δ).mpr h'

/-! ### Negative control: the unfilled 4-edge cycle

Vertices `0,1,2,3`, edges `01,12,23,30`, and **no 2-cell attached**.
Hence `C² = 0`, the curvature map `d1` is the zero map, and every
1-cochain is flat (`ker d1 = C¹`) — flatness is vacuous here, not a
statement about a face.  The descended map
`d1̄ : C¹ / im d0 → C²` is therefore zero, so its kernel is the whole
quotient `H¹ = ker d1 / im d0 = C¹ / im d0`, which is nontrivial:
`δ = (1,0,0,0)` is flat but not exact, since every exact cochain has
cycle sum `0` while `δ` has cycle sum `1`.  This is the control the
filled triangle cannot supply (there flat ⇒ exact).  Attaching a
2-cell filling the cycle would change `d1` to the cycle sum and `δ`
would cease to be flat; that filled statement is not asserted here.

Ownership fence: the general hollow/filled `H¹` owner in this estate
is `GR002.SimplicialComplex` (`ring3_h1_nontrivial`,
`tri3_h1_trivial`, ledger P07) and general cochain theory is
`GR002.SimplicialComplex` (`delta_sq`, `class_eq_iff`).  The rational
coordinate instance below sits beside that owner for the
quotient/curvature-descent statement; it imports none of it, moves no
declaration, and is not a parallel general framework. -/

/-- Coboundary on the unfilled 4-edge cycle `01, 12, 23, 30`, on
`Fin 4` carriers (same repair as the triangle: no spurious
coordinates `≥ 4`, and the final branch is edge `3` only). -/
def d0Cycle (α : C0Cycle) : C1Cycle := fun e =>
  if e = 0 then α 1 - α 0
  else if e = 1 then α 2 - α 1
  else if e = 2 then α 3 - α 2
  else α 0 - α 3

/-- Sum around the 4-cycle: the obstruction to exactness (not a
curvature — there is no 2-cell for it to be the curvature of). -/
def cycleSum (δ : C1Cycle) : Rat := δ 0 + δ 1 + δ 2 + δ 3

/-- Exact cycle data has zero cycle sum. -/
theorem d0Cycle_cycleSum_zero (α : C0Cycle) : cycleSum (d0Cycle α) = 0 := by
  dsimp [cycleSum, d0Cycle]
  grind

/-- Gauge equivalence on the cycle, as a full equality on `Fin 4`. -/
def GaugeEquivCycle (δ δ' : C1Cycle) : Prop :=
  ∃ α : C0Cycle, δ' = fun e => δ e + d0Cycle α e

theorem gaugeEquivCycle_refl (δ : C1Cycle) : GaugeEquivCycle δ δ := by
  refine ⟨fun _ => 0, ?_⟩
  funext e
  rcases fin4_cases e with rfl | rfl | rfl | rfl <;> dsimp [d0Cycle] <;> grind

theorem gaugeEquivCycle_symm {δ δ' : C1Cycle} (h : GaugeEquivCycle δ δ') :
    GaugeEquivCycle δ' δ := by
  obtain ⟨α, hα⟩ := h
  refine ⟨fun v => -α v, ?_⟩
  funext e
  have h' := congrFun hα e
  rcases fin4_cases e with rfl | rfl | rfl | rfl <;> dsimp [d0Cycle] at * <;> grind

theorem gaugeEquivCycle_trans {δ δ' δ'' : C1Cycle}
    (h : GaugeEquivCycle δ δ') (h' : GaugeEquivCycle δ' δ'') :
    GaugeEquivCycle δ δ'' := by
  obtain ⟨α, hα⟩ := h
  obtain ⟨β, hβ⟩ := h'
  refine ⟨fun v => α v + β v, ?_⟩
  funext e
  have h1 := congrFun hα e
  have h2 := congrFun hβ e
  rcases fin4_cases e with rfl | rfl | rfl | rfl <;> dsimp [d0Cycle] at * <;> grind

/-- The cycle gauge setoid presenting `C¹ / im d0` for the unfilled
cycle.  A plain `def`, not an instance, as with `gaugeSetoid`. -/
def gaugeSetoidCycle : Setoid C1Cycle where
  r := GaugeEquivCycle
  iseqv := ⟨gaugeEquivCycle_refl, gaugeEquivCycle_symm, gaugeEquivCycle_trans⟩

/-- The cycle sum is a property of the gauge class: it descends to
`C¹ / im d0` (this is what makes it an `H¹` obstruction). -/
theorem cycleSum_eq_of_gaugeEquivCycle {δ δ' : C1Cycle}
    (h : GaugeEquivCycle δ δ') : cycleSum δ' = cycleSum δ := by
  obtain ⟨α, hα⟩ := h
  have h0 := congrFun hα 0
  have h1 := congrFun hα 1
  have h2 := congrFun hα 2
  have h3 := congrFun hα 3
  dsimp [cycleSum, d0Cycle] at *
  grind

/-- Curvature on the unfilled cycle: `C² = 0` (no 2-cell), so `d1`
is the zero map, represented by the constant `0 : Rat`. -/
def curvatureCycle (_δ : C1Cycle) : Rat := 0

/-- Flat cycle data: `δ ∈ ker d1`, vacuous when `C² = 0`. -/
def IsFlatCycle (δ : C1Cycle) : Prop := curvatureCycle δ = 0

/-- The descended curvature `d1̄ : C¹ / im d0 → C²` on the unfilled
cycle.  Well-defined (representative-independent) because `d1` is
zero; contrast the filled triangle, where well-definedness rests on
`d1_d0_zero`. -/
def curvatureBarCycle : Quotient gaugeSetoidCycle → Rat :=
  Quotient.lift curvatureCycle (fun _ _ _ => rfl)

theorem curvatureBarCycle_mk (δ : C1Cycle) :
    curvatureBarCycle (Quotient.mk gaugeSetoidCycle δ) = curvatureCycle δ := rfl

/-- Kernel of the descended curvature on the unfilled cycle is the
whole quotient: `ker d1̄ = C¹ / im d0 = H¹` (since `ker d1 = C¹`). -/
theorem curvatureBarCycle_eq_zero (q : Quotient gaugeSetoidCycle) :
    curvatureBarCycle q = 0 := by
  obtain ⟨δ, rfl⟩ := Quotient.exists_rep q
  rfl

/-- Exact ⇒ flat on the unfilled cycle (as on any complex with
`d1 ∘ d0 = 0`; here `d1` is zero outright). -/
theorem exact_isFlatCycle {δ : C1Cycle}
    (_h : ∃ α : C0Cycle, δ = d0Cycle α) :
    IsFlatCycle δ := rfl

/-- The negative-control witness `δ = (1, 0, 0, 0)`. -/
def cycleWitness : C1Cycle := fun e => if e = 0 then 1 else 0

theorem cycleWitness_flat : IsFlatCycle cycleWitness := rfl

/-- `δ = (1,0,0,0)` is not exact: exact data has cycle sum `0`
(`d0Cycle_cycleSum_zero`), the witness has cycle sum `1`. -/
theorem cycleWitness_not_exact :
    ¬ ∃ α : C0Cycle, cycleWitness = d0Cycle α := by
  rintro ⟨α, hα⟩
  have h0 := congrFun hα 0
  have h1 := congrFun hα 1
  have h2 := congrFun hα 2
  have h3 := congrFun hα 3
  dsimp [cycleWitness, d0Cycle] at *
  grind

/-- The witness class is nonzero in `C¹ / im d0`: `H¹` of the unfilled
cycle is nontrivial, and this nonzero class lies in `ker d1̄`
(`curvatureBarCycle_eq_zero`). -/
theorem cycleWitness_class_ne_zero :
    Quotient.mk gaugeSetoidCycle cycleWitness ≠
      Quotient.mk gaugeSetoidCycle (fun _ => 0) := by
  intro h
  have h' : GaugeEquivCycle cycleWitness (fun _ => 0) := Quotient.exact h
  have hsum := cycleSum_eq_of_gaugeEquivCycle h'
  dsimp [cycleSum, cycleWitness] at hsum
  grind

/-- Flat does **not** imply exact in general: on the unfilled 4-edge
cycle, `δ = (1,0,0,0)` is flat (`C² = 0`) and not exact.  Exact ⇒
flat holds (`exact_isFlatCycle`); the converse needs the filling
2-cell, as on the triangle (`isFlat_iff_exact`). -/
theorem flat_not_exact_unfilled_cycle :
    IsFlatCycle cycleWitness ∧
    ¬ ∃ α : C0Cycle, cycleWitness = d0Cycle α :=
  ⟨cycleWitness_flat, cycleWitness_not_exact⟩

/-! ### Exact sequence `0 → H¹ → C¹/im(d0) → im(d1) → 0`

Pointed-set exactness for a descended curvature map
`dbar : C¹/im(d0) → C²`, where `H¹` is presented as `ker dbar`
(flat classes: `ker d1 / im d0`, since `dbar` is `d1` descended
along the quotient, well-defined exactly because `d1 ∘ d0 = 0`).
Exactness here is: the inclusion `H¹ ↪ C¹/im(d0)` is injective,
its image is `ker dbar`, the corestriction `C¹/im(d0) → im(dbar)`
is surjective, and the composite `H¹ → im(dbar)` is the zero
element.  No group structure on `C¹/im(d0)` is defined in GR090,
so this is **not** exactness in abelian groups and does not
replace the group-valued owners `GR002.SimplicialComplex.H1`
(`Int`, closed cochains modulo exact) or
`WitnessedDifference.GraphTallyCohomology.H1Class` (`Int`, graph
`C¹/im(d0)`, no `d1`); it is the kernel presentation that relates
the two GR090 instances below.  The five notions separated:
gauge (`GaugeEquiv`, quotient), exact (`δ = d0 α`, the zero class), closed/flat (`IsFlat`, `d1 δ = 0`),
curvature (`dbar q ≠ 0`, outside `H¹`), and global (`H¹ ≠ 0`,
only on the unfilled cycle). -/

/-- `H¹` as flat classes: the kernel of descended curvature. -/
def FlatClass {Q : Type} (dbar : Q → Rat) : Type := {q : Q // dbar q = 0}

/-- Inclusion `H¹ ↪ C¹/im(d0)`. -/
def flatClassIncl {Q : Type} (dbar : Q → Rat) : FlatClass dbar → Q :=
  Subtype.val

/-- `im(d1)`, as the image of descended curvature in `C² = Rat`. -/
def CurvatureImage {Q : Type} (dbar : Q → Rat) : Type :=
  {c : Rat // ∃ q : Q, dbar q = c}

/-- Corestriction `C¹/im(d0) → im(d1)`. -/
def curvatureToImage {Q : Type} (dbar : Q → Rat) (q : Q) :
    CurvatureImage dbar :=
  ⟨dbar q, q, rfl⟩

/-- Pointed-set exactness of `0 → H¹ → C¹/im(d0) → im(d1) → 0`
for any descended curvature `dbar` with a chosen zero class
`q0` (`dbar q0 = 0`; in both instances `q0` is the zero class,
which is where `d1 ∘ d0 = 0` enters). -/
theorem exact_sequence_pointed {Q : Type} (dbar : Q → Rat)
    (q0 : Q) (h0 : dbar q0 = 0) :
    Function.Injective (flatClassIncl dbar) ∧
    (∀ q : Q, dbar q = 0 ↔
      ∃ h : FlatClass dbar, flatClassIncl dbar h = q) ∧
    Function.Surjective (curvatureToImage dbar) ∧
    (∀ h : FlatClass dbar,
      curvatureToImage dbar (flatClassIncl dbar h) = ⟨0, q0, h0⟩) := by
  refine ⟨fun a b h => Subtype.ext h, fun q => ⟨fun hq => ⟨⟨q, hq⟩, rfl⟩,
    fun ⟨h, hh⟩ => hh ▸ h.2⟩, fun ⟨c, q, hq⟩ => ⟨q, Subtype.ext hq⟩,
    fun h => Subtype.ext h.2⟩

/-- Filled triangle instance: `d1 ∘ d0 = 0` (`d1_d0_zero`), the
sequence is exact, `H¹` is trivial (every flat class is the zero
class: closed = exact), and `im(d1) = Rat` (`curvatureBar`
surjective, indeed bijective): curvature separates all gauge
classes and there is no global class. -/
theorem triangle_exact_sequence :
    (∀ α : C0, holonomy (d0 α) = 0) ∧
    Function.Injective (flatClassIncl curvatureBar) ∧
    (∀ q : Quotient gaugeSetoid, curvatureBar q = 0 ↔
      ∃ h : FlatClass curvatureBar, flatClassIncl curvatureBar h = q) ∧
    Function.Surjective (curvatureToImage curvatureBar) ∧
    (∀ h : FlatClass curvatureBar,
      flatClassIncl curvatureBar h =
        Quotient.mk gaugeSetoid (fun _ => 0)) ∧
    Function.Surjective curvatureBar := by
  obtain ⟨hinj, hker, hsurj, -⟩ := exact_sequence_pointed curvatureBar
    (Quotient.mk gaugeSetoid (fun _ => 0)) (by
      rw [curvatureBar_mk]; dsimp [holonomy]; grind)
  exact ⟨d1_d0_zero, hinj, hker, hsurj,
    fun h => (curvatureBar_eq_zero_iff h.1).mp h.2,
    curvatureBar_surjective⟩

/-- Unfilled-cycle instance, retained as the negative control:
the sequence is exact, but now `dbar = 0` (no 2-cell, so
`im(d1) = {0}` and closed is vacuous) while `H¹` is nontrivial —
the witness class is flat, not exact, and nonzero in
`C¹/im(d0)`.  Its detector `cycleSum` descends to the quotient
(`cycleSum_eq_of_gaugeEquivCycle`) but is an exactness
obstruction, not a curvature. -/
theorem cycle_exact_sequence :
    Function.Injective (flatClassIncl curvatureBarCycle) ∧
    (∀ q : Quotient gaugeSetoidCycle, curvatureBarCycle q = 0 ↔
      ∃ h : FlatClass curvatureBarCycle,
        flatClassIncl curvatureBarCycle h = q) ∧
    Function.Surjective (curvatureToImage curvatureBarCycle) ∧
    (∀ q : Quotient gaugeSetoidCycle, curvatureBarCycle q = 0) ∧
    (∃ h : FlatClass curvatureBarCycle,
      flatClassIncl curvatureBarCycle h ≠
        Quotient.mk gaugeSetoidCycle (fun _ => 0)) ∧
    ¬ ∃ α : C0Cycle, cycleWitness = d0Cycle α := by
  obtain ⟨hinj, hker, hsurj, -⟩ := exact_sequence_pointed curvatureBarCycle
    (Quotient.mk gaugeSetoidCycle (fun _ => 0)) (curvatureBarCycle_eq_zero _)
  exact ⟨hinj, hker, hsurj, curvatureBarCycle_eq_zero,
    ⟨⟨Quotient.mk gaugeSetoidCycle cycleWitness,
      curvatureBarCycle_eq_zero _⟩, cycleWitness_class_ne_zero⟩,
    cycleWitness_not_exact⟩

/-! ### Legacy-encoding regression: `Nat → Rat` is NOT `Fin 3 → Rat`

Adversarial control for the carrier repair above.  The definitions in
this section reproduce the pre-repair encoding verbatim (pattern-match
`0, 1, _`, holonomy = sum of coordinates `0, 1, 2`) and are used by
no other declaration in this module.  They exist to prove, in Lean,
that the old encoding was not equivalent to 3-edge cochains:
unrestricted `Nat → Rat` has spurious coordinates `≥ 3`, the old
`d0` aliases every coordinate `≥ 2` to edge `2`, and exactness
statements restricted to `[0, 1, 2]` therefore did not describe
equality of cochains. -/

/-- LEGACY (pre-repair) coboundary on unrestricted `Nat → Rat`:
every coordinate `≥ 2` is aliased to `α 0 - α 2`. -/
def legacyD0 (α : Nat → Rat) : Nat → Rat
  | 0 => α 1 - α 0
  | 1 => α 2 - α 1
  | _ => α 0 - α 2

/-- LEGACY (pre-repair) holonomy: sum of the first three coordinates. -/
def legacyHolonomy (δ : Nat → Rat) : Rat := δ 0 + δ 1 + δ 2

/-- Spurious-coordinate witness: `δ 3 = 1`, `δ n = 0` elsewhere. -/
def legacyWitness : Nat → Rat := fun n => if n = 3 then 1 else 0

/-- The legacy encoding fails flat ⇒ exact as function equality:
`legacyWitness` has legacy holonomy `0` yet `legacyWitness ≠
legacyD0 α` for every `α`, because `legacyD0 α 2 = legacyD0 α 3`
(the aliasing) while `legacyWitness 2 = 0 ≠ 1 = legacyWitness 3`.
On the repaired `Fin 3` carrier there is no coordinate `3`, and
`isFlat_iff_exact` is a full equality. -/
theorem legacy_holonomy_zero_not_exact :
    legacyHolonomy legacyWitness = 0 ∧
    ¬ ∃ α : Nat → Rat, legacyWitness = legacyD0 α := by
  constructor
  · dsimp [legacyHolonomy, legacyWitness]; grind
  · rintro ⟨α, h⟩
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    dsimp [legacyWitness, legacyD0] at h2 h3
    grind

/-- Restriction `Nat → Rat → Fin 3 → Rat` is not injective
(`legacyWitness` and `0` restrict to the same triangle cochain), so
exactness on `Fin 3` does not lift to equality on `Nat → Rat`:
the two carriers are not equivalent presentations of `C¹`. -/
theorem legacy_restriction_not_injective :
    ¬ Function.Injective
      (fun δ : Nat → Rat => fun e : Fin 3 => δ e.val) := by
  intro hinj
  have h := hinj (a₁ := legacyWitness) (a₂ := fun _ => 0) (by
    funext e
    rcases fin3_cases e with rfl | rfl | rfl <;> rfl)
  have h3 := congrFun h 3
  dsimp [legacyWitness] at h3
  grind

end GR090.CochainHolonomy
