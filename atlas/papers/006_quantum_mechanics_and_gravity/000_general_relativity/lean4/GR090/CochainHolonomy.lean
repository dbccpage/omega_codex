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
-/

namespace GR090.CochainHolonomy

/-- Coboundary on the oriented triangle with edges `01, 12, 20`. -/
def d0 (α : Nat → Rat) : Nat → Rat
  | 0 => α 1 - α 0
  | 1 => α 2 - α 1
  | _ => α 0 - α 2

/-- Additive curvature / cycle holonomy on the triangle. -/
def holonomy (δ : Nat → Rat) : Rat := δ 0 + δ 1 + δ 2

theorem d1_d0_zero (α : Nat → Rat) : holonomy (d0 α) = 0 := by
  dsimp [holonomy, d0]
  grind

theorem holonomy_gauge_invariant (δ α : Nat → Rat) :
    holonomy (fun e => δ e + d0 α e) = holonomy δ := by
  dsimp [holonomy, d0]
  grind

/-- Exact data has zero holonomy; nonzero holonomy obstructs exactness. -/
theorem exact_holonomy_zero (δ α : Nat → Rat) (h : δ = d0 α) :
    holonomy δ = 0 := by
  rw [h]; exact d1_d0_zero α

/-- Converse on the triangle: zero holonomy gives explicit potentials. -/
theorem zero_holonomy_exact (δ : Nat → Rat) (h : holonomy δ = 0) :
    ∃ α : Nat → Rat, ∀ e ∈ [0, 1, 2], δ e = d0 α e := by
  refine ⟨fun v => if v = 0 then 0 else if v = 1 then δ 0 else δ 0 + δ 1, ?_⟩
  intro e he
  dsimp [holonomy] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> dsimp [d0] <;> grind

/-! ### Exact L1 dual witness (triangle instance, general mechanism) -/

def l1 (δ : Nat → Rat) : Rat := Rat.abs (δ 0) + Rat.abs (δ 1) + Rat.abs (δ 2)

/-- `y` in `ker (d0)ᵀ` on the triangle iff `y 0 = y 1 = y 2`
(each vertex balance is a difference of two coordinates). -/
theorem ker_d0T_triangle (y : Nat → Rat)
    (h0 : y 2 - y 0 = 0) (h1 : y 0 - y 1 = 0) : y 0 = y 1 ∧ y 1 = y 2 := by
  constructor <;> grind

/-- Certified lower bound: if `y ∈ ker (d0)ᵀ` and `|y e| ≤ 1`, then
`y·δ ≤ ‖δ - d0 α‖₁` for every gauge repair `α`.  Proof: `y·d0 α = 0`
by telescoping, then `|y·r| ≤ ‖r‖₁` coordinatewise. -/
theorem dual_witness_bound (δ y α : Nat → Rat)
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
theorem dual_bound_zero_on_exact (α y : Nat → Rat)
    (hker : y 0 = y 1 ∧ y 1 = y 2) :
    y 0 * d0 α 0 + y 1 * d0 α 1 + y 2 * d0 α 2 = 0 := by
  obtain ⟨h01, h12⟩ := hker
  dsimp [d0]; grind

/-- Concrete stickiness witness: `δ = (1,1,1)`, `y = (1/3,1/3,1/3)`
certifies repair cost `≥ 1 > 0`.  Finite statement only. -/
theorem triangle_stickiness_witness (α : Nat → Rat) :
    (1 : Rat) ≤ l1 (fun e => (1 : Rat) - d0 α e) := by
  have h := dual_witness_bound (fun _ => 1) (fun _ => 1 / 3) α
    ⟨rfl, rfl⟩ ⟨by rw [Rat.abs_of_nonneg (by grind)]; grind, by rw [Rat.abs_of_nonneg (by grind)]; grind, by rw [Rat.abs_of_nonneg (by grind)]; grind⟩
  grind

end GR090.CochainHolonomy
