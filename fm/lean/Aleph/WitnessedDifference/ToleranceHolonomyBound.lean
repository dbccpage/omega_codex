/-!
# Tolerance-sum holonomy bound, its sharpness, and a locally green, globally red witness

Source: LGGR (github.com/dbccpage/local_green_global_red_lggr) at revision
`0b026fac77076df047bcc77f2dfd6533d9e91f11`, file
`papers/090_representation_abundance_is_not_physical_authority/lean4/Representation.lean`
(`cycle_defect_bound`, `sharp_cycle_attains`, `false_green_holonomy`, `false_green_local`),
the paper text of the same folder (Theorem 3.2) and
`code/tests/test_representation_abundance.py` (`test_false_green_cycle_obstruction`,
`test_false_green_witness_and_cycle_defect_bound`: hexagon, drift 1/10 on each of six
edges, tolerance 1/5, holonomy 3/5). The PFP folder
`papers/non_pfp/015_representation_abundance_is_not_physical_authority` at
`8050c66900899771766f33e8f5fdd200b7dd9120` carries the same Lean file; a `diff` of the two
`Representation.lean` files is empty. This module is a Lean 4.33 core-only reconstruction,
not a copy: the carrier is a record with a `Bool` orientation, the proofs are new.

Layer: structural obstruction (edgewise tests against tolerances cannot see holonomy),
with the bound and its sharpness as the quantitative companions. It is not a statement
about any physical system, any detector or any institution, and it is not an operational
specification or a performed witnessing.

Content. `holonomy_bound` states that if every edge of an arbitrary edge list is green
(`natAbs eps <= tau`) then `natAbs H <= sum tau`, where `H` is the sum of
`sign * eps`. `sharp_field_green` and `sharp_field_attains` state that for arbitrary
signs and tolerances the field `eps := sign * tau` is green on every edge and attains
`natAbs H = sum tau`. `local_green_global_red` states, in one statement, that for
`k >= 1` edges, any `m` with `0 < m <= tau` on every edge, the field `eps := sign * m`
is green on every edge and has `natAbs H = k * m` and `H != 0`. `two_green_fields_differ`
states the reading: the zero field and this field live on the same signs and
tolerances, both are green on every edge, and their holonomies differ.

Comparison with Omega. `WdpBatch13.m1_int_paired_bound` bounds a paired sum by
`length * h` under one uniform bound `h` on every pair difference; the bound here has an
edgewise tolerance `tau_e` per edge, the right-hand side is `sum tau_e` (which equals
`k * h` when all `tau_e = h`), and the edges carry orientation signs. That module is
not imported.

Admissions, by name:
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* Int scaling of rational data: drifts and tolerances are integer multiples of a common
  denominator (the legacy fixture 1/10, 1/5, 3/5 becomes 1, 2, 6 by scaling by 10).
* Edge list as declared readout: a cycle is a list of edges; closure of the walk and
  edge-simplicity (no repeated edge) are NOT encoded and not checked.
* Sign set by construction: the orientation is a `Bool`, read as +1 or -1 by `sgn`.
* Tolerances are `Nat`; drifts are `Int`; green means `natAbs eps <= tau`.

Restated. The legacy `cycle_defect_bound` carries triples `(Int, Int, Nat)` with the sign
as an `Int` and a side condition `s = 1 or s = -1`; here the sign is a `Bool`. The
legacy `false_green_holonomy` only states `0 < k * eps` and `false_green_local` only
states `natAbs eps <= natAbs tau`; neither ties a field on a cycle to its holonomy, so
the false green witness was never one theorem. `local_green_global_red` is stated
fresh as that single theorem. The legacy `sharp_cycle_attains` uses sign +1 on every
edge only; `sharp_field_attains` takes arbitrary signs.

Left out: closure and simplicity of the walk; the rational (non-scaled) data of the
legacy test; the survivor-count and coboundary statements of the same legacy file
(other slices); any reading of the numbers as measurements.

Negative fixtures. Both hypotheses of `local_green_global_red` are needed:
`witness_needs_edge` (`k = 0`, holonomy 0) and `witness_needs_positive_m` (`m = 0`,
holonomy 0). Greenness is needed in `holonomy_bound`: `bound_fails_without_green`
(one edge out of tolerance, bound fails). `hexagon_values` decides the hexagon (six
edges, signs +1, drift 1, tolerance 2, all green, holonomy 6, `6 != 0`, `6 <= 12`).
The legacy negative control is `hexagon_zero_tolerance_no_witness`: with one tolerance
set to 0 no `m` with `0 < m <= tau` on every edge exists, and the drift-1 field is not
green at that edge. `mixed_sign_constant_field` and `mixed_sign_signed_field` show that
with alternating signs the constant drift has holonomy 0 while `eps := sign * m` has
`natAbs H = 4`.

No minimum is claimed. `holonomy_bound` and `sharp_field_attains` together say the bound
`sum tau` is attained, in terms of the tolerances alone; no least-upper-bound claim over
a wider comparison class is made.
-/

namespace WitnessedDifference.ToleranceHolonomyBound

/-- An oriented edge: orientation (`true` is +1, `false` is -1), drift, tolerance. -/
structure Edge where
  pos : Bool
  eps : Int
  tau : Nat

/-- The sign of an orientation, as an `Int`. -/
def sgn : Bool → Int
  | true => 1
  | false => -1

/-- Holonomy of an edge list: the sum of `sign * eps`. -/
def hol : List Edge → Int
  | [] => 0
  | e :: es => sgn e.pos * e.eps + hol es

/-- Sum of the tolerances. -/
def tauSum : List Edge → Nat
  | [] => 0
  | e :: es => e.tau + tauSum es

/-- An edge is locally green when its drift is within its tolerance. -/
def Green (e : Edge) : Prop := e.eps.natAbs ≤ e.tau

instance (e : Edge) : Decidable (Green e) :=
  inferInstanceAs (Decidable (e.eps.natAbs ≤ e.tau))

/-- Every edge of the list is green. -/
def AllGreen (es : List Edge) : Prop := ∀ e, e ∈ es → Green e

instance (es : List Edge) : Decidable (AllGreen es) :=
  inferInstanceAs (Decidable (∀ e, e ∈ es → Green e))

/-- Same signs and tolerances, drift `sign * m` on every edge. -/
def uniformField (m : Nat) (es : List Edge) : List Edge :=
  es.map (fun e => { e with eps := sgn e.pos * (m : Int) })

/-- Same signs and tolerances, drift `sign * tau` on every edge. -/
def sharpField (es : List Edge) : List Edge :=
  es.map (fun e => { e with eps := sgn e.pos * (e.tau : Int) })

/-- Same signs and tolerances, drift 0 on every edge. -/
def zeroField (es : List Edge) : List Edge :=
  es.map (fun e => { e with eps := 0 })

theorem natAbs_sgn_mul (b : Bool) (x : Int) : (sgn b * x).natAbs = x.natAbs := by
  cases b <;> simp [sgn]

theorem sgn_mul_self (b : Bool) (x : Int) : sgn b * (sgn b * x) = x := by
  cases b <;> simp [sgn]

theorem holonomy_bound (es : List Edge) (h : AllGreen es) :
    (hol es).natAbs ≤ tauSum es := by
  induction es with
  | nil => simp [hol, tauSum]
  | cons e es ih =>
    have he : Green e := h e (List.Mem.head es)
    have hes : (hol es).natAbs ≤ tauSum es :=
      ih (fun x hx => h x (List.Mem.tail e hx))
    have h1 : (sgn e.pos * e.eps).natAbs = e.eps.natAbs := natAbs_sgn_mul e.pos e.eps
    have h2 := Int.natAbs_add_le (sgn e.pos * e.eps) (hol es)
    have h3 : e.eps.natAbs ≤ e.tau := he
    simp only [hol, tauSum]
    omega

theorem hol_sharpField (es : List Edge) :
    hol (sharpField es) = (tauSum es : Int) := by
  induction es with
  | nil => simp [sharpField, hol, tauSum]
  | cons e es ih =>
    have ih' : hol (sharpField es) = (tauSum es : Int) := ih
    have h1 := sgn_mul_self e.pos (e.tau : Int)
    simp only [sharpField, List.map_cons, hol, tauSum] at ih' ⊢
    rw [h1, ih']
    omega

theorem sharp_field_green (es : List Edge) : AllGreen (sharpField es) := by
  intro x hx
  simp only [sharpField, List.mem_map] at hx
  obtain ⟨e, _, rfl⟩ := hx
  show (sgn e.pos * (e.tau : Int)).natAbs ≤ e.tau
  rw [natAbs_sgn_mul]
  simp

theorem sharp_field_attains (es : List Edge) :
    (hol (sharpField es)).natAbs = tauSum es := by
  rw [hol_sharpField]
  simp

theorem hol_uniformField (m : Nat) (es : List Edge) :
    hol (uniformField m es) = (es.length : Int) * (m : Int) := by
  induction es with
  | nil => simp [uniformField, hol]
  | cons e es ih =>
    have ih' : hol (uniformField m es) = (es.length : Int) * (m : Int) := ih
    have h1 := sgn_mul_self e.pos (m : Int)
    simp only [uniformField, List.map_cons, hol, List.length_cons] at ih' ⊢
    rw [h1, ih', Int.natCast_add, Int.add_mul]
    omega

theorem hol_zeroField (es : List Edge) : hol (zeroField es) = 0 := by
  induction es with
  | nil => simp [zeroField, hol]
  | cons e es ih =>
    have ih' : hol (zeroField es) = 0 := ih
    simp only [zeroField, List.map_cons, hol] at ih' ⊢
    rw [ih']
    simp

theorem zero_field_green (es : List Edge) : AllGreen (zeroField es) := by
  intro x hx
  simp only [zeroField, List.mem_map] at hx
  obtain ⟨e, _, rfl⟩ := hx
  show (0 : Int).natAbs ≤ e.tau
  simp

theorem local_green_global_red (es : List Edge) (m : Nat)
    (hk : 0 < es.length) (hm : 0 < m) (ht : ∀ e, e ∈ es → m ≤ e.tau) :
    AllGreen (uniformField m es) ∧
      (hol (uniformField m es)).natAbs = es.length * m ∧
      hol (uniformField m es) ≠ 0 := by
  have hh := hol_uniformField m es
  have hpos : 0 < es.length * m := Nat.mul_pos hk hm
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [uniformField, List.mem_map] at hx
    obtain ⟨e, he, rfl⟩ := hx
    show (sgn e.pos * (m : Int)).natAbs ≤ e.tau
    rw [natAbs_sgn_mul]
    simpa using ht e he
  · rw [hh, Int.natAbs_mul]
    simp
  · intro h0
    rw [hh] at h0
    have : (es.length : Int) * (m : Int) = ((es.length * m : Nat) : Int) := by simp
    omega

theorem two_green_fields_differ (es : List Edge) (m : Nat)
    (hk : 0 < es.length) (hm : 0 < m) (ht : ∀ e, e ∈ es → m ≤ e.tau) :
    AllGreen (zeroField es) ∧ AllGreen (uniformField m es) ∧
      (zeroField es).map (fun e => (e.pos, e.tau)) =
        (uniformField m es).map (fun e => (e.pos, e.tau)) ∧
      hol (zeroField es) ≠ hol (uniformField m es) := by
  obtain ⟨hg, _, hne⟩ := local_green_global_red es m hk hm ht
  refine ⟨zero_field_green es, hg, ?_, ?_⟩
  · simp [zeroField, uniformField, List.map_map, Function.comp_def]
  · rw [hol_zeroField]
    exact fun h => hne h.symm

/-- Hexagon: six edges, orientation +1, drift 1, tolerance 2 (legacy 1/10 and 1/5 times 10). -/
def hexagon : List Edge :=
  List.replicate 6 { pos := true, eps := 1, tau := 2 }

theorem hexagon_values :
    AllGreen hexagon ∧ hol hexagon = 6 ∧ hol hexagon ≠ 0 ∧ tauSum hexagon = 12 ∧
      (hol hexagon).natAbs ≤ tauSum hexagon := by
  decide

/-- The hexagon with one tolerance set to 0. -/
def hexagonZeroTol : List Edge :=
  { pos := true, eps := 1, tau := 0 } :: List.replicate 5 { pos := true, eps := 1, tau := 2 }

theorem hexagon_zero_tolerance_no_witness :
    (¬ ∃ m : Nat, 0 < m ∧ ∀ e, e ∈ hexagonZeroTol → m ≤ e.tau) ∧
      ¬ AllGreen hexagonZeroTol := by
  refine ⟨?_, by decide⟩
  intro ⟨m, hm, h⟩
  have := h { pos := true, eps := 1, tau := 0 } (by simp [hexagonZeroTol])
  simp at this
  omega

theorem witness_needs_edge :
    AllGreen (uniformField 1 []) ∧ hol (uniformField 1 []) = 0 := by
  decide

theorem witness_needs_positive_m :
    AllGreen (uniformField 0 hexagon) ∧ hol (uniformField 0 hexagon) = 0 := by
  decide

/-- One edge out of tolerance: drift 5 against tolerance 2. -/
def offEdge : List Edge := [{ pos := true, eps := 5, tau := 2 }]

theorem bound_fails_without_green :
    ¬ AllGreen offEdge ∧ ¬ (hol offEdge).natAbs ≤ tauSum offEdge := by
  decide

/-- Alternating orientations, tolerance 2 on every edge. -/
def mixed : List Edge :=
  [{ pos := true, eps := 0, tau := 2 }, { pos := false, eps := 0, tau := 2 },
   { pos := true, eps := 0, tau := 2 }, { pos := false, eps := 0, tau := 2 }]

theorem mixed_sign_constant_field :
    hol (mixed.map (fun e => { e with eps := 1 })) = 0 := by
  decide

theorem mixed_sign_signed_field :
    AllGreen (uniformField 1 mixed) ∧ (hol (uniformField 1 mixed)).natAbs = 4 := by
  decide

end WitnessedDifference.ToleranceHolonomyBound
