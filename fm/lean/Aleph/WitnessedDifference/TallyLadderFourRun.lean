import WitnessedDifference.TallyLadder
/-!
# Tally ladder at four runs and retention attenuation (Milestone 10 / Open Item 10, DER-11101)

`WitnessedDifference.TallyLadder` (`DER-11100`) gives exact rational gluing thresholds for
repeated isotropic binary Bell reports (`c, c, c, −c`) at `N = 1` (`c ≤ 1/2`), `N = 2`
(`p² + 4 p d ≤ 3 d²`, `c ≤ √7 − 2 ≈ 0.6458`), and `N = 3` (`p³ + 3 p d² ≤ 2 d³`, `c ≤ 0.5961`),
together with the all-`N` strict second-moment bound `2 p² < d²` (`|c| < 1/√2`, `all_runs_cap`).
It left open how the ladder behaves at `N ≥ 4` and whether tallies climb past `N = 2` toward
`1/√2`.

This module establishes three exact core-only results (imports `WitnessedDifference.TallyLadder`
only, zero floats, zero reals, zero `Classical.choice`):

1. **Four-run necessity (`four_run_cap`, `four_run_cap_tabN`).** Pairing the deterministic-zero
   sign-binning certificate `K4(k, a, b) = 1 − 2 s sgn₀(a) sgn₀(b)` (`sgn₀(0) = +1`) against
   any nonnegative four-run joint on `grid4` (`625` assignments in `{−4, −2, 0, 2, 4}⁴`) yields
   `16 · (55 d⁴ − 72 d³ p − 6 d² p² − 8 d p³ − 9 p⁴) ≥ 0`, forcing
   `9 p⁴ + 8 d p³ + 6 d² p² + 72 d³ p ≤ 55 d⁴` (`c ≤ 0.66968…`). In particular `c = 67/100`
   satisfies `2 p² < d²` (`8978 < 10000`) yet is refused at `N = 4`.
2. **Explicit `c = 2/3` four-run joint (`four_run_two_thirds_joint`, `four_run_two_thirds_glues_tabN`).**
   Nine twisted four-step walks symmetrised over the 16-element dihedral group `D₈` produce an
   explicit nonnegative integer joint on `grid4` (and by parity extension on `grid (vsN 4)`)
   reproducing `tabN 4 6 4` (`c = 4/6 = 2/3`). Because `c = 2/3` violates the `N = 1`, `N = 2`,
   and `N = 3` caps (`two_thirds_refused_at_two`, `two_thirds_refused_at_three`), the ladder is
   neither monotone (`N = 3` dips below `N = 2`) nor capped at `N = 2`: `N = 4` strictly
   exceeds `N = 2`.
3. **General-`N` binary-noise retention attenuation (`attenuate_glues_tabN`).** Passing both Bob
   tallies independently through the symmetric binary retention channel of parameter `r = q/m`
   (`0 ≤ q ≤ m`, `0 < m`) maps any nonnegative `n`-run joint for `(d, p)` to a nonnegative
   `n`-run joint for `(4 d m², 4 p q m)`, realizing correlator `(p/d)·(q/m)`. Thus the gluing set
   at every `n` is downward star-shaped from `0`; in particular `c = 2/3` gluing at `N = 4`
   implies every rational `0 ≤ c ≤ 2/3` glues at `N = 4` (`attenuated_below_two_thirds_glues`).

Not claimed here: the Lean formalization of the asymptotic local-limit + far-tail projection
argument that every fixed rational `0 ≤ c < 1/√2` glues at some sufficiently large `N(c)`
(recorded as an open proof obligation).
-/

namespace WitnessedDifference.TallyLadderFourRun

set_option linter.unusedSimpArgs false

open WitnessedDifference.TallyLadder

/-! ## Four-run values, coefficient atoms, and convolution identity -/

def vals4 : List Int := [-4, -2, 0, 2, 4]

def grid4 : List Z4 := grid vals4

theorem grid4_length : grid4.length = 625 := by decide +kernel

structure C5 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  deriving DecidableEq

def zeroC5 : C5 := ⟨0, 0, 0, 0, 0⟩

def addC5 (x y : C5) : C5 :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3, x.c4 + y.c4⟩

def sumC5 : List C5 → C5
  | [] => zeroC5
  | x :: xs => addC5 x (sumC5 xs)

def ev5 (A4 B4 C4 D4 E4 : Int) (c : C5) : Int :=
  c.c0 * A4 + c.c1 * B4 + c.c2 * C4 + c.c3 * D4 + c.c4 * E4

theorem ev5_addC5 (A4 B4 C4 D4 E4 : Int) (x y : C5) :
    ev5 A4 B4 C4 D4 E4 (addC5 x y) = ev5 A4 B4 C4 D4 E4 x + ev5 A4 B4 C4 D4 E4 y := by
  simp only [ev5, addC5, Int.add_mul]
  omega

theorem ev5_sumC5 {α : Type} (A4 B4 C4 D4 E4 : Int) (l : List α) (f : α → C5) :
    ev5 A4 B4 C4 D4 E4 (sumC5 (l.map f)) = (l.map fun x => ev5 A4 B4 C4 D4 E4 (f x)).sum := by
  induction l with
  | nil => simp [sumC5, zeroC5, ev5]
  | cons x xs ih =>
    simp only [List.map_cons, sumC5, ev5_addC5, ih, List.sum_cons]

/-- Elementary symmetric polynomials on four `{±1}` factors, giving the coefficients on
`d⁴, d³p, d²p², dp³, p⁴`. -/
def mul4C (u1 u2 u3 u4 : Int) : C5 :=
  ⟨1,
   u1 + u2 + u3 + u4,
   u1 * u2 + u1 * u3 + u1 * u4 + u2 * u3 + u2 * u4 + u3 * u4,
   u1 * u2 * u3 + u1 * u2 * u4 + u1 * u3 * u4 + u2 * u3 * u4,
   u1 * u2 * u3 * u4⟩

theorem mul_lin4 (d p u1 u2 u3 u4 : Int) :
    (d + u1 * p) * ((d + u2 * p) * ((d + u3 * p) * ((d + u4 * p) * 1))) =
      ev5 (d*d*d*d) (d*d*d*p) (d*d*p*p) (d*p*p*p) (p*p*p*p) (mul4C u1 u2 u3 u4) := by
  simp only [ev5, mul4C, Int.mul_one, Int.one_mul, Int.add_mul, Int.mul_add,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

def wt4C (s : Int) : List (Int × Int) → C5
  | [ab1, ab2, ab3, ab4] =>
      mul4C (s * ab1.1 * ab1.2) (s * ab2.1 * ab2.2) (s * ab3.1 * ab3.2) (s * ab4.1 * ab4.2)
  | _ => zeroC5

/-- Coefficients of `d⁴, d³p, d²p², dp³, p⁴` of the four-run pair table at scale `256 d⁴`. -/
def tab4C (k : Nat × Nat × Int) (a b : Int) : C5 :=
  let s := k.2.2
  if a = 0 ∧ b = 0 then ⟨36, 0, 24, 0, 36⟩
  else if (a = 0 ∧ (b = 4 ∨ b = -4)) ∨ ((a = 4 ∨ a = -4) ∧ b = 0) then ⟨6, 0, -12, 0, 6⟩
  else if (a = 0 ∧ (b = 2 ∨ b = -2)) ∨ ((a = 2 ∨ a = -2) ∧ b = 0) then ⟨24, 0, 0, 0, -24⟩
  else if (a = 4 ∧ b = 4) ∨ (a = -4 ∧ b = -4) then ⟨1, 4 * s, 6, 4 * s, 1⟩
  else if (a = 4 ∧ b = -4) ∨ (a = -4 ∧ b = 4) then ⟨1, -4 * s, 6, -4 * s, 1⟩
  else if (a = 4 ∧ b = 2) ∨ (a = 2 ∧ b = 4) ∨ (a = -4 ∧ b = -2) ∨ (a = -2 ∧ b = -4)
    then ⟨4, 8 * s, 0, -8 * s, -4⟩
  else if (a = 4 ∧ b = -2) ∨ (a = -2 ∧ b = 4) ∨ (a = -4 ∧ b = 2) ∨ (a = 2 ∧ b = -4)
    then ⟨4, -8 * s, 0, 8 * s, -4⟩
  else if (a = 2 ∧ b = 2) ∨ (a = -2 ∧ b = -2) then ⟨16, 16 * s, 0, 16 * s, 16⟩
  else ⟨16, -16 * s, 0, -16 * s, 16⟩

def tab4 (A4 B4 C4 D4 E4 : Int) (k : Nat × Nat × Int) (a b : Int) : Int :=
  ev5 A4 B4 C4 D4 E4 (tab4C k a b)

theorem wt_seqs4_eq (d p s : Int) :
    ∀ q ∈ seqs 4, wt d p s q =
      ev5 (d*d*d*d) (d*d*d*p) (d*d*p*p) (d*p*p*p) (p*p*p*p) (wt4C s q) := by
  intro q hq
  simp only [seqs, List.mem_flatMap, List.mem_map, List.mem_singleton] at hq
  obtain ⟨ab1, _, _, ⟨⟨ab2, _, _, ⟨⟨ab3, _, _, ⟨⟨ab4, _, _, ⟨rfl, rfl⟩⟩, rfl⟩⟩, rfl⟩⟩, rfl⟩⟩ := hq
  simp only [wt, run1, wt4C]
  exact mul_lin4 d p (s * ab1.1 * ab1.2) (s * ab2.1 * ab2.2)
    (s * ab3.1 * ab3.2) (s * ab4.1 * ab4.2)

theorem tab4C_conv :
    ∀ k ∈ ctxs, ∀ A ∈ vals4, ∀ B ∈ vals4,
      sumC5 ((seqs 4).map fun q => if ta q = A ∧ tb q = B then wt4C k.2.2 q else zeroC5) =
        tab4C k A B := by decide +kernel

/-- `tabN 4 d p` agrees with `tab4` on `vals4 × vals4`. -/
theorem tabN_four (d p : Int) :
    ∀ k ∈ ctxs, ∀ A ∈ vals4, ∀ B ∈ vals4,
      tabN 4 d p k A B = tab4 (d*d*d*d) (d*d*d*p) (d*d*p*p) (d*p*p*p) (p*p*p*p) k A B := by
  intro k hk A hA B hB
  unfold tabN tab4
  rw [← tab4C_conv k hk A hA B hB, ev5_sumC5]
  apply sum_congr
  intro q hq
  rw [wt_seqs4_eq d p k.2.2 q hq]
  by_cases h : ta q = A ∧ tb q = B
  · simp [h]
  · simp [h, zeroC5, ev5]

/-! ## Four-run necessity: `9 p⁴ + 8 d p³ + 6 d² p² + 72 d³ p ≤ 55 d⁴` -/

/-- Sign-binning with deterministic `+1` at tally `0`. -/
def sgn0 (a : Int) : Int := if 0 ≤ a then 1 else -1

/-- The four-run table certificate: `1 − 2 s sgn₀(a) sgn₀(b)`. -/
def K4 (k : Nat × Nat × Int) (a b : Int) : Int := 1 - 2 * k.2.2 * sgn0 a * sgn0 b

def F4 (z : Z4) : Int :=
  let (a0, a1, b0, b1) := z
  4 - 2 * (sgn0 a0 * sgn0 b0 + sgn0 a0 * sgn0 b1 + sgn0 a1 * sgn0 b0 - sgn0 a1 * sgn0 b1)

theorem four_run_form : ∀ z ∈ grid4, cellForm vals4 K4 z = F4 z := by decide +kernel

theorem four_run_pointwise : ∀ z ∈ grid4, 0 ≤ F4 z := by decide +kernel

def scaleC5 (m : Int) (c : C5) : C5 :=
  ⟨m * c.c0, m * c.c1, m * c.c2, m * c.c3, m * c.c4⟩

theorem ev5_scaleC5 (A4 B4 C4 D4 E4 m : Int) (c : C5) :
    ev5 A4 B4 C4 D4 E4 (scaleC5 m c) = m * ev5 A4 B4 C4 D4 E4 c := by
  simp only [ev5, scaleC5, Int.mul_add, Int.mul_assoc]

theorem K4_pairing_coeffs :
    sumC5 (ctxs.flatMap fun k => vals4.flatMap fun a => vals4.map fun b =>
      scaleC5 (K4 k a b) (tab4C k a b)) = ⟨880, -1152, -96, -128, -144⟩ := by
  decide +kernel

theorem pairing_K4_tab4 (A4 B4 C4 D4 E4 : Int) :
    (ctxs.map fun k => (vals4.map fun a => (vals4.map fun b =>
      K4 k a b * tab4 A4 B4 C4 D4 E4 k a b).sum).sum).sum =
      16 * (55 * A4 - 72 * B4 - 6 * C4 - 8 * D4 - 9 * E4) := by
  have h1 : (ctxs.map fun k => (vals4.map fun a => (vals4.map fun b =>
      K4 k a b * tab4 A4 B4 C4 D4 E4 k a b).sum).sum).sum =
      ((ctxs.flatMap fun k => vals4.flatMap fun a => vals4.map fun b => (k, a, b)).map
        fun kab => K4 kab.1 kab.2.1 kab.2.2 * tab4 A4 B4 C4 D4 E4 kab.1 kab.2.1 kab.2.2).sum := by
    simp only [sum_flatMap, List.map_map, Function.comp_def]
  rw [h1]
  have h2 : ((ctxs.flatMap fun k => vals4.flatMap fun a => vals4.map fun b => (k, a, b)).map
      fun kab => K4 kab.1 kab.2.1 kab.2.2 * tab4 A4 B4 C4 D4 E4 kab.1 kab.2.1 kab.2.2).sum =
      ev5 A4 B4 C4 D4 E4 (sumC5 ((ctxs.flatMap fun k => vals4.flatMap fun a => vals4.map fun b => (k, a, b)).map
        fun kab => scaleC5 (K4 kab.1 kab.2.1 kab.2.2) (tab4C kab.1 kab.2.1 kab.2.2))) := by
    rw [ev5_sumC5]
    apply sum_congr
    intro kab _
    rw [ev5_scaleC5]; rfl
  rw [h2]
  have hflat : ((ctxs.flatMap fun k => vals4.flatMap fun a => vals4.map fun b => (k, a, b)).map
      fun kab => scaleC5 (K4 kab.1 kab.2.1 kab.2.2) (tab4C kab.1 kab.2.1 kab.2.2)) =
      (ctxs.flatMap fun k => vals4.flatMap fun a => vals4.map fun b =>
        scaleC5 (K4 k a b) (tab4C k a b)) := by
    simp only [List.map_flatMap, List.map_map, Function.comp_def]
  rw [hflat, K4_pairing_coeffs]
  simp only [ev5]
  omega

/-- Necessity in atom form: `9 E4 + 8 D4 + 6 C4 + 72 B4 ≤ 55 A4`. -/
theorem four_run_cap_atoms (A4 B4 C4 D4 E4 : Int) (w : Z4 → Int)
    (hw : ∀ z ∈ grid4, 0 ≤ w z)
    (hc : ∀ k ∈ ctxs, ∀ a ∈ vals4, ∀ b ∈ vals4, cell grid4 w k a b = tab4 A4 B4 C4 D4 E4 k a b) :
    9 * E4 + 8 * D4 + 6 * C4 + 72 * B4 ≤ 55 * A4 := by
  have h0 := pairing_nonneg vals4 K4 grid4 w hw
    (fun z hz => (four_run_form z hz) ▸ four_run_pointwise z hz)
  rw [pairing_tables vals4 K4 grid4 w (tab4 A4 B4 C4 D4 E4) hc, pairing_K4_tab4] at h0
  omega

/-- Four-run necessity on `grid4`: gluing at `c = p/d` forces
`9 p⁴ + 8 d p³ + 6 d² p² + 72 d³ p ≤ 55 d⁴`. -/
theorem four_run_cap (d p : Int) (w : Z4 → Int) (hw : ∀ z ∈ grid4, 0 ≤ w z)
    (hc : ∀ k ∈ ctxs, ∀ a ∈ vals4, ∀ b ∈ vals4,
      cell grid4 w k a b = tab4 (d*d*d*d) (d*d*d*p) (d*d*p*p) (d*p*p*p) (p*p*p*p) k a b) :
    9 * (p*p*p*p) + 8 * (d*p*p*p) + 6 * (d*d*p*p) + 72 * (d*d*d*p) ≤ 55 * (d*d*d*d) :=
  four_run_cap_atoms _ _ _ _ _ w hw hc

/-- Four-run necessity in the `all_runs_cap` form on `grid (vsN 4)` with `tabN 4 d p`. -/
theorem four_run_cap_tabN (d p : Int) (w : Z4 → Int)
    (hw : ∀ z ∈ grid (vsN 4), 0 ≤ w z)
    (hc : ∀ k ∈ ctxs, ∀ a ∈ vsN 4, ∀ b ∈ vsN 4, cell (grid (vsN 4)) w k a b = tabN 4 d p k a b) :
    9 * (p*p*p*p) + 8 * (d*p*p*p) + 6 * (d*d*p*p) + 72 * (d*d*d*p) ≤ 55 * (d*d*d*d) := by
  have hodd : ∀ x ∈ vsN 4, x ∉ vals4 → (x + ((4 : Nat) : Int)) % 2 ≠ 0 := by decide
  have hpar := (glue_parity (vsN 4) vals4 (tabN 4 d p) (by decide) (by
    intro k _ a ha b hb h
    apply tabN_parity
    rcases h with h | h
    · exact Or.inl (hodd a ha h)
    · exact Or.inr (hodd b hb h)) (by decide +kernel)).mp ⟨w, hw, hc⟩
  obtain ⟨w', hw', hc'⟩ := hpar
  exact four_run_cap d p w' hw' (fun k hk a ha b hb => (hc' k hk a ha b hb).trans (tabN_four d p k hk a ha b hb))

/-! ## Explicit `c = 2/3` four-run joint (`N = 4` strictly exceeds `N = 2` and `N = 3`) -/

/-- One step of the twisted 8-cycle `(v0, v1, v2, v3) ↦ (v1, v2, v3, −v0)`. -/
def rotWalk (v : Z4) : Z4 :=
  let (v0, v1, v2, v3) := v
  (v1, v2, v3, -v0)

def iterRot : Nat → Z4 → Z4
  | 0, v => v
  | n + 1, v => rotWalk (iterRot n v)

def reflWalk (v : Z4) : Z4 :=
  let (v0, v1, v2, v3) := v
  (v3, v2, v1, v0)

/-- Map twisted walk coordinates `(v0, v1, v2, v3) = (A0, B0, A1, −B1)` to `(A0, A1, B0, B1)`. -/
def fromWalk (v : Z4) : Z4 :=
  let (v0, v1, v2, v3) := v
  (v0, v2, v1, -v3)

/-- The 16 symmetries of `D₈` acting on a twisted walk, mapped to `Z4 = (A0, A1, B0, B1)`. -/
def d8Images (v : Z4) : List Z4 :=
  let rots := [0, 1, 2, 3, 4, 5, 6, 7]
  (rots.map fun r => fromWalk (iterRot r v)) ++
    (rots.map fun r => fromWalk (iterRot r (reflWalk v)))

/-- Nine walk seeds and integer weights constructing `16 · tab4` at `(d, p) = (3, 2)`. -/
def walkSeeds23 : List (Z4 × Int) :=
  [((0, 0, 0, 0), 4356),
   ((2, -2, 2, -2), 30),
   ((2, -2, -4, -4), 2342),
   ((2, -4, -4, -4), 320),
   ((4, -4, -4, -4), 8),
   ((0, 4, 4, 4), 997),
   ((0, 4, 2, 4), 203),
   ((0, 2, 4, 2), 1295),
   ((0, 2, 2, 2), 11185)]

def w4TwoThirds (z : Z4) : Int :=
  (walkSeeds23.map fun sw =>
    sw.2 * (((d8Images sw.1).filter (fun y => decide (y = z))).length : Int)).sum

theorem w4TwoThirds_nonneg : ∀ z ∈ grid4, 0 ≤ w4TwoThirds z := by decide +kernel

theorem w4TwoThirds_tables :
    ∀ k ∈ ctxs, ∀ a ∈ vals4, ∀ b ∈ vals4,
      cell grid4 w4TwoThirds k a b = 16 * tab4 81 54 36 24 16 k a b := by decide +kernel

/-- `c = 2/3` (`d = 3, p = 2`, scaled to `(6, 4)`) glues at `N = 4` on `grid4`. -/
theorem four_run_two_thirds_joint :
    ∃ w : Z4 → Int, (∀ z ∈ grid4, 0 ≤ w z) ∧
      ∀ k ∈ ctxs, ∀ a ∈ vals4, ∀ b ∈ vals4,
        cell grid4 w k a b = 16 * tab4 (3*3*3*3) (3*3*3*2) (3*3*2*2) (3*2*2*2) (2*2*2*2) k a b :=
  ⟨w4TwoThirds, w4TwoThirds_nonneg, w4TwoThirds_tables⟩

/-- `c = 2/3` glues at `N = 4` in the `all_runs_cap` form (`tabN 4 6 4`, ratio `4/6 = 2/3`). -/
theorem four_run_two_thirds_glues_tabN :
    ∃ w : Z4 → Int, (∀ z ∈ grid (vsN 4), 0 ≤ w z) ∧
      ∀ k ∈ ctxs, ∀ a ∈ vsN 4, ∀ b ∈ vsN 4,
        cell (grid (vsN 4)) w k a b = tabN 4 6 4 k a b := by
  have hodd : ∀ x ∈ vsN 4, x ∉ vals4 → (x + ((4 : Nat) : Int)) % 2 ≠ 0 := by decide
  refine (glue_parity (vsN 4) vals4 (tabN 4 6 4) (by decide) ?_ (by decide +kernel)).mpr ?_
  · intro k _ a ha b hb h
    apply tabN_parity
    rcases h with h | h
    · exact Or.inl (hodd a ha h)
    · exact Or.inr (hodd b hb h)
  · refine ⟨w4TwoThirds, w4TwoThirds_nonneg, ?_⟩
    intro k hk a ha b hb
    have hsc : tabN 4 (2 * 3) (2 * 2) k a b = 16 * tabN 4 3 2 k a b := by
      rw [tabN_scale]; rfl
    have heq : (6 : Int) = 2 * 3 ∧ (4 : Int) = 2 * 2 := ⟨rfl, rfl⟩
    rw [heq.1, heq.2, hsc, tabN_four 3 2 k hk a ha b hb]
    exact w4TwoThirds_tables k hk a ha b hb

/-- Non-monotonicity and strict climb fixtures:
* `c = 2/3` passes the four-run cap (`4440 ≤ 4455`) and glues at `N = 4`;
* `c = 2/3` fails the two-run cap (`4 + 24 > 27`) and the three-run cap (`8 + 54 > 54`);
* `c = 67/100` satisfies `2 p² < d²` (`8978 < 10000`) yet fails the four-run cap. -/
theorem two_thirds_passes_four_run_cap :
    9 * ((2:Int)*2*2*2) + 8 * (3*2*2*2) + 6 * (3*3*2*2) + 72 * (3*3*3*2) ≤ 55 * (3*3*3*3) := by
  decide

theorem two_thirds_refused_at_two :
    ¬ ((2:Int)*2 + 4*(2*3) ≤ 3*(3*3)) := by decide

theorem two_thirds_refused_at_three :
    ¬ ((2:Int)*2*2 + 3*(3*3*2) ≤ 2*(3*3*3)) := by decide

theorem sixty_seven_hundredths_below_tsirelson_cap :
    2 * ((67:Int) * 67) < 100 * 100 := by decide

theorem sixty_seven_hundredths_refused_at_four :
    ¬ (9 * ((67:Int)*67*67*67) + 8 * (100*67*67*67) + 6 * (100*100*67*67) +
        72 * (100*100*100*67) ≤ 55 * (100*100*100*100)) := by decide

/-! ## General-`N` binary-noise retention attenuation -/

/-- One `+1` input passed through binary retention `(m, q)`: output `+1` has weight `m + q`,
output `−1` has weight `m − q`. -/
def stepPlus (m q : Int) (f : Int → Int) (B' : Int) : Int :=
  (m + q) * f (B' - 1) + (m - q) * f (B' + 1)

/-- One `−1` input passed through binary retention `(m, q)`. -/
def stepMinus (m q : Int) (f : Int → Int) (B' : Int) : Int :=
  (m - q) * f (B' - 1) + (m + q) * f (B' + 1)

theorem stepPlus_stepMinus_comm (m q : Int) (f : Int → Int) (B' : Int) :
    stepPlus m q (stepMinus m q f) B' = stepMinus m q (stepPlus m q f) B' := by
  dsimp [stepPlus, stepMinus]
  have e1 : B' - 1 - 1 = B' - 2 := by omega
  have e2 : B' - 1 + 1 = B' := by omega
  have e3 : B' + 1 - 1 = B' := by omega
  have e4 : B' + 1 + 1 = B' + 2 := by omega
  rw [e1, e2, e3, e4]
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

/-- Kernel on counts `(u, v)` of `+1` and `−1` outcomes. -/
def ukern0 (m q : Int) : Nat → Int → Int
  | 0, B' => if B' = 0 then 1 else 0
  | v + 1, B' => stepMinus m q (ukern0 m q v) B'

def ukern (m q : Int) : Nat → Nat → Int → Int
  | 0, v, B' => ukern0 m q v B'
  | u + 1, v, B' => stepPlus m q (ukern m q u v) B'

theorem ukern_succ_right (m q : Int) : ∀ (u v : Nat) (B' : Int),
    ukern m q u (v + 1) B' = stepMinus m q (ukern m q u v) B'
  | 0, _, _ => rfl
  | u + 1, v, B' => by
    dsimp [ukern]
    have hfun : ukern m q u (v + 1) = stepMinus m q (ukern m q u v) :=
      funext (ukern_succ_right m q u v)
    rw [hfun, stepPlus_stepMinus_comm]

theorem ukern0_nonneg (m q : Int) (hq0 : 0 ≤ q) (hqm : q ≤ m) :
    ∀ (v : Nat) (B' : Int), 0 ≤ ukern0 m q v B'
  | 0, B' => by dsimp [ukern0]; split <;> omega
  | v + 1, B' => by
    dsimp [ukern0, stepMinus]
    have h1 := ukern0_nonneg m q hq0 hqm v (B' - 1)
    have h2 := ukern0_nonneg m q hq0 hqm v (B' + 1)
    exact Int.add_nonneg (Int.mul_nonneg (by omega) h1) (Int.mul_nonneg (by omega) h2)

theorem ukern_nonneg (m q : Int) (hq0 : 0 ≤ q) (hqm : q ≤ m) :
    ∀ (u v : Nat) (B' : Int), 0 ≤ ukern m q u v B'
  | 0, v, B' => ukern0_nonneg m q hq0 hqm v B'
  | u + 1, v, B' => by
    dsimp [ukern, stepPlus]
    have h1 := ukern_nonneg m q hq0 hqm u v (B' - 1)
    have h2 := ukern_nonneg m q hq0 hqm u v (B' + 1)
    exact Int.add_nonneg (Int.mul_nonneg (by omega) h1) (Int.mul_nonneg (by omega) h2)

theorem ukern0_range (m q : Int) :
    ∀ (v : Nat) (B' : Int), (B' < -(v : Int) ∨ (v : Int) < B') → ukern0 m q v B' = 0
  | 0, B', h => by
    dsimp [ukern0]
    have hne : B' ≠ 0 := by omega
    rw [if_neg hne]
  | v + 1, B', h => by
    dsimp [ukern0, stepMinus]
    rw [ukern0_range m q v (B' - 1) (by omega), ukern0_range m q v (B' + 1) (by omega)]
    omega

theorem ukern_range (m q : Int) :
    ∀ (u v : Nat) (B' : Int), (B' < -((u + v : Nat) : Int) ∨ ((u + v : Nat) : Int) < B') →
      ukern m q u v B' = 0
  | 0, v, B', h => by
    dsimp [ukern]
    exact ukern0_range m q v B' (by omega)
  | u + 1, v, B', h => by
    dsimp [ukern, stepPlus]
    rw [ukern_range m q u v (B' - 1) (by omega), ukern_range m q u v (B' + 1) (by omega)]
    omega

/-- Tally-indexed binary retention kernel at `n` runs. -/
def tkern (n : Nat) (m q : Int) (B B' : Int) : Int :=
  if (B + (n : Int)) % 2 = 0 ∧ -(n : Int) ≤ B ∧ B ≤ (n : Int) then
    ukern m q ((B + (n : Int)) / 2).toNat (((n : Int) - B) / 2).toNat B'
  else 0

theorem tkern_nonneg (n : Nat) (m q : Int) (hq0 : 0 ≤ q) (hqm : q ≤ m) (B B' : Int) :
    0 ≤ tkern n m q B B' := by
  dsimp [tkern]
  split
  · exact ukern_nonneg m q hq0 hqm _ _ _
  · exact Int.le_refl 0

theorem tkern_zero (m q B' : Int) : tkern 0 m q 0 B' = if B' = 0 then 1 else 0 := by
  simp [tkern, ukern, ukern0]

theorem tkern_step (n : Nat) (m q b B B' : Int)
    (hb : b = 1 ∨ b = -1)
    (hpar : (B + (n : Int)) % 2 = 0)
    (hlo : -(n : Int) ≤ B) (hhi : B ≤ (n : Int)) :
    tkern (n + 1) m q (b + B) B' =
      (m + b * q) * tkern n m q B (B' - 1) + (m - b * q) * tkern n m q B (B' + 1) := by
  have hcond_n : (B + (n : Int)) % 2 = 0 ∧ -(n : Int) ≤ B ∧ B ≤ (n : Int) := ⟨hpar, hlo, hhi⟩
  rcases hb with rfl | rfl
  · have hcond1 : (1 + B + ((n + 1 : Nat) : Int)) % 2 = 0 ∧
        -((n + 1 : Nat) : Int) ≤ 1 + B ∧ 1 + B ≤ ((n + 1 : Nat) : Int) := by
      exact ⟨by omega, by omega, by omega⟩
    unfold tkern
    rw [if_pos hcond1, if_pos hcond_n, if_pos hcond_n]
    have eu : ((1 + B + ((n + 1 : Nat) : Int)) / 2).toNat = ((B + (n : Int)) / 2).toNat + 1 := by
      omega
    have ev : ((((n + 1 : Nat) : Int) - (1 + B)) / 2).toNat = (((n : Int) - B) / 2).toNat := by
      omega
    rw [eu, ev]
    simp only [ukern, stepPlus, Int.one_mul]
  · have hcond2 : (-1 + B + ((n + 1 : Nat) : Int)) % 2 = 0 ∧
        -((n + 1 : Nat) : Int) ≤ -1 + B ∧ -1 + B ≤ ((n + 1 : Nat) : Int) := by
      exact ⟨by omega, by omega, by omega⟩
    unfold tkern
    rw [if_pos hcond2, if_pos hcond_n, if_pos hcond_n]
    have eu : ((-1 + B + ((n + 1 : Nat) : Int)) / 2).toNat = ((B + (n : Int)) / 2).toNat := by
      omega
    have ev : ((((n + 1 : Nat) : Int) - (-1 + B)) / 2).toNat = (((n : Int) - B) / 2).toNat + 1 := by
      omega
    rw [eu, ev, ukern_succ_right]
    dsimp [stepMinus]
    have e1 : m + (-1 : Int) * q = m - q := by omega
    have e2 : m - (-1 : Int) * q = m + q := by omega
    rw [e1, e2]

/-- Row sum of `tkern`: for every valid `n`-run tally `B`, summing `tkern n m q B B'` over
`B' ∈ vsN n` equals `(2 m)^n`. -/
theorem tkern_row_sum (n : Nat) (m q : Int) :
    ∀ B : Int, (B + (n : Int)) % 2 = 0 → -(n : Int) ≤ B → B ≤ (n : Int) →
      ((vsN n).map fun B' => tkern n m q B B').sum = (2 * m) ^ n := by
  induction n with
  | zero =>
    intro B _ hlo hhi
    have hB : B = 0 := by omega
    subst hB
    simp [vsN, ints, tkern_zero]
  | succ n ih =>
    intro B hpar hlo hhi
    -- Split B into b + B0 with b ∈ {1, -1} and B0 in [-n, n] of parity n.
    have hex : ∃ b B0 : Int, (b = 1 ∨ b = -1) ∧ B = b + B0 ∧
        (B0 + (n : Int)) % 2 = 0 ∧ -(n : Int) ≤ B0 ∧ B0 ≤ (n : Int) := by
      by_cases hgt : -(n : Int) < B
      · refine ⟨1, B - 1, Or.inl rfl, by omega, by omega, by omega, by omega⟩
      · have hBeq : B = -((n + 1 : Nat) : Int) := by omega
        refine ⟨-1, -(n : Int), Or.inr rfl, by omega, by omega, by omega, by omega⟩
    obtain ⟨b, B0, hb, rfl, hpar0, hlo0, hhi0⟩ := hex
    have hstep : ∀ B' : Int, tkern (n + 1) m q (b + B0) B' =
        (m + b * q) * tkern n m q B0 (B' - 1) + (m - b * q) * tkern n m q B0 (B' + 1) :=
      fun B' => tkern_step n m q b B0 B' hb hpar0 hlo0 hhi0
    simp only [hstep, sum_map_add, sum_map_mul_left]
    -- Show both shifted sums over vsN (n + 1) equal the sum over vsN n, since tkern vanishes outside [-n, n].
    have hout : ∀ x : Int, (x < -(n : Int) ∨ (n : Int) < x) → tkern n m q B0 x = 0 := by
      intro x hx
      dsimp [tkern]
      rw [if_pos ⟨hpar0, hlo0, hhi0⟩]
      apply ukern_range
      have hsum : ((((B0 + (n : Int)) / 2).toNat + (((n : Int) - B0) / 2).toNat : Nat) : Int) = (n : Int) := by
        omega
      rw [hsum]; exact hx
    have hshift_minus : ((vsN (n + 1)).map fun B' => tkern n m q B0 (B' - 1)).sum =
        ((vsN n).map fun y => tkern n m q B0 y).sum := by
      -- vsN (n + 1) = ints (-(n+1)) (2n + 3); shifting by -1 gives ints (-(n+2)) (2n + 3)
      -- More directly, peel first two elements of ints and last!
      have hlen : 2 * (n + 1) + 1 = 2 + (2 * n + 1) := by omega
      have h1 : vsN (n + 1) = (-(n : Int) - 1) :: (-(n : Int)) :: ints (-(n : Int) + 1) (2 * n + 1) := by
        unfold vsN
        rw [hlen, show (2 : Nat) + (2 * n + 1) = (2 * n + 1) + 1 + 1 from by omega]
        -- Wait: peel from the front of ints!
        have hp_front : ∀ (lo : Int) (k : Nat), ints lo (k + 1 + 1) = lo :: (lo + 1) :: ints (lo + 1 + 1) k :=
          fun _ _ => rfl
        rw [show (2 * n + 1) + 1 + 1 = (2 * n + 1) + 1 + 1 from rfl, hp_front]
        have a1 : -((n + 1 : Nat) : Int) = -(n : Int) - 1 := by omega
        rw [a1]
        have b1 : -(n : Int) - 1 + 1 = -(n : Int) := by omega
        rw [b1]
      have hints_shift : ∀ (k : Nat) (lo : Int),
          ((ints (lo + 1) k).map fun B' => tkern n m q B0 (B' - 1)) =
            ((ints lo k).map fun y => tkern n m q B0 y) := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ihk =>
          intro lo
          simp only [ints, List.map_cons]
          have e : lo + 1 - 1 = lo := by omega
          rw [e]
          congr 1
          exact ihk (lo + 1)
      rw [h1, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, hints_shift (2 * n + 1) (-(n : Int))]
      have hz1 : tkern n m q B0 (-(n : Int) - 1 - 1) = 0 := hout _ (Or.inl (by omega))
      have hz2 : tkern n m q B0 (-(n : Int) - 1) = 0 := hout _ (Or.inl (by omega))
      rw [hz1, hz2]; unfold vsN; omega
    have hshift_plus : ((vsN (n + 1)).map fun B' => tkern n m q B0 (B' + 1)).sum =
        ((vsN n).map fun y => tkern n m q B0 y).sum := by
      have hints_append : ∀ (k : Nat) (lo : Int), ints lo (k + 1) = ints lo k ++ [lo + (k : Int)] := by
        intro k
        induction k with
        | zero => intro lo; simp [ints]
        | succ k ihk =>
          intro lo
          rw [ints, ihk (lo + 1), ← List.cons_append]
          have e : lo + 1 + (k : Int) = lo + ((k + 1 : Nat) : Int) := by omega
          rw [e]; rfl
      have hsplit : vsN (n + 1) = ints (-(n : Int) - 1) (2 * n + 1) ++ [(n : Int), (n : Int) + 1] := by
        unfold vsN
        have a0 : -((n + 1 : Nat) : Int) = -(n : Int) - 1 := by omega
        have e : 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 := by omega
        rw [a0, e, hints_append, hints_append, List.append_assoc]
        simp only [List.singleton_append]
        have e1 : -(n : Int) - 1 + ((2 * n + 1 : Nat) : Int) = (n : Int) := by omega
        have e2 : -(n : Int) - 1 + ((2 * n + 1 + 1 : Nat) : Int) = (n : Int) + 1 := by omega
        rw [e1, e2]
      have hints_shift : ∀ (k : Nat) (lo : Int),
          ((ints (lo - 1) k).map fun B' => tkern n m q B0 (B' + 1)) =
            ((ints lo k).map fun y => tkern n m q B0 y) := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ihk =>
          intro lo
          simp only [ints, List.map_cons]
          have e : lo - 1 + 1 = lo := by omega
          rw [e]
          congr 1
          have h := ihk (lo + 1)
          have e2 : lo + 1 - 1 = lo := by omega
          rwa [e2] at h
      rw [hsplit, List.map_append, List.sum_append, hints_shift (2 * n + 1) (-(n : Int))]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      have hz1 : tkern n m q B0 ((n : Int) + 1) = 0 := hout _ (Or.inr (by omega))
      have hz2 : tkern n m q B0 ((n : Int) + 1 + 1) = 0 := hout _ (Or.inr (by omega))
      rw [hz1, hz2]; unfold vsN; omega
    rw [hshift_minus, hshift_plus, ih B0 hpar0 hlo0 hhi0, Int.pow_succ]
    generalize (2 * m) ^ n = P
    have hP : P * (2 * m) = m * P + m * P := by
      rw [Int.mul_comm P (2 * m), Int.two_mul, Int.add_mul]
    rw [hP]
    simp only [Int.add_mul, Int.sub_mul]
    omega

/-- Applying `tkern n m q` to the Bob coordinate of `tabN n d p` produces
`tabN n (2 d m) (2 p q)`. -/
theorem tabN_attenuate_bob (n : Nat) (d p m q : Int) (k : Nat × Nat × Int) (A B' : Int) :
    ((vsN n).map fun B => tabN n d p k A B * tkern n m q B B').sum =
      tabN n (2 * d * m) (2 * p * q) k A B' := by
  have h1 : ((vsN n).map fun B => tabN n d p k A B * tkern n m q B B').sum =
      ((vsN n).map fun A0 => ((vsN n).map fun B =>
        (if A0 = A then tkern n m q B B' else 0) * tabN n d p k A0 B).sum).sum := by
    by_cases hAmem : A ∈ vsN n
    · have hswap_mul : ((vsN n).map fun B => tabN n d p k A B * tkern n m q B B').sum =
          ((vsN n).map fun B => tkern n m q B B' * tabN n d p k A B).sum :=
        sum_congr (vsN n) _ _ (fun _ _ => Int.mul_comm _ _)
      rw [hswap_mul, ← sum_ite (vsN n) (vsN_nodup n) A hAmem
        (fun A0 => ((vsN n).map fun B => tkern n m q B B' * tabN n d p k A0 B).sum)]
      have heq_in : ∀ A0, (if A = A0 then ((vsN n).map fun B => tkern n m q B B' * tabN n d p k A0 B).sum else 0) =
          ((vsN n).map fun B => (if A0 = A then tkern n m q B B' else 0) * tabN n d p k A0 B).sum := by
        intro A0
        by_cases h : A = A0
        · subst h; simp
        · have h' : A0 ≠ A := Ne.symm h
          simp only [if_neg h, if_neg h', Int.zero_mul, sum_map_zero]
      simp only [← heq_in]
    · -- Both sides are 0 when A ∉ vsN n!
      have htab0 : ∀ n' d' p' B, A ∉ vsN n' → tabN n' d' p' k A B = 0 := by
        intro n' d' p' B hAn
        unfold tabN
        refine (sum_congr (seqs n') _ (fun _ => 0) ?_).trans (sum_map_zero _)
        intro qseq hq
        have hr := (seqs_range n' qseq hq).1
        have hmem : ta qseq ∈ vsN n' := (mem_vsN n' _).mpr hr
        have hne : ¬ (ta qseq = A ∧ tb qseq = B) := fun ⟨e, _⟩ => hAn (e ▸ hmem)
        rw [if_neg hne, Int.mul_zero]
      have hlhs : ((vsN n).map fun B => tabN n d p k A B * tkern n m q B B').sum = 0 := by
        refine (sum_congr (vsN n) _ (fun _ => 0) ?_).trans (sum_map_zero _)
        intro B _; rw [htab0 n d p B hAmem, Int.zero_mul]
      have hrhs : ((vsN n).map fun A0 => ((vsN n).map fun B =>
          (if A0 = A then tkern n m q B B' else 0) * tabN n d p k A0 B).sum).sum = 0 := by
        refine (sum_congr (vsN n) _ (fun _ => 0) ?_).trans (sum_map_zero _)
        intro A0 hA0
        have hne : A0 ≠ A := fun e => hAmem (e ▸ hA0)
        refine (sum_congr (vsN n) _ (fun _ => 0) ?_).trans (sum_map_zero _)
        intro B _; rw [if_neg hne, Int.zero_mul]
      rw [hlhs, hrhs]
  rw [h1, table_pairing]
  clear h1
  unfold tabN
  let s := k.2.2
  show mom n d p s (fun qseq => if ta qseq = A then tkern n m q (tb qseq) B' else 0) =
    mom n (2 * d * m) (2 * p * q) s (fun qseq => if ta qseq = A ∧ tb qseq = B' then 1 else 0)
  induction n generalizing A B' with
  | zero =>
    rw [mom_zero, mom_zero]
    simp only [ta, tb, tkern_zero]
    by_cases hA : 0 = A <;> by_cases hB : B' = 0 <;> simp [hA, hB, eq_comm]
  | succ n ih =>
    rw [mom_succ, mom_succ]
    have hlhs_step : ∀ ab : Int × Int, ab ∈ pairs →
        mom n d p s (fun q' => if ta (ab :: q') = A then tkern (n + 1) m q (tb (ab :: q')) B' else 0) =
          (m + ab.2 * q) * mom n (2 * d * m) (2 * p * q) s
              (fun q' => if ta q' = A - ab.1 ∧ tb q' = B' - 1 then 1 else 0) +
          (m - ab.2 * q) * mom n (2 * d * m) (2 * p * q) s
              (fun q' => if ta q' = A - ab.1 ∧ tb q' = B' + 1 then 1 else 0) := by
      intro ab hab
      have hb : ab.2 = 1 ∨ ab.2 = -1 := by
        simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hab
        rcases hab with rfl | rfl | rfl | rfl <;> simp
      have hcongr_q : mom n d p s (fun q' => if ta (ab :: q') = A then tkern (n + 1) m q (tb (ab :: q')) B' else 0) =
          mom n d p s (fun q' =>
            (m + ab.2 * q) * (if ta q' = A - ab.1 then tkern n m q (tb q') (B' - 1) else 0) +
            (m - ab.2 * q) * (if ta q' = A - ab.1 then tkern n m q (tb q') (B' + 1) else 0)) := by
        unfold mom
        apply sum_congr
        intro q' hq'
        have hpar0 := (seqs_parity n q' hq').2
        have hr0 := (seqs_range n q' hq').2
        congr 1
        dsimp only
        rw [show ta (ab :: q') = ab.1 + ta q' from rfl,
            show tb (ab :: q') = ab.2 + tb q' from rfl]
        by_cases hta : ab.1 + ta q' = A
        · have hta' : ta q' = A - ab.1 := by omega
          rw [if_pos hta, if_pos hta', if_pos hta']
          exact tkern_step n m q ab.2 (tb q') B' hb hpar0 hr0.1 hr0.2
        · have hta' : ta q' ≠ A - ab.1 := by omega
          rw [if_neg hta, if_neg hta', if_neg hta', Int.mul_zero, Int.mul_zero, Int.add_zero]
      rw [hcongr_q, mom_add, mom_mul, mom_mul, ih (A - ab.1) (B' - 1), ih (A - ab.1) (B' + 1)]
    have hp1 : ((-1 : Int), (-1 : Int)) ∈ pairs := by decide
    have hp2 : ((-1 : Int), (1 : Int)) ∈ pairs := by decide
    have hp3 : ((1 : Int), (-1 : Int)) ∈ pairs := by decide
    have hp4 : ((1 : Int), (1 : Int)) ∈ pairs := by decide
    simp only [pairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [hlhs_step (-1, -1) hp1, hlhs_step (-1, 1) hp2, hlhs_step (1, -1) hp3, hlhs_step (1, 1) hp4]
    have hrhs_ind : ∀ (a0 b0 : Int),
        mom n (2 * d * m) (2 * p * q) s
          (fun q' => if ta ((a0, b0) :: q') = A ∧ tb ((a0, b0) :: q') = B' then 1 else 0) =
        mom n (2 * d * m) (2 * p * q) s
          (fun q' => if ta q' = A - a0 ∧ tb q' = B' - b0 then 1 else 0) := by
      intro a0 b0
      apply mom_congr
      intro q'
      rw [show ta ((a0, b0) :: q') = a0 + ta q' from rfl,
          show tb ((a0, b0) :: q') = b0 + tb q' from rfl]
      by_cases h1 : a0 + ta q' = A <;> by_cases h2 : b0 + tb q' = B'
      · have g1 : ta q' = A - a0 := by omega
        have g2 : tb q' = B' - b0 := by omega
        rw [if_pos ⟨h1, h2⟩, if_pos ⟨g1, g2⟩]
      · have g2 : tb q' ≠ B' - b0 := by omega
        rw [if_neg (fun (h : a0 + ta q' = A ∧ b0 + tb q' = B') => h2 h.2),
            if_neg (fun (h : ta q' = A - a0 ∧ tb q' = B' - b0) => g2 h.2)]
      · have g1 : ta q' ≠ A - a0 := by omega
        rw [if_neg (fun (h : a0 + ta q' = A ∧ b0 + tb q' = B') => h1 h.1),
            if_neg (fun (h : ta q' = A - a0 ∧ tb q' = B' - b0) => g1 h.1)]
      · have g1 : ta q' ≠ A - a0 := by omega
        rw [if_neg (fun (h : a0 + ta q' = A ∧ b0 + tb q' = B') => h1 h.1),
            if_neg (fun (h : ta q' = A - a0 ∧ tb q' = B' - b0) => g1 h.1)]
    rw [hrhs_ind (-1) (-1), hrhs_ind (-1) 1, hrhs_ind 1 (-1), hrhs_ind 1 1]
    have e_sub_neg1 : B' - (-1 : Int) = B' + 1 := by omega
    rw [e_sub_neg1]
    generalize mom n (2 * d * m) (2 * p * q) s (fun q' => if ta q' = A - (-1) ∧ tb q' = B' - 1 then 1 else 0) = Mmm
    generalize mom n (2 * d * m) (2 * p * q) s (fun q' => if ta q' = A - (-1) ∧ tb q' = B' + 1 then 1 else 0) = Mmp
    generalize mom n (2 * d * m) (2 * p * q) s (fun q' => if ta q' = A - 1 ∧ tb q' = B' - 1 then 1 else 0) = Mpm
    generalize mom n (2 * d * m) (2 * p * q) s (fun q' => if ta q' = A - 1 ∧ tb q' = B' + 1 then 1 else 0) = Mpp
    have edm : 2 * d * m = d * m + d * m := by rw [Int.two_mul, Int.add_mul]
    have epq : 2 * p * q = p * q + p * q := by rw [Int.two_mul, Int.add_mul]
    rw [edm, epq]
    simp only [run1, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
      Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.mul_one, Int.one_mul,
      Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    omega

/-- Attenuate both Bob tallies `(b0, b1)` of a joint `w` on `grid (vsN n)` independently by
`tkern n m q`. -/
def attenuateJoint (n : Nat) (m q : Int) (w : Z4 → Int) (z' : Z4) : Int :=
  let (a0, a1, b0', b1') := z'
  ((vsN n).map fun b0 => ((vsN n).map fun b1 =>
    w (a0, a1, b0, b1) * (tkern n m q b0 b0' * tkern n m q b1 b1')).sum).sum

theorem attenuateJoint_nonneg (n : Nat) (m q : Int) (hq0 : 0 ≤ q) (hqm : q ≤ m)
    (w : Z4 → Int) (hw : ∀ z ∈ grid (vsN n), 0 ≤ w z) :
    ∀ z' ∈ grid (vsN n), 0 ≤ attenuateJoint n m q w z' := by
  intro z' hz'
  obtain ⟨a0, a1, b0', b1'⟩ := z'
  have ha0 : a0 ∈ vsN n := grid_coord (vsN n) (a0, a1, b0', b1') hz' 0
  have ha1 : a1 ∈ vsN n := grid_coord (vsN n) (a0, a1, b0', b1') hz' 1
  dsimp [attenuateJoint]
  apply sum_nonneg
  intro b0 hb0
  apply sum_nonneg
  intro b1 hb1
  have hz : (a0, a1, b0, b1) ∈ grid (vsN n) := by
    simp only [grid, List.mem_flatMap, List.mem_map]
    exact ⟨a0, ha0, a1, ha1, b0, hb0, b1, hb1, rfl⟩
  exact Int.mul_nonneg (hw _ hz)
    (Int.mul_nonneg (tkern_nonneg n m q hq0 hqm b0 b0') (tkern_nonneg n m q hq0 hqm b1 b1'))

/-- Any `w` on `grid (vsN n)` matching `tabN n d p` vanishes on wrong-parity coordinates. -/
theorem joint_wrong_parity_zero (n : Nat) (d p : Int) (w : Z4 → Int)
    (hw : ∀ z ∈ grid (vsN n), 0 ≤ w z)
    (hc : ∀ k ∈ ctxs, ∀ a ∈ vsN n, ∀ b ∈ vsN n, cell (grid (vsN n)) w k a b = tabN n d p k a b)
    (z : Z4) (hz : z ∈ grid (vsN n)) (i : Nat) (hi : i < 4)
    (hpar : (coord i z + (n : Int)) % 2 ≠ 0) : w z = 0 := by
  let vsEven := (vsN n).filter (fun x => decide ((x + (n : Int)) % 2 = 0))
  have hoff : onGrid vsEven z = false := by
    have hnot : coord i z ∉ vsEven := by
      intro hm
      exact hpar (of_decide_eq_true (List.mem_filter.mp hm).2)
    rcases i with _ | _ | _ | _ | _
    · simp [onGrid, hnot]
    · simp [onGrid, hnot]
    · simp [onGrid, hnot]
    · simp [onGrid, hnot]
    · omega
  apply off_grid_zero (vsN n) vsEven (tabN n d p) _ w hw hc z hz hoff
  intro k _ a _ b _ hab
  apply tabN_parity
  rcases hab with ha_not | hb_not
  · refine Or.inl (fun hp => ha_not (List.mem_filter.mpr ⟨‹a ∈ vsN n›, decide_eq_true hp⟩))
  · refine Or.inr (fun hp => hb_not (List.mem_filter.mpr ⟨‹b ∈ vsN n›, decide_eq_true hp⟩))

/-- General-`N` binary-noise retention attenuation: if `tabN n d p` glues on `grid (vsN n)` and
`0 ≤ q ≤ m`, then `tabN n (4 d m²) (4 p q m)` (ratio `(p/d)·(q/m)`) glues on `grid (vsN n)`. -/
theorem attenuate_glues_tabN (n : Nat) (d p m q : Int) (hq0 : 0 ≤ q) (hqm : q ≤ m)
    (hglue : ∃ w : Z4 → Int, (∀ z ∈ grid (vsN n), 0 ≤ w z) ∧
      ∀ k ∈ ctxs, ∀ a ∈ vsN n, ∀ b ∈ vsN n, cell (grid (vsN n)) w k a b = tabN n d p k a b) :
    ∃ w' : Z4 → Int, (∀ z' ∈ grid (vsN n), 0 ≤ w' z') ∧
      ∀ k ∈ ctxs, ∀ a ∈ vsN n, ∀ b' ∈ vsN n,
        cell (grid (vsN n)) w' k a b' = tabN n (4 * d * m * m) (4 * p * q * m) k a b' := by
  obtain ⟨w, hw, hc⟩ := hglue
  refine ⟨attenuateJoint n m q w, attenuateJoint_nonneg n m q hq0 hqm w hw, ?_⟩
  intro k hk A hA B' hB'
  have hsc : tabN n (4 * d * m * m) (4 * p * q * m) k A B' =
      (2 * m) ^ n * tabN n (2 * d * m) (2 * p * q) k A B' := by
    have e4 : (4 : Int) = 2 * 2 := rfl
    have e1 : 4 * d * m * m = (2 * m) * (2 * d * m) := by
      rw [e4]; simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have e2 : 4 * p * q * m = (2 * m) * (2 * p * q) := by
      rw [e4]; simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [e1, e2, tabN_scale]
  rw [hsc, ← tabN_attenuate_bob n d p m q k A B', ← sum_map_mul_left]
  have hcell_grid : ∀ f : Z4 → Int,
      ((grid (vsN n)).map f).sum =
        ((vsN n).map fun a0 => ((vsN n).map fun a1 =>
          ((vsN n).map fun b0' => ((vsN n).map fun b1' => f (a0, a1, b0', b1')).sum).sum).sum).sum := by
    intro f
    simp only [grid, sum_flatMap, List.map_map, Function.comp_def]
  -- Helper: for any (a0, a1, b0, b1) ∈ grid (vsN n), summing w(a0,a1,b0,b1) * tkern(b_other, u) over u ∈ vsN n
  -- gives (2*m)^n * w(a0,a1,b0,b1) (because either (b_other + n)%2 = 0 so row_sum = (2*m)^n, or w = 0!).
  have hw_row : ∀ a0 ∈ vsN n, ∀ a1 ∈ vsN n, ∀ b0 ∈ vsN n, ∀ b1 ∈ vsN n,
      (w (a0, a1, b0, b1) * ((vsN n).map fun u => tkern n m q b1 u).sum = (2 * m) ^ n * w (a0, a1, b0, b1)) ∧
      (w (a0, a1, b0, b1) * ((vsN n).map fun u => tkern n m q b0 u).sum = (2 * m) ^ n * w (a0, a1, b0, b1)) := by
    intro a0 ha0 a1 ha1 b0 hb0 b1 hb1
    have hz : (a0, a1, b0, b1) ∈ grid (vsN n) := by
      simp only [grid, List.mem_flatMap, List.mem_map]
      exact ⟨a0, ha0, a1, ha1, b0, hb0, b1, hb1, rfl⟩
    constructor
    · by_cases hp1 : (b1 + (n : Int)) % 2 = 0
      · have hr1 := (mem_vsN n b1).mp hb1
        rw [tkern_row_sum n m q b1 hp1 hr1.1 hr1.2, Int.mul_comm]
      · have hw0 := joint_wrong_parity_zero n d p w hw hc (a0, a1, b0, b1) hz 3 (by decide) hp1
        rw [hw0, Int.zero_mul, Int.mul_zero]
    · by_cases hp0 : (b0 + (n : Int)) % 2 = 0
      · have hr0 := (mem_vsN n b0).mp hb0
        rw [tkern_row_sum n m q b0 hp0 hr0.1 hr0.2, Int.mul_comm]
      · have hw0 := joint_wrong_parity_zero n d p w hw hc (a0, a1, b0, b1) hz 2 (by decide) hp0
        rw [hw0, Int.zero_mul, Int.mul_zero]
  -- Case split on the 4 contexts in ctxs!
  simp only [ctxs, List.mem_cons, List.not_mem_nil, or_false] at hk
  -- First express `(2 * m)^n * tabN n d p k A B * tkern n m q B B'` via `hc k ... A hA B hB`:
  rcases hk with rfl | rfl | rfl | rfl
  · -- Context (0, 2, 1): coord 0 = A (a0 = A), coord 2 = B' (b0' = B'), sum out b1'!
    unfold cell
    rw [hcell_grid]
    -- Collapse a0 = A and b0' = B':
    have hstep1 : ((vsN n).map fun a0 => ((vsN n).map fun a1 => ((vsN n).map fun b0' => ((vsN n).map fun b1' =>
        attenuateJoint n m q w (a0, a1, b0', b1') * ind (0, 2, 1) A B' (a0, a1, b0', b1')).sum).sum).sum).sum =
        ((vsN n).map fun a1 => ((vsN n).map fun b1' => attenuateJoint n m q w (A, a1, B', b1')).sum).sum := by
      -- First collapse b0' = B' inside, then a0 = A outside:
      have hb0_col : ∀ a0 a1, ((vsN n).map fun b0' => ((vsN n).map fun b1' =>
          attenuateJoint n m q w (a0, a1, b0', b1') * ind (0, 2, 1) A B' (a0, a1, b0', b1')).sum).sum =
          if A = a0 then ((vsN n).map fun b1' => attenuateJoint n m q w (a0, a1, B', b1')).sum else 0 := by
        intro a0 a1
        by_cases hAa : A = a0
        · subst hAa
          have hi : ∀ b0' b1', attenuateJoint n m q w (A, a1, b0', b1') * ind (0, 2, 1) A B' (A, a1, b0', b1') =
              if B' = b0' then attenuateJoint n m q w (A, a1, b0', b1') else 0 := by
            intro b0' b1'; unfold ind; dsimp [coord]; by_cases h : B' = b0' <;> simp [h, eq_comm]
          simp only [hi]
          have hsum_in : ∀ b0', ((vsN n).map fun b1' => if B' = b0' then attenuateJoint n m q w (A, a1, b0', b1') else 0).sum =
              if B' = b0' then ((vsN n).map fun b1' => attenuateJoint n m q w (A, a1, b0', b1')).sum else 0 := by
            intro b0'; by_cases hBb : B' = b0' <;> simp [hBb, sum_map_zero]
          simp only [hsum_in, if_true]
          exact sum_ite (vsN n) (vsN_nodup n) B' hB' _
        · have hi : ∀ b0' b1', attenuateJoint n m q w (a0, a1, b0', b1') * ind (0, 2, 1) A B' (a0, a1, b0', b1') = 0 := by
            intro b0' b1'; unfold ind; simp [coord, Ne.symm hAa]
          simp only [hi, sum_map_zero, if_neg hAa]
      simp only [hb0_col]
      have ha1_out : ∀ a0, ((vsN n).map fun a1 => if A = a0 then ((vsN n).map fun b1' => attenuateJoint n m q w (a0, a1, B', b1')).sum else 0).sum =
          if A = a0 then ((vsN n).map fun a1 => ((vsN n).map fun b1' => attenuateJoint n m q w (a0, a1, B', b1')).sum).sum else 0 := by
        intro a0; by_cases hAa : A = a0 <;> simp [hAa, sum_map_zero]
      simp only [ha1_out]
      exact sum_ite (vsN n) (vsN_nodup n) A hA _
    rw [hstep1]
    -- Now unfold attenuateJoint (A, a1, B', b1') and swap sums to sum b1' first!
    dsimp [attenuateJoint]
    have hswap1 : ((vsN n).map fun a1 => ((vsN n).map fun b1' =>
        ((vsN n).map fun b0 => ((vsN n).map fun b1 =>
          w (A, a1, b0, b1) * (tkern n m q b0 B' * tkern n m q b1 b1')).sum).sum).sum).sum =
        ((vsN n).map fun b0 => (((vsN n).map fun a1 => ((vsN n).map fun b1 =>
          (2 * m) ^ n * w (A, a1, b0, b1)).sum).sum) * tkern n m q b0 B').sum := by
      -- For fixed a1, swap b1' with b0 and b1:
      have ha1_inner : ∀ a1 ∈ vsN n, ((vsN n).map fun b1' =>
          ((vsN n).map fun b0 => ((vsN n).map fun b1 =>
            w (A, a1, b0, b1) * (tkern n m q b0 B' * tkern n m q b1 b1')).sum).sum).sum =
          ((vsN n).map fun b0 => ((vsN n).map fun b1 =>
            ((2 * m) ^ n * w (A, a1, b0, b1)) * tkern n m q b0 B').sum).sum := by
        intro a1 ha1
        rw [sum_swap]
        apply sum_congr; intro b0 hb0
        rw [sum_swap]
        apply sum_congr; intro b1 hb1
        have hpull : ((vsN n).map fun b1' => w (A, a1, b0, b1) * (tkern n m q b0 B' * tkern n m q b1 b1')).sum =
            tkern n m q b0 B' * (w (A, a1, b0, b1) * ((vsN n).map fun b1' => tkern n m q b1 b1').sum) := by
          rw [← sum_map_mul_left, ← sum_map_mul_left]
          apply sum_congr; intro b1' _
          simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        rw [hpull, (hw_row A hA a1 ha1 b0 hb0 b1 hb1).1, Int.mul_comm]
      rw [sum_congr (vsN n) _ _ ha1_inner, sum_swap]
      apply sum_congr; intro b0 _
      have hmul_out : ∀ a1, ((vsN n).map fun b1 => ((2 * m) ^ n * w (A, a1, b0, b1)) * tkern n m q b0 B').sum =
          tkern n m q b0 B' * ((vsN n).map fun b1 => (2 * m) ^ n * w (A, a1, b0, b1)).sum := by
        intro a1; rw [← sum_map_mul_left]; apply sum_congr; intro b1 _; exact Int.mul_comm _ _
      simp only [hmul_out, sum_map_mul_left]
      exact Int.mul_comm _ _
    rw [hswap1]
    apply sum_congr; intro B hB
    rw [← hc (0, 2, 1) (by decide) A hA B hB]
    -- Show ((vsN n).map fun a1 => ((vsN n).map fun b1 => (2*m)^n * w (A, a1, B, b1)).sum).sum = (2*m)^n * cell (grid (vsN n)) w (0,2,1) A B
    have hcell_w : cell (grid (vsN n)) w (0, 2, 1) A B =
        ((vsN n).map fun a1 => ((vsN n).map fun b1 => w (A, a1, B, b1)).sum).sum := by
      unfold cell; rw [hcell_grid]
      have hb0_w : ∀ a0 a1, ((vsN n).map fun b0 => ((vsN n).map fun b1 =>
          w (a0, a1, b0, b1) * ind (0, 2, 1) A B (a0, a1, b0, b1)).sum).sum =
          if A = a0 then ((vsN n).map fun b1 => w (a0, a1, B, b1)).sum else 0 := by
        intro a0 a1
        by_cases hAa : A = a0
        · subst hAa
          have hi : ∀ b0 b1, w (A, a1, b0, b1) * ind (0, 2, 1) A B (A, a1, b0, b1) =
              if B = b0 then w (A, a1, b0, b1) else 0 := by
            intro b0 b1; unfold ind; dsimp [coord]; by_cases h : B = b0 <;> simp [h, eq_comm]
          simp only [hi]
          have hs : ∀ b0, ((vsN n).map fun b1 => if B = b0 then w (A, a1, b0, b1) else 0).sum =
              if B = b0 then ((vsN n).map fun b1 => w (A, a1, b0, b1)).sum else 0 := by
            intro b0; by_cases hBb : B = b0 <;> simp [hBb, sum_map_zero]
          simp only [hs, if_true]
          exact sum_ite (vsN n) (vsN_nodup n) B hB _
        · have hi : ∀ b0 b1, w (a0, a1, b0, b1) * ind (0, 2, 1) A B (a0, a1, b0, b1) = 0 := by
            intro b0 b1; unfold ind; simp [coord, Ne.symm hAa]
          simp only [hi, sum_map_zero, if_neg hAa]
      simp only [hb0_w]
      have ha1_w : ∀ a0, ((vsN n).map fun a1 => if A = a0 then ((vsN n).map fun b1 => w (a0, a1, B, b1)).sum else 0).sum =
          if A = a0 then ((vsN n).map fun a1 => ((vsN n).map fun b1 => w (a0, a1, B, b1)).sum).sum else 0 := by
        intro a0; by_cases hAa : A = a0 <;> simp [hAa, sum_map_zero]
      simp only [ha1_w]
      exact sum_ite (vsN n) (vsN_nodup n) A hA _
    rw [hcell_w]
    simp only [sum_map_mul_left, Int.mul_assoc]
  · -- Context (0, 3, 1): coord 0 = A (a0 = A), coord 3 = B' (b1' = B'), sum out b0'!
    unfold cell
    rw [hcell_grid]
    have hstep1 : ((vsN n).map fun a0 => ((vsN n).map fun a1 => ((vsN n).map fun b0' => ((vsN n).map fun b1' =>
        attenuateJoint n m q w (a0, a1, b0', b1') * ind (0, 3, 1) A B' (a0, a1, b0', b1')).sum).sum).sum).sum =
        ((vsN n).map fun a1 => ((vsN n).map fun b0' => attenuateJoint n m q w (A, a1, b0', B')).sum).sum := by
      have hb1_col : ∀ a0 a1 b0', ((vsN n).map fun b1' =>
          attenuateJoint n m q w (a0, a1, b0', b1') * ind (0, 3, 1) A B' (a0, a1, b0', b1')).sum =
          if A = a0 then attenuateJoint n m q w (a0, a1, b0', B') else 0 := by
        intro a0 a1 b0'
        by_cases hAa : A = a0
        · subst hAa
          have hi : ∀ b1', attenuateJoint n m q w (A, a1, b0', b1') * ind (0, 3, 1) A B' (A, a1, b0', b1') =
              if B' = b1' then attenuateJoint n m q w (A, a1, b0', b1') else 0 := by
            intro b1'; unfold ind; dsimp [coord]; by_cases h : B' = b1' <;> simp [h, eq_comm]
          simp only [hi, if_true]
          exact sum_ite (vsN n) (vsN_nodup n) B' hB' _
        · have hi : ∀ b1', attenuateJoint n m q w (a0, a1, b0', b1') * ind (0, 3, 1) A B' (a0, a1, b0', b1') = 0 := by
            intro b1'; unfold ind; simp [coord, Ne.symm hAa]
          simp only [hi, sum_map_zero, if_neg hAa]
      simp only [hb1_col]
      have hb0_out : ∀ a0 a1, ((vsN n).map fun b0' => if A = a0 then attenuateJoint n m q w (a0, a1, b0', B') else 0).sum =
          if A = a0 then ((vsN n).map fun b0' => attenuateJoint n m q w (a0, a1, b0', B')).sum else 0 := by
        intro a0 a1; by_cases hAa : A = a0 <;> simp [hAa, sum_map_zero]
      simp only [hb0_out]
      have ha1_out : ∀ a0, ((vsN n).map fun a1 => if A = a0 then ((vsN n).map fun b0' => attenuateJoint n m q w (a0, a1, b0', B')).sum else 0).sum =
          if A = a0 then ((vsN n).map fun a1 => ((vsN n).map fun b0' => attenuateJoint n m q w (a0, a1, b0', B')).sum).sum else 0 := by
        intro a0; by_cases hAa : A = a0 <;> simp [hAa, sum_map_zero]
      simp only [ha1_out]
      exact sum_ite (vsN n) (vsN_nodup n) A hA _
    rw [hstep1]
    dsimp [attenuateJoint]
    have hswap1 : ((vsN n).map fun a1 => ((vsN n).map fun b0' =>
        ((vsN n).map fun b0 => ((vsN n).map fun b1 =>
          w (A, a1, b0, b1) * (tkern n m q b0 b0' * tkern n m q b1 B')).sum).sum).sum).sum =
        ((vsN n).map fun b1 => (((vsN n).map fun a1 => ((vsN n).map fun b0 =>
          (2 * m) ^ n * w (A, a1, b0, b1)).sum).sum) * tkern n m q b1 B').sum := by
      have ha1_inner : ∀ a1 ∈ vsN n, ((vsN n).map fun b0' =>
          ((vsN n).map fun b0 => ((vsN n).map fun b1 =>
            w (A, a1, b0, b1) * (tkern n m q b0 b0' * tkern n m q b1 B')).sum).sum).sum =
          ((vsN n).map fun b1 => ((vsN n).map fun b0 =>
            ((2 * m) ^ n * w (A, a1, b0, b1)) * tkern n m q b1 B').sum).sum := by
        intro a1 ha1
        rw [sum_swap]
        have hswap_b : ((vsN n).map fun b0 => ((vsN n).map fun b0' => ((vsN n).map fun b1 =>
            w (A, a1, b0, b1) * (tkern n m q b0 b0' * tkern n m q b1 B')).sum).sum).sum =
            ((vsN n).map fun b0 => ((vsN n).map fun b1 => ((vsN n).map fun b0' =>
              w (A, a1, b0, b1) * (tkern n m q b0 b0' * tkern n m q b1 B')).sum).sum).sum := by
          apply sum_congr; intro b0 _; exact sum_swap _ _ _
        rw [hswap_b, sum_swap]
        apply sum_congr; intro b1 hb1
        apply sum_congr; intro b0 hb0
        have hpull : ((vsN n).map fun b0' => w (A, a1, b0, b1) * (tkern n m q b0 b0' * tkern n m q b1 B')).sum =
            tkern n m q b1 B' * (w (A, a1, b0, b1) * ((vsN n).map fun b0' => tkern n m q b0 b0').sum) := by
          rw [← sum_map_mul_left, ← sum_map_mul_left]
          apply sum_congr; intro b0' _
          simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        rw [hpull, (hw_row A hA a1 ha1 b0 hb0 b1 hb1).2, Int.mul_comm]
      rw [sum_congr (vsN n) _ _ ha1_inner, sum_swap]
      apply sum_congr; intro b1 _
      have hmul_out : ∀ a1, ((vsN n).map fun b0 => ((2 * m) ^ n * w (A, a1, b0, b1)) * tkern n m q b1 B').sum =
          tkern n m q b1 B' * ((vsN n).map fun b0 => (2 * m) ^ n * w (A, a1, b0, b1)).sum := by
        intro a1; rw [← sum_map_mul_left]; apply sum_congr; intro b0 _; exact Int.mul_comm _ _
      simp only [hmul_out, sum_map_mul_left]
      exact Int.mul_comm _ _
    rw [hswap1]
    apply sum_congr; intro B hB
    rw [← hc (0, 3, 1) (by decide) A hA B hB]
    have hcell_w : cell (grid (vsN n)) w (0, 3, 1) A B =
        ((vsN n).map fun a1 => ((vsN n).map fun b0 => w (A, a1, b0, B)).sum).sum := by
      unfold cell; rw [hcell_grid]
      have hb1_w : ∀ a0 a1 b0, ((vsN n).map fun b1 =>
          w (a0, a1, b0, b1) * ind (0, 3, 1) A B (a0, a1, b0, b1)).sum =
          if A = a0 then w (a0, a1, b0, B) else 0 := by
        intro a0 a1 b0
        by_cases hAa : A = a0
        · subst hAa
          have hi : ∀ b1, w (A, a1, b0, b1) * ind (0, 3, 1) A B (A, a1, b0, b1) =
              if B = b1 then w (A, a1, b0, b1) else 0 := by
            intro b1; unfold ind; dsimp [coord]; by_cases h : B = b1 <;> simp [h, eq_comm]
          simp only [hi, if_true]
          exact sum_ite (vsN n) (vsN_nodup n) B hB _
        · have hi : ∀ b1, w (a0, a1, b0, b1) * ind (0, 3, 1) A B (a0, a1, b0, b1) = 0 := by
            intro b1; unfold ind; simp [coord, Ne.symm hAa]
          simp only [hi, sum_map_zero, if_neg hAa]
      simp only [hb1_w]
      have hb0_w : ∀ a0 a1, ((vsN n).map fun b0 => if A = a0 then w (a0, a1, b0, B) else 0).sum =
          if A = a0 then ((vsN n).map fun b0 => w (a0, a1, b0, B)).sum else 0 := by
        intro a0 a1; by_cases hAa : A = a0 <;> simp [hAa, sum_map_zero]
      simp only [hb0_w]
      have ha1_w : ∀ a0, ((vsN n).map fun a1 => if A = a0 then ((vsN n).map fun b0 => w (a0, a1, b0, B)).sum else 0).sum =
          if A = a0 then ((vsN n).map fun a1 => ((vsN n).map fun b0 => w (a0, a1, b0, B)).sum).sum else 0 := by
        intro a0; by_cases hAa : A = a0 <;> simp [hAa, sum_map_zero]
      simp only [ha1_w]
      exact sum_ite (vsN n) (vsN_nodup n) A hA _
    rw [hcell_w]
    simp only [sum_map_mul_left, Int.mul_assoc]
  · -- Context (1, 2, 1): coord 1 = A (a1 = A), coord 2 = B' (b0' = B'), sum out b1'!
    unfold cell
    rw [hcell_grid]
    have hstep1 : ((vsN n).map fun a0 => ((vsN n).map fun a1 => ((vsN n).map fun b0' => ((vsN n).map fun b1' =>
        attenuateJoint n m q w (a0, a1, b0', b1') * ind (1, 2, 1) A B' (a0, a1, b0', b1')).sum).sum).sum).sum =
        ((vsN n).map fun a0 => ((vsN n).map fun b1' => attenuateJoint n m q w (a0, A, B', b1')).sum).sum := by
      apply sum_congr; intro a0 _
      have hb0_col : ∀ a1, ((vsN n).map fun b0' => ((vsN n).map fun b1' =>
          attenuateJoint n m q w (a0, a1, b0', b1') * ind (1, 2, 1) A B' (a0, a1, b0', b1')).sum).sum =
          if A = a1 then ((vsN n).map fun b1' => attenuateJoint n m q w (a0, a1, B', b1')).sum else 0 := by
        intro a1
        by_cases hAa : A = a1
        · subst hAa
          have hi : ∀ b0' b1', attenuateJoint n m q w (a0, A, b0', b1') * ind (1, 2, 1) A B' (a0, A, b0', b1') =
              if B' = b0' then attenuateJoint n m q w (a0, A, b0', b1') else 0 := by
            intro b0' b1'; unfold ind; dsimp [coord]; by_cases h : B' = b0' <;> simp [h, eq_comm]
          simp only [hi]
          have hs : ∀ b0', ((vsN n).map fun b1' => if B' = b0' then attenuateJoint n m q w (a0, A, b0', b1') else 0).sum =
              if B' = b0' then ((vsN n).map fun b1' => attenuateJoint n m q w (a0, A, b0', b1')).sum else 0 := by
            intro b0'; by_cases hBb : B' = b0' <;> simp [hBb, sum_map_zero]
          simp only [hs, if_true]
          exact sum_ite (vsN n) (vsN_nodup n) B' hB' _
        · have hi : ∀ b0' b1', attenuateJoint n m q w (a0, a1, b0', b1') * ind (1, 2, 1) A B' (a0, a1, b0', b1') = 0 := by
            intro b0' b1'; unfold ind; simp [coord, Ne.symm hAa]
          simp only [hi, sum_map_zero, if_neg hAa]
      simp only [hb0_col]
      exact sum_ite (vsN n) (vsN_nodup n) A hA _
    rw [hstep1]
    dsimp [attenuateJoint]
    have hswap1 : ((vsN n).map fun a0 => ((vsN n).map fun b1' =>
        ((vsN n).map fun b0 => ((vsN n).map fun b1 =>
          w (a0, A, b0, b1) * (tkern n m q b0 B' * tkern n m q b1 b1')).sum).sum).sum).sum =
        ((vsN n).map fun b0 => (((vsN n).map fun a0 => ((vsN n).map fun b1 =>
          (2 * m) ^ n * w (a0, A, b0, b1)).sum).sum) * tkern n m q b0 B').sum := by
      have ha0_inner : ∀ a0 ∈ vsN n, ((vsN n).map fun b1' =>
          ((vsN n).map fun b0 => ((vsN n).map fun b1 =>
            w (a0, A, b0, b1) * (tkern n m q b0 B' * tkern n m q b1 b1')).sum).sum).sum =
          ((vsN n).map fun b0 => ((vsN n).map fun b1 =>
            ((2 * m) ^ n * w (a0, A, b0, b1)) * tkern n m q b0 B').sum).sum := by
        intro a0 ha0
        rw [sum_swap]
        apply sum_congr; intro b0 hb0
        rw [sum_swap]
        apply sum_congr; intro b1 hb1
        have hpull : ((vsN n).map fun b1' => w (a0, A, b0, b1) * (tkern n m q b0 B' * tkern n m q b1 b1')).sum =
            tkern n m q b0 B' * (w (a0, A, b0, b1) * ((vsN n).map fun b1' => tkern n m q b1 b1').sum) := by
          rw [← sum_map_mul_left, ← sum_map_mul_left]
          apply sum_congr; intro b1' _
          simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        rw [hpull, (hw_row a0 ha0 A hA b0 hb0 b1 hb1).1, Int.mul_comm]
      rw [sum_congr (vsN n) _ _ ha0_inner, sum_swap]
      apply sum_congr; intro b0 _
      have hmul_out : ∀ a0, ((vsN n).map fun b1 => ((2 * m) ^ n * w (a0, A, b0, b1)) * tkern n m q b0 B').sum =
          tkern n m q b0 B' * ((vsN n).map fun b1 => (2 * m) ^ n * w (a0, A, b0, b1)).sum := by
        intro a0; rw [← sum_map_mul_left]; apply sum_congr; intro b1 _; exact Int.mul_comm _ _
      simp only [hmul_out, sum_map_mul_left]
      exact Int.mul_comm _ _
    rw [hswap1]
    apply sum_congr; intro B hB
    rw [← hc (1, 2, 1) (by decide) A hA B hB]
    have hcell_w : cell (grid (vsN n)) w (1, 2, 1) A B =
        ((vsN n).map fun a0 => ((vsN n).map fun b1 => w (a0, A, B, b1)).sum).sum := by
      unfold cell; rw [hcell_grid]
      apply sum_congr; intro a0 _
      have hb0_w : ∀ a1, ((vsN n).map fun b0 => ((vsN n).map fun b1 =>
          w (a0, a1, b0, b1) * ind (1, 2, 1) A B (a0, a1, b0, b1)).sum).sum =
          if A = a1 then ((vsN n).map fun b1 => w (a0, a1, B, b1)).sum else 0 := by
        intro a1
        by_cases hAa : A = a1
        · subst hAa
          have hi : ∀ b0 b1, w (a0, A, b0, b1) * ind (1, 2, 1) A B (a0, A, b0, b1) =
              if B = b0 then w (a0, A, b0, b1) else 0 := by
            intro b0 b1; unfold ind; dsimp [coord]; by_cases h : B = b0 <;> simp [h, eq_comm]
          simp only [hi]
          have hs : ∀ b0, ((vsN n).map fun b1 => if B = b0 then w (a0, A, b0, b1) else 0).sum =
              if B = b0 then ((vsN n).map fun b1 => w (a0, A, b0, b1)).sum else 0 := by
            intro b0; by_cases hBb : B = b0 <;> simp [hBb, sum_map_zero]
          simp only [hs, if_true]
          exact sum_ite (vsN n) (vsN_nodup n) B hB _
        · have hi : ∀ b0 b1, w (a0, a1, b0, b1) * ind (1, 2, 1) A B (a0, a1, b0, b1) = 0 := by
            intro b0 b1; unfold ind; simp [coord, Ne.symm hAa]
          simp only [hi, sum_map_zero, if_neg hAa]
      simp only [hb0_w]
      exact sum_ite (vsN n) (vsN_nodup n) A hA _
    rw [hcell_w]
    simp only [sum_map_mul_left, Int.mul_assoc]
  · -- Context (1, 3, -1): coord 1 = A (a1 = A), coord 3 = B' (b1' = B'), sum out b0'!
    unfold cell
    rw [hcell_grid]
    have hstep1 : ((vsN n).map fun a0 => ((vsN n).map fun a1 => ((vsN n).map fun b0' => ((vsN n).map fun b1' =>
        attenuateJoint n m q w (a0, a1, b0', b1') * ind (1, 3, -1) A B' (a0, a1, b0', b1')).sum).sum).sum).sum =
        ((vsN n).map fun a0 => ((vsN n).map fun b0' => attenuateJoint n m q w (a0, A, b0', B')).sum).sum := by
      apply sum_congr; intro a0 _
      have hb1_col : ∀ a1 b0', ((vsN n).map fun b1' =>
          attenuateJoint n m q w (a0, a1, b0', b1') * ind (1, 3, -1) A B' (a0, a1, b0', b1')).sum =
          if A = a1 then attenuateJoint n m q w (a0, a1, b0', B') else 0 := by
        intro a1 b0'
        by_cases hAa : A = a1
        · subst hAa
          have hi : ∀ b1', attenuateJoint n m q w (a0, A, b0', b1') * ind (1, 3, -1) A B' (a0, A, b0', b1') =
              if B' = b1' then attenuateJoint n m q w (a0, A, b0', b1') else 0 := by
            intro b1'; unfold ind; dsimp [coord]; by_cases h : B' = b1' <;> simp [h, eq_comm]
          simp only [hi, if_true]
          exact sum_ite (vsN n) (vsN_nodup n) B' hB' _
        · have hi : ∀ b1', attenuateJoint n m q w (a0, a1, b0', b1') * ind (1, 3, -1) A B' (a0, a1, b0', b1') = 0 := by
            intro b1'; unfold ind; simp [coord, Ne.symm hAa]
          simp only [hi, sum_map_zero, if_neg hAa]
      simp only [hb1_col]
      have hb0_out : ∀ a1, ((vsN n).map fun b0' => if A = a1 then attenuateJoint n m q w (a0, a1, b0', B') else 0).sum =
          if A = a1 then ((vsN n).map fun b0' => attenuateJoint n m q w (a0, a1, b0', B')).sum else 0 := by
        intro a1; by_cases hAa : A = a1 <;> simp [hAa, sum_map_zero]
      simp only [hb0_out]
      exact sum_ite (vsN n) (vsN_nodup n) A hA _
    rw [hstep1]
    dsimp [attenuateJoint]
    have hswap1 : ((vsN n).map fun a0 => ((vsN n).map fun b0' =>
        ((vsN n).map fun b0 => ((vsN n).map fun b1 =>
          w (a0, A, b0, b1) * (tkern n m q b0 b0' * tkern n m q b1 B')).sum).sum).sum).sum =
        ((vsN n).map fun b1 => (((vsN n).map fun a0 => ((vsN n).map fun b0 =>
          (2 * m) ^ n * w (a0, A, b0, b1)).sum).sum) * tkern n m q b1 B').sum := by
      have ha0_inner : ∀ a0 ∈ vsN n, ((vsN n).map fun b0' =>
          ((vsN n).map fun b0 => ((vsN n).map fun b1 =>
            w (a0, A, b0, b1) * (tkern n m q b0 b0' * tkern n m q b1 B')).sum).sum).sum =
          ((vsN n).map fun b1 => ((vsN n).map fun b0 =>
            ((2 * m) ^ n * w (a0, A, b0, b1)) * tkern n m q b1 B').sum).sum := by
        intro a0 ha0
        rw [sum_swap]
        have hswap_b : ((vsN n).map fun b0 => ((vsN n).map fun b0' => ((vsN n).map fun b1 =>
            w (a0, A, b0, b1) * (tkern n m q b0 b0' * tkern n m q b1 B')).sum).sum).sum =
            ((vsN n).map fun b0 => ((vsN n).map fun b1 => ((vsN n).map fun b0' =>
              w (a0, A, b0, b1) * (tkern n m q b0 b0' * tkern n m q b1 B')).sum).sum).sum := by
          apply sum_congr; intro b0 _; exact sum_swap _ _ _
        rw [hswap_b, sum_swap]
        apply sum_congr; intro b1 hb1
        apply sum_congr; intro b0 hb0
        have hpull : ((vsN n).map fun b0' => w (a0, A, b0, b1) * (tkern n m q b0 b0' * tkern n m q b1 B')).sum =
            tkern n m q b1 B' * (w (a0, A, b0, b1) * ((vsN n).map fun b0' => tkern n m q b0 b0').sum) := by
          rw [← sum_map_mul_left, ← sum_map_mul_left]
          apply sum_congr; intro b0' _
          simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        rw [hpull, (hw_row a0 ha0 A hA b0 hb0 b1 hb1).2, Int.mul_comm]
      rw [sum_congr (vsN n) _ _ ha0_inner, sum_swap]
      apply sum_congr; intro b1 _
      have hmul_out : ∀ a0, ((vsN n).map fun b0 => ((2 * m) ^ n * w (a0, A, b0, b1)) * tkern n m q b1 B').sum =
          tkern n m q b1 B' * ((vsN n).map fun b0 => (2 * m) ^ n * w (a0, A, b0, b1)).sum := by
        intro a0; rw [← sum_map_mul_left]; apply sum_congr; intro b0 _; exact Int.mul_comm _ _
      simp only [hmul_out, sum_map_mul_left]
      exact Int.mul_comm _ _
    rw [hswap1]
    apply sum_congr; intro B hB
    rw [← hc (1, 3, -1) (by decide) A hA B hB]
    have hcell_w : cell (grid (vsN n)) w (1, 3, -1) A B =
        ((vsN n).map fun a0 => ((vsN n).map fun b0 => w (a0, A, b0, B)).sum).sum := by
      unfold cell; rw [hcell_grid]
      apply sum_congr; intro a0 _
      have hb1_w : ∀ a1 b0, ((vsN n).map fun b1 =>
          w (a0, a1, b0, b1) * ind (1, 3, -1) A B (a0, a1, b0, b1)).sum =
          if A = a1 then w (a0, a1, b0, B) else 0 := by
        intro a1 b0
        by_cases hAa : A = a1
        · subst hAa
          have hi : ∀ b1, w (a0, A, b0, b1) * ind (1, 3, -1) A B (a0, A, b0, b1) =
              if B = b1 then w (a0, A, b0, b1) else 0 := by
            intro b1; unfold ind; dsimp [coord]; by_cases h : B = b1 <;> simp [h, eq_comm]
          simp only [hi, if_true]
          exact sum_ite (vsN n) (vsN_nodup n) B hB _
        · have hi : ∀ b1, w (a0, a1, b0, b1) * ind (1, 3, -1) A B (a0, a1, b0, b1) = 0 := by
            intro b1; unfold ind; simp [coord, Ne.symm hAa]
          simp only [hi, sum_map_zero, if_neg hAa]
      simp only [hb1_w]
      have hb0_w : ∀ a1, ((vsN n).map fun b0 => if A = a1 then w (a0, a1, b0, B) else 0).sum =
          if A = a1 then ((vsN n).map fun b0 => w (a0, a1, b0, B)).sum else 0 := by
        intro a1; by_cases hAa : A = a1 <;> simp [hAa, sum_map_zero]
      simp only [hb0_w]
      exact sum_ite (vsN n) (vsN_nodup n) A hA _
    rw [hcell_w]
    simp only [sum_map_mul_left, Int.mul_assoc]

/-- Corollary: every rational `c = p/d` with `0 ≤ p` and `3 p ≤ 2 d` (`0 < d`, i.e. `0 ≤ c ≤ 2/3`)
glues at four runs (`tabN 4 (96 d²) (96 d p)`, ratio `p/d`). -/
theorem attenuated_below_two_thirds_glues (d p : Int) (hp : 0 ≤ p) (hle : 3 * p ≤ 2 * d) :
    ∃ w : Z4 → Int, (∀ z ∈ grid (vsN 4), 0 ≤ w z) ∧
      ∀ k ∈ ctxs, ∀ a ∈ vsN 4, ∀ b ∈ vsN 4,
        cell (grid (vsN 4)) w k a b = tabN 4 (96 * d * d) (96 * d * p) k a b := by
  have h := attenuate_glues_tabN 4 6 4 (2 * d) (3 * p) (by omega) hle four_run_two_thirds_glues_tabN
  have e1 : 4 * 6 * (2 * d) * (2 * d) = 96 * d * d := by
    change 4 * 6 * (2 * d) * (2 * d) = (4 * 6 * (2 * 2)) * d * d
    have : Std.Associative (· * · : Int → Int → Int) := ⟨Int.mul_assoc⟩
    have : Std.Commutative (· * · : Int → Int → Int) := ⟨Int.mul_comm⟩
    ac_rfl
  have e2 : 4 * 4 * (3 * p) * (2 * d) = 96 * d * p := by
    change 4 * 4 * (3 * p) * (2 * d) = (4 * 4 * (3 * 2)) * d * p
    have : Std.Associative (· * · : Int → Int → Int) := ⟨Int.mul_assoc⟩
    have : Std.Commutative (· * · : Int → Int → Int) := ⟨Int.mul_comm⟩
    ac_rfl
  rw [e1, e2] at h
  exact h

end WitnessedDifference.TallyLadderFourRun
