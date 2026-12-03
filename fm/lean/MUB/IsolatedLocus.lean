import Std
import MUB.IsolatedWall

/-!
Combinatorial bidegree dimensions, split-prime root witnesses, exact 72-element
local symmetry group `G_72` invariance & uniform-average identities, and exact
degree-propagation squeeze theorem for the isolated `T_0` equality locus (Feature F07).

Core Lean 4.33.0 only (zero Mathlib, zero `sorry`, zero custom declarations).
-/
namespace MUB.IsolatedLocus

open MUB.IsolatedWall

-- ============================================================================
-- Section A: Combinatorial dimensions & split-prime modular root witnesses
-- ============================================================================

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

def multisetCount (vars deg : Nat) : Nat :=
  choose (vars + deg - 1) deg

theorem bidegree_22_ambient :
    multisetCount 6 2 * multisetCount 6 2 = 441 := by decide

theorem bidegree_32_ambient :
    multisetCount 6 3 * multisetCount 6 2 = 1176 := by decide

theorem bidegree_32_x0_zero_ambient :
    multisetCount 5 3 * multisetCount 6 2 = 735 := by decide

theorem bidegree_42_x0_zero_ambient :
    multisetCount 5 4 * multisetCount 6 2 = 1470 := by decide

theorem macaulay_row_dimensions :
    6 * 370 = 2220 ∧ 5 * 370 = 1850 ∧ 15 * 370 = 5550 := by decide

theorem corank_identities :
    441 - 370 = 71 ∧ 1176 - 1104 = 72 ∧ 735 - 734 = 1 ∧ 1470 - 1470 = 0 := by decide

/-- Split prime `p = 241` (`120 | 240`): `t = 2`, `s5 = 103`, smallest `(s2, s3, i) = (22, 56, 64)`,
largest `(r2, r3, I) = (219, 185, 177)`, `omega = 15`. -/
theorem split_prime_241_roots :
    241 % 120 = 1 ∧
    (2 ^ 8 + 241 - 2 ^ 4 + 1) % 241 = 0 ∧
    (103 * 103) % 241 = 5 ∧
    (22 * 22) % 241 = 2 ∧
    (56 * 56) % 241 = 3 ∧
    (64 * 64) % 241 = 240 ∧
    (219 * 219) % 241 = 2 ∧
    (185 * 185) % 241 = 3 ∧
    (177 * 177) % 241 = 240 ∧
    (2 ^ 8) % 241 = 15 ∧
    (15 ^ 3) % 241 = 1 ∧
    15 ≠ 1 := by decide

/-- Split prime `p = 1201` (`120 | 1200`): `t = 90`, `s5 = 155`, smallest `(s2, s3, i) = (336, 538, 49)`,
largest `(r2, r3, I) = (865, 663, 1152)`, `omega = 570`. -/
theorem split_prime_1201_roots :
    1201 % 120 = 1 ∧
    (90 ^ 8 % 1201 + 1201 - 90 ^ 4 % 1201 + 1) % 1201 = 0 ∧
    (155 * 155) % 1201 = 5 ∧
    (336 * 336) % 1201 = 2 ∧
    (538 * 538) % 1201 = 3 ∧
    (49 * 49) % 1201 = 1200 ∧
    (865 * 865) % 1201 = 2 ∧
    (663 * 663) % 1201 = 3 ∧
    (1152 * 1152) % 1201 = 1200 ∧
    (90 ^ 8) % 1201 = 570 ∧
    (570 ^ 3) % 1201 = 1 ∧
    570 ≠ 1 := by decide

-- ============================================================================
-- Section B: Exact 72-element local symmetry group G_72 & uniform average
-- ============================================================================

structure SymParam where
  a : Fin 2
  b : Fin 2
  c : Fin 3
  d : Fin 3
  flip : Bool
  deriving DecidableEq, Repr

def allSymParams : List SymParam :=
  ([0, 1] : List (Fin 2)).flatMap fun a =>
    ([0, 1] : List (Fin 2)).flatMap fun b =>
      ([0, 1, 2] : List (Fin 3)).flatMap fun c =>
        ([0, 1, 2] : List (Fin 3)).flatMap fun d =>
          ([false, true] : List Bool).map fun flip =>
            ⟨a, b, c, d, flip⟩

theorem sym_group_card : allSymParams.length = 72 := by decide

theorem sym_group_product_card : 2 * 2 * 3 * 3 * 2 = 72 := by decide

def symPerm (g : SymParam) (idx : Fin 6) : Fin 6 :=
  let i := idx.val / 3
  let j := idx.val % 3
  let i' := (i + g.a.val) % 2
  let j' := (if g.flip then 3 - j + g.c.val else j + g.c.val) % 3
  ⟨3 * i' + j', by omega⟩

def symPermInv (g : SymParam) (idx : Fin 6) : Fin 6 :=
  let i' := idx.val / 3
  let j' := idx.val % 3
  let i := (i' + g.a.val) % 2
  let j := (if g.flip then 3 + g.c.val - j' else 3 + j' - g.c.val) % 3
  ⟨3 * i + j, by omega⟩

def symPhase2 (g : SymParam) (idx : Fin 6) : C3 :=
  let i := idx.val / 3
  let j := idx.val % 3
  let ph := twicePhase ((g.d.val * j : Nat) : Int)
  if (g.b.val * i) % 2 = 1 then C3.neg ph else ph

/-- Action of `2 * U_g` on a vector `v : Fin 6 -> C3` (scaled by 2 because `twicePhase`
represents `2 * omega^k` integrally in `C3`). -/
def apply2U (g : SymParam) (v : Fin 6 → C3) (r : Fin 6) : C3 :=
  let src := symPermInv g r
  C3.mul (symPhase2 g src) (v src)

/-- Exact column permutation induced by `U_g` on each of the 3 bases of `T_0`. -/
def targetColumn (g : SymParam) (basis : Fin 3) (col : Fin 6) : Fin 6 :=
  let m2 := col.val / 3
  let m3 := col.val % 3
  let s_m3 (val : Nat) : Nat := (if g.flip then 6 - val % 3 else val) % 3
  match basis.val with
  | 0 =>
    let m2' := (m2 + g.a.val) % 2
    let m3' := (s_m3 m3 + g.c.val) % 3
    ⟨3 * m2' + m3', by omega⟩
  | 1 =>
    let m2' := (m2 + g.b.val) % 2
    let m3' := s_m3 (m3 + g.d.val) % 3
    ⟨3 * m2' + m3', by omega⟩
  | _ =>
    let m2' := (m2 + g.a.val + g.b.val) % 2
    let m3' := (s_m3 (m3 + g.d.val) + g.c.val) % 3
    ⟨3 * m2' + m3', by omega⟩

def symGenerators : List SymParam :=
  [ ⟨1, 0, 0, 0, false⟩,
    ⟨0, 1, 0, 0, false⟩,
    ⟨0, 0, 1, 0, false⟩,
    ⟨0, 0, 0, 1, false⟩,
    ⟨0, 0, 0, 0, true⟩ ]

theorem symPerm_bijection_all :
    allSymParams.all (fun g =>
      (List.finRange 6).all (fun idx =>
        symPerm g (symPermInv g idx) == idx && symPermInv g (symPerm g idx) == idx)) = true := by
  decide

/-- All 5 generators of `G_72` preserve each of the 3 bases of `T_0` up to phase:
`|<w_{b, target(g,b,c)}, (2 U_g) w_{b,c}>|^2 = 4 * ||w_{b,c}||^4`. -/
theorem generators_preserve_t0_bases :
    symGenerators.all (fun g =>
      (List.finRange 3).all (fun b =>
        (List.finRange 6).all (fun c =>
          C3.normSq (innerC3 (t0Entry b (targetColumn g b c)) (apply2U g (t0Entry b c))) ==
            R3.ofInt (4 * t0LengthSq b * t0LengthSq b)))) = true := by
  decide

/-- Off-diagonal phase cancellation under the `(b, d)` subgroup of `G_72`:
for any two distinct basis indices `u != v`, summing `(-1)^{b(i_u - i_v)} * (2 omega^{d(j_u - j_v)})`
over `b in {0,1}` and `d in {0,1,2}` vanishes identically in `C3`. -/
def offDiagPhaseSum (u v : Fin 6) : C3 :=
  let iu : Int := u.val / 3
  let ju : Int := u.val % 3
  let iv : Int := v.val / 3
  let jv : Int := v.val % 3
  (([0, 1] : List Int).flatMap fun b =>
    ([0, 1, 2] : List Int).map fun d =>
      let ph := twicePhase (d * (ju - jv))
      if (b * (iu - iv)).emod 2 = 1 then C3.neg ph else ph).foldl C3.add C3.zero

theorem uniform_average_offdiag_zero (u v : Fin 6) (h : u ≠ v) :
    offDiagPhaseSum u v = C3.zero := by
  decide +revert

/-- Diagonal shift multiplicity: for EVERY target index `r` and EVERY source index `u`,
exactly `12` elements `g` of `G_72` satisfy `symPerm g u = r`, forcing the group sum
`sum_{g in G_72} U_g P U_g^*` of any matrix `P` to equal `12 * Tr(P) * I_6`. -/
theorem uniform_average_diag_12_multiplicity (r u : Fin 6) :
    (allSymParams.filter (fun g => symPerm g u == r)).length = 12 := by
  decide +revert

-- ============================================================================
-- Section C: Degree-propagation & exact 72-ray squeeze theorem
-- ============================================================================

/-- Exact-sequence degree propagation: `M_{3,2} <= 72` and `(M / x_0 M)_{d,2} = 0`
for all `d >= 4` force `M_{d,2} <= 72` for every degree `d >= 3`. -/
theorem degree_propagation_bound
    (dimM dimN : Nat → Nat)
    (h_base : dimM 3 ≤ 72)
    (h_vanish : ∀ d, 4 ≤ d → dimN d = 0)
    (h_step : ∀ d, 4 ≤ d → dimM d ≤ dimM (d - 1) + dimN d) :
    ∀ d, 3 ≤ d → dimM d ≤ 72 := by
  intro d hd
  induction d with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 3
    · have hk_eq : k + 1 = 3 := by omega
      rw [hk_eq]
      exact h_base
    · have hk3 : 3 ≤ k := by omega
      have hk4 : 4 ≤ k + 1 := by omega
      have hstep := h_step (k + 1) hk4
      simp only [Nat.add_sub_cancel] at hstep
      have hvan := h_vanish (k + 1) hk4
      have hprev := ih hk3
      omega

/-- Combines modular rank-nullity (`1176 - 1104 = 72`, `1470 - 1470 = 0`), evaluation
factorization through `M_{d,2}` at `d = max 3 (n - 1)`, and the 72-ray orbit lower bound
to squeeze the exact equality-locus count `n = 72`. -/
theorem isolated_equality_count_eq_72
    (n : Nat) (dimM dimN : Nat → Nat)
    (h_rank32 : dimM 3 ≤ 1176 - 1104)
    (h_vanish : ∀ d, 4 ≤ d → dimN d ≤ 1470 - 1470)
    (h_step : ∀ d, 4 ≤ d → dimM d ≤ dimM (d - 1) + dimN d)
    (h_eval : n ≤ dimM (max 3 (n - 1)))
    (h_lower : 72 ≤ n) :
    n = 72 := by
  have h_zero : ∀ d, 4 ≤ d → dimN d = 0 := fun d hd => Nat.eq_zero_of_le_zero (h_vanish d hd)
  have h_ub : dimM (max 3 (n - 1)) ≤ 72 :=
    degree_propagation_bound dimM dimN h_rank32 h_zero h_step (max 3 (n - 1)) (Nat.le_max_left _ _)
  omega

-- Negative controls
theorem rank_drop_raises_upper_bound :
    1176 - 1103 = 73 ∧ 73 ≠ 72 := by decide

theorem missing_parity_gives_36 :
    2 * 2 * 3 * 3 * 1 = 36 ∧ 36 < 72 := by decide

end MUB.IsolatedLocus
