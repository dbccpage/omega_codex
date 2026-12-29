/-
Recomposed into Aleph (Slice C, AuthorityEffect: None; not pushed).
Origin: fm/lean/Sciences/Physics/Quantum/ComponentQuantum.lean at dbccpage/omega_codex pin 5eb6fab6adefea30ec142e2a336baf157911a226.
Mechanical changes only: this banner and import rewriting to Aleph.Sciences.* where applicable.
-/
/-!
# Component quantum: finite matrix identities for DP-9, DP-8, DP-7

Lean-core statements for the finite algebraic parts of the derivation
proposals DP-9, DP-8 and DP-7 (`coda_wdp_derivations_20261006`) over cleared
integer denominators. Zero `Classical.choice`, AuthorityEffect: None.
-/
namespace WitnessedDifference.ComponentQuantum

set_option linter.unusedSimpArgs false

macro "int_ring" : tactic =>
  `(tactic| (simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.sub_eq_add_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
    Int.add_zero, Int.zero_add]; try omega))

/-! ## Integer `2×2` matrices -/

/-- An integer `2×2` matrix `[[a,b],[c,d]]`. -/
structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

namespace M2

def mul (x y : M2) : M2 :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
   x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩

def add (x y : M2) : M2 := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩

def neg (x : M2) : M2 := ⟨-x.a, -x.b, -x.c, -x.d⟩

def sub (x y : M2) : M2 := add x (neg y)

def smul (k : Int) (x : M2) : M2 := ⟨k * x.a, k * x.b, k * x.c, k * x.d⟩

def transpose (x : M2) : M2 := ⟨x.a, x.c, x.b, x.d⟩

def one : M2 := ⟨1, 0, 0, 1⟩

def zero : M2 := ⟨0, 0, 0, 0⟩

/-- Entry `(r, c)`, zero outside the table. -/
def entry (x : M2) : Nat → Nat → Int
  | 0, 0 => x.a
  | 0, 1 => x.b
  | 1, 0 => x.c
  | 1, 1 => x.d
  | _, _ => 0

end M2

/-- `Z = diag(1,-1)`. -/
def pauliZ : M2 := ⟨1, 0, 0, -1⟩

/-- `X = [[0,1],[1,0]]`. -/
def pauliX : M2 := ⟨0, 1, 1, 0⟩

/-- DP-9: `Z² = I`, `X² = I` and `ZX = -XZ`. -/
theorem pauli_relations :
    pauliZ.mul pauliZ = M2.one ∧ pauliX.mul pauliX = M2.one ∧
      pauliZ.mul pauliX = (pauliX.mul pauliZ).neg := by
  decide

/-- The one-carrier CHSH-shaped operator `A0B0 + A0B1 + A1B0 - A1B1`. -/
def chsh1 (A0 A1 B0 B1 : M2) : M2 :=
  ((A0.mul B0).add (A0.mul B1)).add ((A1.mul B0).sub (A1.mul B1))

/-- DP-9: with `A1 = -X` the operator is `2I + 2ZX`. -/
theorem single_qubit_minus_x :
    chsh1 pauliZ pauliX.neg pauliZ pauliX =
      (M2.smul 2 M2.one).add (M2.smul 2 (pauliZ.mul pauliX)) := by
  decide

/-- DP-9: with `A1 = X` the operator is `0`. -/
theorem single_qubit_plus_x :
    chsh1 pauliZ pauliX pauliZ pauliX = M2.zero := by
  decide

/-- DP-9: the `A1 = -X` operator is not symmetric. -/
theorem single_qubit_minus_x_not_symmetric :
    (chsh1 pauliZ pauliX.neg pauliZ pauliX).transpose ≠
      chsh1 pauliZ pauliX.neg pauliZ pauliX := by
  decide

/-! ## Integer `4×4` matrices as tables on indices below four -/

/-- A `4×4` integer table (entries outside `0..3` are ignored). -/
abbrev M4 := Nat → Nat → Int

/-- Equality on the index box `0..3 × 0..3`. -/
def M4.Eq (x y : M4) : Prop := ∀ i, i < 4 → ∀ j, j < 4 → x i j = y i j

instance (x y : M4) : Decidable (M4.Eq x y) := by
  unfold M4.Eq; exact inferInstance

def kron (x y : M2) : M4 := fun i j => x.entry (i / 2) (j / 2) * y.entry (i % 2) (j % 2)

def mul4 (x y : M4) : M4 := fun i j =>
  x i 0 * y 0 j + x i 1 * y 1 j + x i 2 * y 2 j + x i 3 * y 3 j

def add4 (x y : M4) : M4 := fun i j => x i j + y i j

def sub4 (x y : M4) : M4 := fun i j => x i j - y i j

def smul4 (k : Int) (x : M4) : M4 := fun i j => k * x i j

def transpose4 (x : M4) : M4 := fun i j => x j i

def one4 : M4 := fun i j => if i = j then 1 else 0

/-- `F0 = Z⊗I - I⊗Z`. -/
def sosF0 : M4 := sub4 (kron pauliZ M2.one) (kron M2.one pauliZ)

/-- `F1 = X⊗I - I⊗X`. -/
def sosF1 : M4 := sub4 (kron pauliX M2.one) (kron M2.one pauliX)

/-- `Bs = Z⊗Z + X⊗X`, the CHSH operator divided by `r = √2`. -/
def chshBs : M4 := add4 (kron pauliZ pauliZ) (kron pauliX pauliX)

/-- DP-9: the integer sum-of-squares identity
`F0² + F1² = 4I - 2(Z⊗Z + X⊗X)`. -/
theorem sos_identity :
    M4.Eq (add4 (mul4 sosF0 sosF0) (mul4 sosF1 sosF1))
      (sub4 (smul4 4 one4) (smul4 2 chshBs)) := by
  decide

/-- DP-9: `F0` and `F1` are symmetric. -/
theorem sos_factors_symmetric :
    M4.Eq (transpose4 sosF0) sosF0 ∧ M4.Eq (transpose4 sosF1) sosF1 := by
  decide

/-- The explicit table of `Bs`. -/
def bsTable : Nat → Nat → Int
  | 0, 0 => 1 | 0, 3 => 1 | 1, 1 => -1 | 1, 2 => 1
  | 2, 1 => 1 | 2, 2 => -1 | 3, 0 => 1 | 3, 3 => 1
  | _, _ => 0

/-- DP-9: `Bs` equals its explicit table. -/
theorem chshBs_table : M4.Eq chshBs bsTable := by decide

/-- The quadratic form of an integer table on `Int⁴`. -/
def quad4 (m : Nat → Nat → Int) (v : Nat → Int) : Int :=
  v 0 * (m 0 0 * v 0 + m 0 1 * v 1 + m 0 2 * v 2 + m 0 3 * v 3) +
  v 1 * (m 1 0 * v 0 + m 1 1 * v 1 + m 1 2 * v 2 + m 1 3 * v 3) +
  v 2 * (m 2 0 * v 0 + m 2 1 * v 1 + m 2 2 * v 2 + m 2 3 * v 3) +
  v 3 * (m 3 0 * v 0 + m 3 1 * v 1 + m 3 2 * v 2 + m 3 3 * v 3)

/-- The squared Euclidean norm on `Int⁴`. -/
def normSq4 (v : Nat → Int) : Int := v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 3 * v 3

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have h' : 0 ≤ -x := by omega
    have h2 := Int.mul_nonneg h' h'
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h2
    exact h2

/-- DP-9: the quadratic form of `Bs` is at most `2|v|²`. -/
theorem bs_quad_le (v : Nat → Int) : quad4 bsTable v ≤ 2 * normSq4 v := by
  have h1 := sq_nonneg (v 0 - v 3)
  have h2 := sq_nonneg (v 1 - v 2)
  have h3 := sq_nonneg (v 1)
  have h4 := sq_nonneg (v 2)
  have hdiff : 2 * normSq4 v - quad4 bsTable v =
      (v 0 - v 3) * (v 0 - v 3) + (v 1 - v 2) * (v 1 - v 2) +
      2 * (v 1 * v 1) + 2 * (v 2 * v 2) := by
    unfold quad4 normSq4 bsTable
    int_ring
  omega

/-- The vector `(1,0,0,1)`. -/
def bellVec : Nat → Int
  | 0 => 1 | 3 => 1 | _ => 0

/-- DP-9: equality at `v = (1,0,0,1)`: `vᵀBs v = 4 = 2|v|²`. -/
theorem bs_quad_bell : quad4 bsTable bellVec = 4 ∧ normSq4 bellVec = 2 := by
  decide

/-- `±1` sign of a Boolean outcome. -/
def sgn (b : Bool) : Int := if b then 1 else -1

/-- DP-9: every deterministic CHSH value is `2` or `-2`. -/
theorem deterministic_chsh :
    ∀ a0 a1 b0 b1 : Bool,
      sgn a0 * sgn b0 + sgn a0 * sgn b1 + sgn a1 * sgn b0 - sgn a1 * sgn b1 = 2 ∨
      sgn a0 * sgn b0 + sgn a0 * sgn b1 + sgn a1 * sgn b0 - sgn a1 * sgn b1 = -2 := by
  decide

/-- DP-9: no deterministic assignment satisfies the PR-box relation. -/
theorem pr_box_not_deterministic :
    ∀ a0 a1 b0 b1 : Bool,
      ¬ ((a0 ^^ b0) = (false && false) ∧ (a0 ^^ b1) = (false && true) ∧
         (a1 ^^ b0) = (true && false) ∧ (a1 ^^ b1) = (true && true)) := by
  decide

/-! ## DP-8: separating controls -/

/-- The transpose Choi matrix on dimension two (the swap). -/
def choiTranspose : Nat → Nat → Int
  | 0, 0 => 1 | 1, 2 => 1 | 2, 1 => 1 | 3, 3 => 1
  | _, _ => 0

/-- The vector `(0,1,-1,0)`. -/
def swapVec : Nat → Int
  | 1 => 1 | 2 => -1 | _ => 0

/-- DP-8: `vᵀ J_T v = -2`, so the transpose map is not completely positive. -/
theorem choi_transpose_negative : quad4 choiTranspose swapVec = -2 := by
  decide

/-- DP-8: `J_T` is symmetric and its trace over the output factor is `I₂`. -/
theorem choi_transpose_tp :
    M4.Eq (transpose4 choiTranspose) choiTranspose ∧
      (∀ i, i < 2 → ∀ j, j < 2 →
        choiTranspose (2 * i) (2 * j) + choiTranspose (2 * i + 1) (2 * j + 1) =
          if i = j then 1 else 0) := by
  decide

/-- DP-8 leading-minor trap: `diag(0,2,-1)` has trace one, leading minors
`0, 0, 0`, and value `-1` on `e3`. -/
theorem leading_minor_trap :
    (0 : Int) + 2 + -1 = 1 ∧ (0 : Int) = 0 ∧ (0 : Int) * 2 = 0 ∧
      (0 : Int) * 2 * -1 = 0 ∧ (1 : Int) * -1 * 1 = -1 := by
  decide

/-- The integer matrix `H` of the report. -/
def kraussH : Nat → Nat → Int
  | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => -1 | 0, 3 => 0
  | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 1
  | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => -1
  | 3, 0 => 0 | 3, 1 => -1 | 3, 2 => 1 | 3, 3 => 1
  | _, _ => 0

/-- DP-8: `HᵀH = 3I₄`. -/
theorem kraus_h_orthogonal :
    M4.Eq (mul4 (transpose4 kraussH) kraussH) (smul4 3 one4) := by
  decide

/-- DP-8: three copies of `H/3` are complete: `3·(HᵀH) = 9·I` entrywise. -/
theorem three_copies_complete :
    ∀ i, i < 4 → ∀ j, j < 4 →
      3 * mul4 (transpose4 kraussH) kraussH i j = 9 * one4 i j := by
  decide

theorem sq_mod_three (n : Nat) : n * n % 3 = 0 ∨ n * n % 3 = 1 := by
  rw [Nat.mul_mod]
  have : n % 3 < 3 := Nat.mod_lt _ (by decide)
  match n % 3, this with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide

theorem three_dvd_of_sq (n : Nat) (h : n * n % 3 = 0) : n % 3 = 0 := by
  rw [Nat.mul_mod] at h
  have : n % 3 < 3 := Nat.mod_lt _ (by decide)
  match hm : n % 3, this with
  | 0, _ => rfl
  | 1, _ => rw [hm] at h; contradiction
  | 2, _ => rw [hm] at h; contradiction

/-- DP-8: `3(a²+b²) = d²` forces `a = b = d = 0`. -/
theorem mod_three_descent :
    ∀ d a b : Nat, 3 * (a * a + b * b) = d * d → a = 0 ∧ b = 0 ∧ d = 0 := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro a b h
    if hd : d = 0 then
      subst hd
      have ha : a * a = 0 := by omega
      have hb : b * b = 0 := by omega
      exact ⟨by rcases Nat.mul_eq_zero.mp ha with h | h <;> exact h,
        by rcases Nat.mul_eq_zero.mp hb with h | h <;> exact h, rfl⟩
    else
      have h1 : d * d % 3 = 0 := by omega
      have h2 := three_dvd_of_sq d h1
      obtain ⟨e, he⟩ : ∃ e, d = 3 * e := ⟨d / 3, by omega⟩
      subst he
      have h3 : a * a + b * b = 3 * (e * e) := by
        have : 3 * (a * a + b * b) = 3 * (3 * (e * e)) := by
          rw [h]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        omega
      have ha := sq_mod_three a
      have hb := sq_mod_three b
      have ha0 : a * a % 3 = 0 := by omega
      have hb0 : b * b % 3 = 0 := by omega
      obtain ⟨a', rfl⟩ : ∃ a', a = 3 * a' :=
        ⟨a / 3, by have := three_dvd_of_sq a ha0; omega⟩
      obtain ⟨b', rfl⟩ : ∃ b', b = 3 * b' :=
        ⟨b / 3, by have := three_dvd_of_sq b hb0; omega⟩
      have h4 : 3 * (a' * a' + b' * b') = e * e := by
        have : 9 * (a' * a' + b' * b') = 3 * (e * e) := by
          rw [← h3]
          simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        omega
      have hlt : e < 3 * e := by omega
      obtain ⟨_, _, _⟩ := ih e hlt a' b' h4
      exact ⟨by omega, by omega, by omega⟩

/-! ## DP-7: exact envelope algebra -/

/-- DP-7: `4k(k+1) ≤ 6k²` for `k ≥ 2`. -/
theorem coefficient_relax (k : Nat) (hk : 2 ≤ k) : 4 * k * (k + 1) ≤ 6 * k * k := by
  have : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk
  simp only [Nat.mul_add, Nat.mul_assoc]
  omega

/-- DP-7: the comparison holds exactly for `k = 0` or `k ≥ 2`. -/
theorem coefficient_relax_iff (k : Nat) :
    4 * k * (k + 1) ≤ 6 * k * k ↔ k = 0 ∨ 2 ≤ k := by
  constructor
  · intro h
    match k with
    | 0 => exact Or.inl rfl
    | 1 => exact False.elim (by revert h; decide)
    | k' + 2 => exact Or.inr (by omega)
  · rintro (rfl | hk)
    · decide
    · exact coefficient_relax k hk

/-- DP-7: the comparison fails at `k = 1` (`8 > 6`). -/
theorem coefficient_relax_fails_at_one : ¬ (4 * 1 * (1 + 1) ≤ 6 * 1 * 1) := by
  decide

/-- DP-7: on `0 ≤ t`, `2ct ≤ ν`, the doubled envelope `2(νt - ct²)` is at least `νt`. -/
theorem half_slope_window (ν c t : Int) (ht : 0 ≤ t) (hw : 2 * c * t ≤ ν) :
    ν * t ≤ 2 * (ν * t - c * t * t) := by
  have hpos : 0 ≤ ν - 2 * c * t := by omega
  have hm := Int.mul_nonneg ht hpos
  have hexp : t * (ν - 2 * c * t) = 2 * (ν * t) - 2 * (c * t * t) - ν * t := by
    rw [Int.mul_sub, Int.mul_comm t ν]
    have h2 : t * (2 * c * t) = 2 * (c * t * t) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [h2]
    omega
  rw [Int.mul_sub]
  omega

/-- DP-7: the envelope is monotone on `s ≤ t`, `2ct ≤ ν`. -/
theorem envelope_monotone (ν c s t : Int) (hc : 0 ≤ c) (hst : s ≤ t)
    (hw : 2 * c * t ≤ ν) : ν * s - c * s * s ≤ ν * t - c * t * t := by
  have h1 : c * s ≤ c * t := Int.mul_le_mul_of_nonneg_left hst hc
  have hw' : 2 * (c * t) ≤ ν := by rw [← Int.mul_assoc]; exact hw
  have h2 := Int.mul_nonneg (show 0 ≤ t - s by omega)
    (show 0 ≤ ν - c * t - c * s by omega)
  have hexp : (t - s) * (ν - c * t - c * s) =
      (ν * t - c * t * t) - (ν * s - c * s * s) := by int_ring
  omega

/-- DP-7: the weak envelope at its vertex `2 c t* = ν` satisfies `2(ν t* - c t*²) = ν t*`. -/
theorem vertex_value (ν c t : Int) (hv : 2 * c * t = ν) :
    2 * (ν * t - c * t * t) = ν * t := by
  have h1 : 2 * (c * t * t) = (2 * c * t) * t := by int_ring
  rw [Int.mul_sub, h1, hv]
  omega

/-- DP-7: coefficient relaxation under certified bounds `0 ≤ g² ≤ G²` and
`0 ≤ K₁ ≤ K₂`: `νt - K₁g²t² ≥ νt - K₂G²t²`. -/
theorem envelope_relax (ν t K₁ K₂ g2 G2 : Int) (hK₁ : 0 ≤ K₁) (hK : K₁ ≤ K₂)
    (hg : 0 ≤ g2) (hG : g2 ≤ G2) :
    ν * t - K₂ * G2 * (t * t) ≤ ν * t - K₁ * g2 * (t * t) := by
  have hK₂ : 0 ≤ K₂ := by omega
  have h1 : K₁ * g2 ≤ K₂ * g2 := Int.mul_le_mul_of_nonneg_right hK hg
  have h2 : K₂ * g2 ≤ K₂ * G2 := Int.mul_le_mul_of_nonneg_left hG hK₂
  have htt := sq_nonneg t
  have h3 := Int.mul_le_mul_of_nonneg_right (Int.le_trans h1 h2) htt
  omega

/-- DP-7 replay, `k = 2`, cleared denominator `10000`: `200 - 24 = 176 = 11 * 16`. -/
theorem replay_k2 : (2 : Int) * 100 - 24 = 176 ∧
    176 * 625 = 11 * 10000 ∧
    (6 * 2 * 2 : Nat) = 24 ∧ (4 * 2 * (2 + 1) : Nat) = 24 ∧
    2 * (12 : Int) = 24 := by
  decide

/-- DP-7 replay, `k = 3`, cleared denominator `40000`: weak `346/40000 = 173/20000`, strong `352/40000 = 11/1250`. -/
theorem replay_k3 :
    (2 : Int) * 200 - 54 = 346 ∧
      346 * 20000 = 173 * 40000 ∧
      (2 : Int) * 200 - 48 = 352 ∧
      352 * 1250 = 11 * 40000 ∧
      (6 * 3 * 3 : Nat) = 54 ∧ (4 * 3 * (3 + 1) : Nat) = 48 := by
  decide

/-- DP-7: the rational sine enclosure comparison at `x = 1/50` over common denominator `750000`. -/
theorem sine_enclosure_comparison :
    (15000 : Int) - 1 = 14999 ∧
      (11 : Int) * 1200 = 13200 ∧ (13200 : Int) < 14999 := by
  decide

/-- `H = X⊗X + 100·(Z⊗I)` from the DP-7 full-incident-norm control. -/
def fieldControlH : M4 := add4 (kron pauliX pauliX) (smul4 100 (kron pauliZ M2.one))

/-- DP-7 control: `H² = 10001·I` (the terms anticommute). -/
theorem field_control_square :
    M4.Eq (mul4 fieldControlH fieldControlH) (smul4 10001 one4) := by
  decide

/-- DP-7 control: `9999² + 200² = 10001²`. -/
theorem correlated_control_normalization :
    9999 * 9999 + 200 * 200 = (10001 * 10001 : Nat) := by
  decide

/-- DP-7 control: the time-dependent return time `ε = 1/100` has `2ε - 24ε² > 0` and `1/100 < 1/24`. -/
theorem time_dependent_control :
    (2 : Int) * 100 - 24 = 176 ∧
      (0 : Int) < 176 ∧ (24 : Int) < 100 := by
  decide

end WitnessedDifference.ComponentQuantum
