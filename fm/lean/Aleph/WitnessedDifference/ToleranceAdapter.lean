/-!
# ToleranceAdapter: L1 pairwise marginal defect, fibre-mass repair, and tolerant context adaptation
Constructive Lean 4.33.0 core formalization (zero Mathlib, zero Classical.choice).
-/

namespace WitnessedDifference.ToleranceAdapter

def absRat (q : Int) : Int := if 0 ≤ q then q else -q

theorem absRat_nonneg (q : Int) : 0 ≤ absRat q := by
  dsimp [absRat]
  if h : 0 ≤ q then
    rw [if_pos h]; exact h
  else
    rw [if_neg h]; omega

theorem absRat_eq_zero_iff (q : Int) : absRat q = 0 ↔ q = 0 := by
  dsimp [absRat]
  if h : 0 ≤ q then
    rw [if_pos h]
  else
    rw [if_neg h]
    constructor <;> omega

theorem absRat_add_le (a b : Int) : absRat (a + b) ≤ absRat a + absRat b := by
  dsimp [absRat]
  if ha : 0 ≤ a then
    rw [if_pos ha]
    if hb : 0 ≤ b then
      rw [if_pos hb]
      have hab : 0 ≤ a + b := by omega
      rw [if_pos hab]
      exact Int.le_refl _
    else
      rw [if_neg hb]
      if hab : 0 ≤ a + b then
        rw [if_pos hab]; omega
      else
        rw [if_neg hab]; omega
  else
    rw [if_neg ha]
    if hb : 0 ≤ b then
      rw [if_pos hb]
      if hab : 0 ≤ a + b then
        rw [if_pos hab]; omega
      else
        rw [if_neg hab]; omega
    else
      rw [if_neg hb]
      have hab : ¬ (0 ≤ a + b) := by omega
      rw [if_neg hab]; omega

theorem absRat_neg_sub (a b : Int) : absRat (b - a) = absRat (a - b) := by
  dsimp [absRat]
  if h1 : 0 ≤ b - a then
    rw [if_pos h1]
    if h2 : 0 ≤ a - b then
      rw [if_pos h2]; omega
    else
      rw [if_neg h2]; omega
  else
    rw [if_neg h1]
    have h2 : 0 ≤ a - b := by omega
    rw [if_pos h2]; omega

structure Dist2 where
  p0 : Int
  p1 : Int
deriving DecidableEq, Repr

@[ext] theorem Dist2.ext {p q : Dist2} (h0 : p.p0 = q.p0) (h1 : p.p1 = q.p1) : p = q := by
  cases p; cases q; congr

def l1 (p q : Dist2) : Int :=
  absRat (p.p0 - q.p0) + absRat (p.p1 - q.p1)

def pairDefect (w : Bool → Dist2) (i j : Bool) : Int :=
  l1 (w i) (w j)

def IsTolerant (w : Bool → Dist2) (ε : Int) : Prop :=
  ∀ i j : Bool, pairDefect w i j ≤ ε

theorem pairDefect_nonneg (w : Bool → Dist2) (i j : Bool) :
    0 ≤ pairDefect w i j := by
  dsimp [pairDefect, l1]
  have h0 := absRat_nonneg ((w i).p0 - (w j).p0)
  have h1 := absRat_nonneg ((w i).p1 - (w j).p1)
  omega

theorem pairDefect_eq_zero_iff (w : Bool → Dist2) (i j : Bool) :
    pairDefect w i j = 0 ↔ w i = w j := by
  dsimp [pairDefect, l1]
  have h0 := absRat_nonneg ((w i).p0 - (w j).p0)
  have h1 := absRat_nonneg ((w i).p1 - (w j).p1)
  constructor
  · intro h
    have hz0 : absRat ((w i).p0 - (w j).p0) = 0 := by omega
    have hz1 : absRat ((w i).p1 - (w j).p1) = 0 := by omega
    rw [absRat_eq_zero_iff] at hz0 hz1
    ext <;> omega
  · intro h
    rw [h]
    have hz : absRat (0 : Int) = 0 := rfl
    simp [Int.sub_self, hz]

theorem isTolerant_zero_iff (w : Bool → Dist2) :
    IsTolerant w 0 ↔ ∀ i j : Bool, w i = w j := by
  constructor
  · intro h i j
    have hle := h i j
    have hge := pairDefect_nonneg w i j
    have heq : pairDefect w i j = 0 := by omega
    exact (pairDefect_eq_zero_iff w i j).mp heq
  · intro h i j
    have heq : pairDefect w i j = 0 := (pairDefect_eq_zero_iff w i j).mpr (h i j)
    omega

theorem IsTolerant_mono {w : Bool → Dist2} {ε1 ε2 : Int}
    (h : IsTolerant w ε1) (hle : ε1 ≤ ε2) : IsTolerant w ε2 := by
  intro i j
  have hij := h i j
  omega

structure Dist4 where
  p00 : Int
  p01 : Int
  p10 : Int
  p11 : Int
deriving DecidableEq, Repr

def marginal (P : Dist4) : Dist2 :=
  ⟨P.p00 + P.p01, P.p10 + P.p11⟩

def l1_4 (P Q : Dist4) : Int :=
  absRat (P.p00 - Q.p00) + absRat (P.p01 - Q.p01) +
  absRat (P.p10 - Q.p10) + absRat (P.p11 - Q.p11)

theorem marginal_sub (P Q : Dist4) :
    (marginal P).p0 - (marginal Q).p0 = (P.p00 - Q.p00) + (P.p01 - Q.p01) ∧
    (marginal P).p1 - (marginal Q).p1 = (P.p10 - Q.p10) + (P.p11 - Q.p11) := by
  constructor <;> (dsimp [marginal] <;> omega)

theorem l1_marginal_le (P Q : Dist4) :
    l1 (marginal P) (marginal Q) ≤ l1_4 P Q := by
  dsimp [l1, l1_4, marginal]
  have h0 : (P.p00 + P.p01) - (Q.p00 + Q.p01) = (P.p00 - Q.p00) + (P.p01 - Q.p01) := by omega
  have h1 : (P.p10 + P.p11) - (Q.p10 + Q.p11) = (P.p10 - Q.p10) + (P.p11 - Q.p11) := by omega
  rw [h0, h1]
  have ha0 := absRat_add_le (P.p00 - Q.p00) (P.p01 - Q.p01)
  have ha1 := absRat_add_le (P.p10 - Q.p10) (P.p11 - Q.p11)
  omega

theorem tolerant_of_within (w : Bool → Dist2) (ν : Dist2) (ε : Int)
    (h0 : l1 (w false) ν ≤ ε) (h1 : l1 (w true) ν ≤ ε) :
    pairDefect w false true ≤ 2 * ε := by
  dsimp [pairDefect, l1] at *
  have d0 : (w false).p0 - (w true).p0 = ((w false).p0 - ν.p0) + (ν.p0 - (w true).p0) := by omega
  have d1 : (w false).p1 - (w true).p1 = ((w false).p1 - ν.p1) + (ν.p1 - (w true).p1) := by omega
  rw [d0, d1]
  have t0 := absRat_add_le ((w false).p0 - ν.p0) (ν.p0 - (w true).p0)
  have t1 := absRat_add_le ((w false).p1 - ν.p1) (ν.p1 - (w true).p1)
  rw [absRat_neg_sub (w true).p0 ν.p0] at t0
  rw [absRat_neg_sub (w true).p1 ν.p1] at t1
  omega

def fibreMass (P : Dist4) : Dist2 := marginal P

theorem sum_fibreMass (P : Dist4) :
    (fibreMass P).p0 + (fibreMass P).p1 = P.p00 + P.p01 + P.p10 + P.p11 := by
  dsimp [fibreMass, marginal]; omega

def repairDist4 (P : Dist4) (ν : Dist2) : Dist4 :=
  ⟨P.p00 + (ν.p0 - (P.p00 + P.p01)), P.p01,
   P.p10 + (ν.p1 - (P.p10 + P.p11)), P.p11⟩

theorem repairWeight_nonneg (P : Dist4) (ν : Dist2)
    (hp01 : P.p01 ≤ ν.p0) (hp11 : P.p11 ≤ ν.p1) (h01 : 0 ≤ P.p01) (h11 : 0 ≤ P.p11) :
    0 ≤ (repairDist4 P ν).p00 ∧ 0 ≤ (repairDist4 P ν).p01 ∧
    0 ≤ (repairDist4 P ν).p10 ∧ 0 ≤ (repairDist4 P ν).p11 := by
  dsimp [repairDist4]; refine ⟨by omega, h01, by omega, h11⟩

theorem fibreMass_repair (P : Dist4) (ν : Dist2) :
    fibreMass (repairDist4 P ν) = ν := by
  ext <;> dsimp [fibreMass, marginal, repairDist4] <;> omega

theorem l1_repair (P : Dist4) (ν : Dist2) :
    l1_4 P (repairDist4 P ν) = l1 (fibreMass P) ν := by
  dsimp [l1_4, l1, fibreMass, marginal, repairDist4]
  have h1 : P.p00 - (P.p00 + (ν.p0 - (P.p00 + P.p01))) = (P.p00 + P.p01) - ν.p0 := by omega
  have h2 : P.p01 - P.p01 = 0 := by omega
  have h3 : P.p10 - (P.p10 + (ν.p1 - (P.p10 + P.p11))) = (P.p10 + P.p11) - ν.p1 := by omega
  have h4 : P.p11 - P.p11 = 0 := by omega
  have hz : absRat 0 = 0 := rfl
  rw [h1, h2, h3, h4, hz]
  omega

theorem marginal_transport (P : Dist4) (ν : Dist2) :
    marginal (repairDist4 P ν) = ν := fibreMass_repair P ν

theorem restrict_extend (ν : Dist2) :
    marginal ⟨ν.p0, 0, ν.p1, 0⟩ = ν := by
  ext <;> dsimp [marginal] <;> omega

/-- Cleared-denominator (×2) average marginal. -/
def avgMarginal (w : Bool → Dist2) : Dist2 :=
  ⟨(w false).p0 + (w true).p0, (w false).p1 + (w true).p1⟩

def scaleDist2 (d : Dist2) : Dist2 := ⟨2 * d.p0, 2 * d.p1⟩

theorem sum_avgMarginal (w : Bool → Dist2)
    (h0 : (w false).p0 + (w false).p1 = 1)
    (h1 : (w true).p0 + (w true).p1 = 1) :
    (avgMarginal w).p0 + (avgMarginal w).p1 = 2 := by
  dsimp [avgMarginal]; omega

theorem exists_repair (w : Bool → Dist2) :
    l1 (scaleDist2 (w false)) (avgMarginal w) + l1 (scaleDist2 (w true)) (avgMarginal w) =
      2 * pairDefect w false true := by
  dsimp [avgMarginal, scaleDist2, l1, pairDefect]
  have d0L : 2 * (w false).p0 - ((w false).p0 + (w true).p0) = (w false).p0 - (w true).p0 := by omega
  have d0R : 2 * (w true).p0 - ((w false).p0 + (w true).p0) = (w true).p0 - (w false).p0 := by omega
  have d1L : 2 * (w false).p1 - ((w false).p1 + (w true).p1) = (w false).p1 - (w true).p1 := by omega
  have d1R : 2 * (w true).p1 - ((w false).p1 + (w true).p1) = (w true).p1 - (w false).p1 := by omega
  rw [d0L, d0R, d1L, d1R, absRat_neg_sub (w false).p0 (w true).p0, absRat_neg_sub (w false).p1 (w true).p1]
  omega

theorem two_context_tolerance_iff (w : Bool → Dist2) (ε : Int) :
    2 * pairDefect w false true ≤ 2 * ε ↔
      l1 (scaleDist2 (w false)) (avgMarginal w) + l1 (scaleDist2 (w true)) (avgMarginal w) ≤ 2 * ε := by
  rw [exists_repair]

def adaptTol (w : Bool → Dist2) (ε : Int) : Sum Int (Bool → Dist2) :=
  if decide (pairDefect w false true ≤ ε) then Sum.inr w else Sum.inl (pairDefect w false true)

theorem adaptTol_eq_inr_iff (w : Bool → Dist2) (ε : Int) :
    adaptTol w ε = Sum.inr w ↔ pairDefect w false true ≤ ε := by
  dsimp [adaptTol]
  split
  · rename_i h
    constructor
    · intro _; exact of_decide_eq_true h
    · intro _; rfl
  · rename_i h
    constructor
    · intro hc; cases hc
    · intro hle; exact absurd (decide_eq_true hle) h

theorem adaptTol_succeeds_iff (w : Bool → Dist2) (ε : Int) :
    (∃ v, adaptTol w ε = Sum.inr v) ↔ pairDefect w false true ≤ ε := by
  dsimp [adaptTol]
  split
  · rename_i h
    constructor
    · intro _; exact of_decide_eq_true h
    · intro _; exact ⟨w, rfl⟩
  · rename_i h
    constructor
    · rintro ⟨_, hc⟩; cases hc
    · intro hle; exact absurd (decide_eq_true hle) h

theorem adaptTol_mono (w : Bool → Dist2) {ε1 ε2 : Int} (hle : ε1 ≤ ε2)
    (h1 : adaptTol w ε1 = Sum.inr w) :
    adaptTol w ε2 = Sum.inr w := by
  have hd := (adaptTol_eq_inr_iff w ε1).mp h1
  exact (adaptTol_eq_inr_iff w ε2).mpr (by omega)

theorem adaptTol_zero_iff_adapt (w : Bool → Dist2) :
    adaptTol w 0 = Sum.inr w ↔ w false = w true := by
  rw [adaptTol_eq_inr_iff]
  have hge := pairDefect_nonneg w false true
  constructor
  · intro hle
    have heq : pairDefect w false true = 0 := by omega
    exact (pairDefect_eq_zero_iff w false true).mp heq
  · intro h
    have heq : pairDefect w false true = 0 := (pairDefect_eq_zero_iff w false true).mpr h
    omega

theorem tolerant_adapter_signature (w : Bool → Dist2) (ε : Int) :
    (adaptTol w ε = Sum.inr w ∨ adaptTol w ε = Sum.inl (pairDefect w false true)) := by
  dsimp [adaptTol]
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

end WitnessedDifference.ToleranceAdapter
