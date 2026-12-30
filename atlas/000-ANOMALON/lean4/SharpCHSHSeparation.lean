import Mathlib

open scoped BigOperators

universe u

namespace SharpCHSHSeparation

/-!
## 1. CHSH Behaviors, Total-Variation Distance, and the Classical Local Polytope
-/

abbrev Behavior (K : Type u) := Bool → Bool → Bool → Bool → K

-- Deterministic local strategy `(a0, a1, b0, b1)`: Alice outputs `a_x`, Bob outputs `b_y`.
abbrev DetStrat := Bool × Bool × Bool × Bool

def aliceOut (s : DetStrat) (x : Bool) : Bool :=
  if x then s.2.1 else s.1

def bobOut (s : DetStrat) (y : Bool) : Bool :=
  if y then s.2.2.2 else s.2.2.1

def chshPred (x y a b : Bool) : Bool :=
  (a != b) == (x && y)

section OrderedFieldCHSH

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def IsBehavior (P : Behavior K) : Prop :=
  (∀ x y a b, 0 ≤ P x y a b) ∧
  (∀ x y, ∑ a : Bool, ∑ b : Bool, P x y a b = 1)

def IsNoSignaling (P : Behavior K) : Prop :=
  (∀ x y₁ y₂ a, ∑ b : Bool, P x y₁ a b = ∑ b : Bool, P x y₂ a b) ∧
  (∀ x₁ x₂ y b, ∑ a : Bool, P x₁ y a b = ∑ a : Bool, P x₂ y a b)

def detBehavior (s : DetStrat) : Behavior K :=
  fun x y a b => if a = aliceOut s x ∧ b = bobOut s y then 1 else 0

def mixBehavior (w : DetStrat → K) : Behavior K :=
  fun x y a b => ∑ s : DetStrat, w s * detBehavior s x y a b

-- Polytope membership as convex combination of the 16 deterministic local vertices.
def IsLocalMixture (Q : Behavior K) : Prop :=
  ∃ w : DetStrat → K, (∀ s, 0 ≤ w s) ∧ (∑ s : DetStrat, w s = 1) ∧ Q = mixBehavior w

-- Arbitrary finite factorizable local hidden-variable model.
def IsFactorizableLHV (Q : Behavior K) : Prop :=
  ∃ (n : ℕ) (w : Fin n → K) (pA : Fin n → Bool → Bool → K) (pB : Fin n → Bool → Bool → K),
    (∀ i, 0 ≤ w i) ∧ (∑ i : Fin n, w i = 1) ∧
    (∀ i x a, 0 ≤ pA i x a) ∧ (∀ i x, pA i x false + pA i x true = 1) ∧
    (∀ i y b, 0 ≤ pB i y b) ∧ (∀ i y, pB i y false + pB i y true = 1) ∧
    ∀ x y a b, Q x y a b = ∑ i : Fin n, w i * (pA i x a * pB i y b)

def tvAt (P Q : Behavior K) (x y : Bool) : K :=
  (∑ a : Bool, ∑ b : Bool, |P x y a b - Q x y a b|) / 2

def maxTV (P Q : Behavior K) : K :=
  max (max (tvAt P Q false false) (tvAt P Q false true))
      (max (tvAt P Q true false)  (tvAt P Q true true))

def avgTV (P Q : Behavior K) : K :=
  (tvAt P Q false false + tvAt P Q false true + tvAt P Q true false + tvAt P Q true true) / 4

def chshWinAt (P : Behavior K) (x y : Bool) : K :=
  ∑ a : Bool, ∑ b : Bool, if chshPred x y a b then P x y a b else 0

def chshWin (P : Behavior K) : K :=
  chshWinAt P false false + chshWinAt P false true +
  chshWinAt P true false  + chshWinAt P true true

def chshCorrelator (P : Behavior K) (x y : Bool) : K :=
  P x y false false - P x y false true - P x y true false + P x y true true

def chshValue (P : Behavior K) : K :=
  chshCorrelator P false false + chshCorrelator P false true +
  chshCorrelator P true false  - chshCorrelator P true true

-- Basic properties of `tvAt`, `maxTV`, `avgTV`, and local behaviors.
theorem tvAt_nonneg (P Q : Behavior K) (x y : Bool) : 0 ≤ tvAt P Q x y := by
  unfold tvAt
  exact div_nonneg (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
    (by norm_num)

theorem tvAt_symm (P Q : Behavior K) (x y : Bool) : tvAt P Q x y = tvAt Q P x y := by
  unfold tvAt
  congr 1
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => abs_sub_comm _ _))

theorem tvAt_self (P : Behavior K) (x y : Bool) : tvAt P P x y = 0 := by
  simp [tvAt]

theorem tvAt_le_maxTV (P Q : Behavior K) (x y : Bool) : tvAt P Q x y ≤ maxTV P Q := by
  unfold maxTV
  cases x <;> cases y
  · exact le_trans (le_max_left _ _) (le_max_left _ _)
  · exact le_trans (le_max_right _ _) (le_max_left _ _)
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

theorem maxTV_le_iff (P Q : Behavior K) (d : K) :
    maxTV P Q ≤ d ↔ ∀ x y : Bool, tvAt P Q x y ≤ d := by
  simp only [maxTV, max_le_iff, Bool.forall_bool]
  tauto

theorem maxTV_nonneg (P Q : Behavior K) : 0 ≤ maxTV P Q :=
  le_trans (tvAt_nonneg P Q false false) (tvAt_le_maxTV P Q false false)

theorem maxTV_symm (P Q : Behavior K) : maxTV P Q = maxTV Q P := by
  simp only [maxTV, tvAt_symm]

theorem maxTV_self (P : Behavior K) : maxTV P P = 0 := by
  simp [maxTV, tvAt_self]

theorem avgTV_le_maxTV (P Q : Behavior K) : avgTV P Q ≤ maxTV P Q := by
  unfold avgTV
  have h00 := tvAt_le_maxTV P Q false false
  have h01 := tvAt_le_maxTV P Q false true
  have h10 := tvAt_le_maxTV P Q true false
  have h11 := tvAt_le_maxTV P Q true true
  linarith

theorem detBehavior_isBehavior (s : DetStrat) : IsBehavior (detBehavior (K := K) s) := by
  refine ⟨fun x y a b => by dsimp [detBehavior]; split_ifs <;> norm_num, fun x y => ?_⟩
  rcases s with ⟨a0, a1, b0, b1⟩
  cases x <;> cases y <;> cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;>
    simp [detBehavior, aliceOut, bobOut, Fintype.sum_bool]

theorem detBehavior_isNoSignaling (s : DetStrat) : IsNoSignaling (detBehavior (K := K) s) := by
  constructor
  · intro x y₁ y₂ a
    rcases s with ⟨a0, a1, b0, b1⟩
    cases x <;> cases y₁ <;> cases y₂ <;> cases a <;> cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;>
      simp [detBehavior, aliceOut, bobOut, Fintype.sum_bool]
  · intro x₁ x₂ y b
    rcases s with ⟨a0, a1, b0, b1⟩
    cases x₁ <;> cases x₂ <;> cases y <;> cases b <;> cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;>
      simp [detBehavior, aliceOut, bobOut, Fintype.sum_bool]

theorem isLocalMixture_isBehavior {Q : Behavior K} (hQ : IsLocalMixture Q) : IsBehavior Q := by
  rcases hQ with ⟨w, hw, hsum, rfl⟩
  refine ⟨fun x y a b => Finset.sum_nonneg (fun s _ => mul_nonneg (hw s)
      ((detBehavior_isBehavior s).1 x y a b)), fun x y => ?_⟩
  unfold mixBehavior
  calc ∑ a : Bool, ∑ b : Bool, ∑ s : DetStrat, w s * detBehavior s x y a b
      = ∑ a : Bool, ∑ s : DetStrat, ∑ b : Bool, w s * detBehavior s x y a b := by
        refine Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ s : DetStrat, ∑ a : Bool, ∑ b : Bool, w s * detBehavior s x y a b := Finset.sum_comm
    _ = ∑ s : DetStrat, w s * (∑ a : Bool, ∑ b : Bool, detBehavior s x y a b) := by
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => by rw [Finset.mul_sum])
    _ = ∑ s : DetStrat, w s := by
        refine Finset.sum_congr rfl (fun s _ => by rw [(detBehavior_isBehavior s).2 x y, mul_one])
    _ = 1 := hsum

theorem isLocalMixture_isNoSignaling {Q : Behavior K} (hQ : IsLocalMixture Q) : IsNoSignaling Q := by
  rcases hQ with ⟨w, _, _, rfl⟩
  constructor
  · intro x y₁ y₂ a
    unfold mixBehavior
    rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset Bool))]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [← Finset.mul_sum, ← Finset.mul_sum, (detBehavior_isNoSignaling s).1 x y₁ y₂ a]
  · intro x₁ x₂ y b
    unfold mixBehavior
    rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset Bool))]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [← Finset.mul_sum, ← Finset.mul_sum, (detBehavior_isNoSignaling s).2 x₁ x₂ y b]

-- Constructive Fine equivalence: 16-vertex local polytope ↔ arbitrary finite factorizable LHV.
private def detStratOfFin16 (k : Fin 16) : DetStrat :=
  (decide (k.val / 8 % 2 = 1), decide (k.val / 4 % 2 = 1),
   decide (k.val / 2 % 2 = 1), decide (k.val % 2 = 1))

private def fin16OfDetStrat (s : DetStrat) : Fin 16 :=
  ⟨(if s.1 then 8 else 0) + (if s.2.1 then 4 else 0) +
   (if s.2.2.1 then 2 else 0) + (if s.2.2.2 then 1 else 0),
   by cases s.1 <;> cases s.2.1 <;> cases s.2.2.1 <;> cases s.2.2.2 <;> decide⟩

private def fin16EquivDetStrat : Fin 16 ≃ DetStrat where
  toFun := detStratOfFin16
  invFun := fin16OfDetStrat
  left_inv k := by
    fin_cases k <;> rfl
  right_inv s := by
    rcases s with ⟨a0, a1, b0, b1⟩
    cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> rfl

theorem isLocalMixture_iff_isFactorizableLHV (Q : Behavior K) :
    IsLocalMixture Q ↔ IsFactorizableLHV Q := by
  constructor
  · rintro ⟨w, hw, hsum, rfl⟩
    refine ⟨16, fun i => w (fin16EquivDetStrat i),
      fun i x a => if a = aliceOut (fin16EquivDetStrat i) x then 1 else 0,
      fun i y b => if b = bobOut (fin16EquivDetStrat i) y then 1 else 0,
      fun i => hw (fin16EquivDetStrat i), ?_,
      fun _ _ _ => by split_ifs <;> norm_num,
      fun i x => by cases aliceOut (fin16EquivDetStrat i) x <;> norm_num,
      fun _ _ _ => by split_ifs <;> norm_num,
      fun i y => by cases bobOut (fin16EquivDetStrat i) y <;> norm_num,
      fun x y a b => ?_⟩
    · exact (Fintype.sum_equiv fin16EquivDetStrat _ w (fun _ => rfl)).trans hsum
    · unfold mixBehavior
      refine (Fintype.sum_equiv fin16EquivDetStrat _ _ (fun i => ?_)).symm
      dsimp only [detBehavior]
      by_cases hA : a = aliceOut (fin16EquivDetStrat i) x <;>
      by_cases hB : b = bobOut (fin16EquivDetStrat i) y <;>
        simp [hA, hB]
  · rintro ⟨n, w, pA, pB, hw, hsum, hpA0, hpA1, hpB0, hpB1, hQ⟩
    let wStrat : DetStrat → K := fun s =>
      ∑ i : Fin n, w i * (pA i false s.1 * pA i true s.2.1 * pB i false s.2.2.1 * pB i true s.2.2.2)
    refine ⟨wStrat, fun s => Finset.sum_nonneg (fun i _ =>
      mul_nonneg (hw i) (mul_nonneg (mul_nonneg (mul_nonneg (hpA0 i false s.1)
        (hpA0 i true s.2.1)) (hpB0 i false s.2.2.1)) (hpB0 i true s.2.2.2))), ?_, ?_⟩
    · unfold wStrat
      rw [Finset.sum_comm]
      calc ∑ i : Fin n, ∑ s : DetStrat,
              w i * (pA i false s.1 * pA i true s.2.1 * pB i false s.2.2.1 * pB i true s.2.2.2)
          = ∑ i : Fin n, w i * 1 := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [← Finset.mul_sum]
            congr 1
            simp only [Fintype.sum_prod_type, Fintype.sum_bool]
            have hA0 := hpA1 i false
            have hA1 := hpA1 i true
            have hB0 := hpB1 i false
            have hB1 := hpB1 i true
            calc (pA i false true * pA i true true * pB i false true * pB i true true +
                    pA i false true * pA i true true * pB i false true * pB i true false +
                  (pA i false true * pA i true true * pB i false false * pB i true true +
                    pA i false true * pA i true true * pB i false false * pB i true false) +
                  (pA i false true * pA i true false * pB i false true * pB i true true +
                    pA i false true * pA i true false * pB i false true * pB i true false +
                  (pA i false true * pA i true false * pB i false false * pB i true true +
                    pA i false true * pA i true false * pB i false false * pB i true false))) +
                 (pA i false false * pA i true true * pB i false true * pB i true true +
                    pA i false false * pA i true true * pB i false true * pB i true false +
                  (pA i false false * pA i true true * pB i false false * pB i true true +
                    pA i false false * pA i true true * pB i false false * pB i true false) +
                  (pA i false false * pA i true false * pB i false true * pB i true true +
                    pA i false false * pA i true false * pB i false true * pB i true false +
                  (pA i false false * pA i true false * pB i false false * pB i true true +
                    pA i false false * pA i true false * pB i false false * pB i true false)))
                = (pA i false false + pA i false true) * (pA i true false + pA i true true) *
                  (pB i false false + pB i false true) * (pB i true false + pB i true true) := by ring
              _ = 1 := by rw [hA0, hA1, hB0, hB1]; ring
        _ = 1 := by simpa using hsum
    · funext x y a b
      rw [hQ x y a b]
      unfold mixBehavior wStrat
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hfactor : ∀ s : DetStrat,
          w i * (pA i false s.1 * pA i true s.2.1 * pB i false s.2.2.1 * pB i true s.2.2.2) *
            detBehavior s x y a b =
          w i * (pA i false s.1 * pA i true s.2.1 * pB i false s.2.2.1 * pB i true s.2.2.2 *
            detBehavior s x y a b) := fun _ => by ring
      simp_rw [hfactor, ← Finset.mul_sum]
      congr 1
      have hA0 := hpA1 i false
      have hA1 := hpA1 i true
      have hB0 := hpB1 i false
      have hB1 := hpB1 i true
      cases x <;> cases y <;> cases a <;> cases b <;>
        (simp only [Fintype.sum_prod_type, Fintype.sum_bool, detBehavior, aliceOut, bobOut,
          ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, and_self, and_false, false_and,
          mul_one, mul_zero, add_zero, zero_add]
         linear_combination
           -(pA i false _ * pB i false _ * hA1 + pA i false _ * pB i false _ * hB1)
           <|>
         (first
          | (calc pA i false false * pB i false false
                = pA i false false * (pA i true false + pA i true true) *
                  pB i false false * (pB i true false + pB i true true) := by rw [hA1, hB1]; ring
              _ = _ := by ring)
          | (calc pA i false false * pB i false true
                = pA i false false * (pA i true false + pA i true true) *
                  pB i false true * (pB i true false + pB i true true) := by rw [hA1, hB1]; ring
              _ = _ := by ring)
          | (calc pA i false true * pB i false false
                = pA i false true * (pA i true false + pA i true true) *
                  pB i false false * (pB i true false + pB i true true) := by rw [hA1, hB1]; ring
              _ = _ := by ring)
          | (calc pA i false true * pB i false true
                = pA i false true * (pA i true false + pA i true true) *
                  pB i false true * (pB i true false + pB i true true) := by rw [hA1, hB1]; ring
              _ = _ := by ring)
          | (calc pA i false false * pB i true false
                = pA i false false * (pA i true false + pA i true true) *
                  (pB i false false + pB i false true) * pB i true false := by rw [hA1, hB0]; ring
              _ = _ := by ring)
          | (calc pA i false false * pB i true true
                = pA i false false * (pA i true false + pA i true true) *
                  (pB i false false + pB i false true) * pB i true true := by rw [hA1, hB0]; ring
              _ = _ := by ring)
          | (calc pA i false true * pB i true false
                = pA i false true * (pA i true false + pA i true true) *
                  (pB i false false + pB i false true) * pB i true false := by rw [hA1, hB0]; ring
              _ = _ := by ring)
          | (calc pA i false true * pB i true true
                = pA i false true * (pA i true false + pA i true true) *
                  (pB i false false + pB i false true) * pB i true true := by rw [hA1, hB0]; ring
              _ = _ := by ring)
          | (calc pA i true false * pB i false false
                = (pA i false false + pA i false true) * pA i true false *
                  pB i false false * (pB i true false + pB i true true) := by rw [hA0, hB1]; ring
              _ = _ := by ring)
          | (calc pA i true false * pB i false true
                = (pA i false false + pA i false true) * pA i true false *
                  pB i false true * (pB i true false + pB i true true) := by rw [hA0, hB1]; ring
              _ = _ := by ring)
          | (calc pA i true true * pB i false false
                = (pA i false false + pA i false true) * pA i true true *
                  pB i false false * (pB i true false + pB i true true) := by rw [hA0, hB1]; ring
              _ = _ := by ring)
          | (calc pA i true true * pB i false true
                = (pA i false false + pA i false true) * pA i true true *
                  pB i false true * (pB i true false + pB i true true) := by rw [hA0, hB1]; ring
              _ = _ := by ring)
          | (calc pA i true false * pB i true false
                = (pA i false false + pA i false true) * pA i true false *
                  (pB i false false + pB i false true) * pB i true false := by rw [hA0, hB0]; ring
              _ = _ := by ring)
          | (calc pA i true false * pB i true true
                = (pA i false false + pA i false true) * pA i true false *
                  (pB i false false + pB i false true) * pB i true true := by rw [hA0, hB0]; ring
              _ = _ := by ring)
          | (calc pA i true true * pB i true false
                = (pA i false false + pA i false true) * pA i true true *
                  (pB i false false + pB i false true) * pB i true false := by rw [hA0, hB0]; ring
              _ = _ := by ring)
          | (calc pA i true true * pB i true true
                = (pA i false false + pA i false true) * pA i true true *
                  (pB i false false + pB i false true) * pB i true true := by rw [hA0, hB0]; ring
              _ = _ := by ring)))

/-!
## 2. Universal CHSH Lower Bound and No-Signaling Lower Bound
-/

theorem chshValue_eq_two_mul_chshWin_sub_four {P : Behavior K} (hP : IsBehavior P) :
    chshValue P = 2 * chshWin P - 4 := by
  have h00 : P false false false false + P false false false true +
      P false false true false + P false false true true = 1 := by
    have h := hP.2 false false; simp only [Fintype.sum_bool] at h; linarith
  have h01 : P false true false false + P false true false true +
      P false true true false + P false true true true = 1 := by
    have h := hP.2 false true; simp only [Fintype.sum_bool] at h; linarith
  have h10 : P true false false false + P true false false true +
      P true false true false + P true false true true = 1 := by
    have h := hP.2 true false; simp only [Fintype.sum_bool] at h; linarith
  have h11 : P true true false false + P true true false true +
      P true true true false + P true true true true = 1 := by
    have h := hP.2 true true; simp only [Fintype.sum_bool] at h; linarith
  unfold chshValue chshCorrelator chshWin chshWinAt
  simp only [Fintype.sum_bool, chshPred, Bool.and_false, Bool.and_true, Bool.false_and,
    Bool.bne_self_eq_false, bne, beq_self_eq_true, Bool.true_beq, Bool.false_beq,
    Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true, add_zero, zero_add]
  linarith

-- Every one of the 16 deterministic local vertices has `chshWin ∈ {1, 3}`.
theorem chshWin_detBehavior_eq_one_or_three (s : DetStrat) :
    chshWin (detBehavior (K := K) s) = 1 ∨ chshWin (detBehavior (K := K) s) = 3 := by
  rcases s with ⟨a0, a1, b0, b1⟩
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;>
    (simp only [chshWin, chshWinAt, detBehavior, aliceOut, bobOut, chshPred,
       Fintype.sum_bool, Bool.and_false, Bool.and_true, Bool.false_and,
       bne, beq_self_eq_true, Bool.true_beq, Bool.false_beq, Bool.not_false, Bool.not_true,
       Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, and_self, and_false, false_and,
       add_zero, zero_add]
     first | left; norm_num | right; norm_num)

theorem chshWin_mixBehavior (w : DetStrat → K) :
    chshWin (mixBehavior w) = ∑ s : DetStrat, w s * chshWin (detBehavior s) := by
  have hat : ∀ x y : Bool,
      chshWinAt (mixBehavior w) x y = ∑ s : DetStrat, w s * chshWinAt (detBehavior s) x y := by
    intro x y
    unfold chshWinAt mixBehavior
    have hite : ∀ a b : Bool,
        (if chshPred x y a b = true then ∑ s : DetStrat, w s * detBehavior s x y a b else 0) =
        ∑ s : DetStrat, w s * (if chshPred x y a b = true then detBehavior s x y a b else 0) := by
      intro a b
      by_cases h : chshPred x y a b = true
      · simp [h]
      · simp [h]
    simp_rw [hite]
    calc ∑ a : Bool, ∑ b : Bool, ∑ s : DetStrat,
            w s * (if chshPred x y a b = true then detBehavior s x y a b else 0)
        = ∑ a : Bool, ∑ s : DetStrat, ∑ b : Bool,
            w s * (if chshPred x y a b = true then detBehavior s x y a b else 0) := by
          refine Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ s : DetStrat, ∑ a : Bool, ∑ b : Bool,
            w s * (if chshPred x y a b = true then detBehavior s x y a b else 0) := Finset.sum_comm
      _ = ∑ s : DetStrat, w s * (∑ a : Bool, ∑ b : Bool,
            if chshPred x y a b = true then detBehavior s x y a b else 0) := by
          refine Finset.sum_congr rfl (fun s _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun _ _ => by rw [Finset.mul_sum])
  unfold chshWin
  rw [hat false false, hat false true, hat true false, hat true true,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun s _ => by ring)

theorem chshWin_local_bounds {Q : Behavior K} (hQ : IsLocalMixture Q) :
    1 ≤ chshWin Q ∧ chshWin Q ≤ 3 := by
  rcases hQ with ⟨w, hw, hsum, rfl⟩
  rw [chshWin_mixBehavior]
  constructor
  · calc (1 : K) = ∑ s : DetStrat, w s * 1 := by simpa using hsum.symm
      _ ≤ ∑ s : DetStrat, w s * chshWin (detBehavior s) := by
        refine Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left ?_ (hw s))
        rcases chshWin_detBehavior_eq_one_or_three (K := K) s with h1 | h3
        · rw [h1]
        · rw [h3]; norm_num
  · calc ∑ s : DetStrat, w s * chshWin (detBehavior s)
        ≤ ∑ s : DetStrat, w s * 3 := by
          refine Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left ?_ (hw s))
          rcases chshWin_detBehavior_eq_one_or_three (K := K) s with h1 | h3
          · rw [h1]; norm_num
          · rw [h3]
      _ = 3 := by rw [← Finset.sum_mul, hsum, one_mul]

theorem abs_chshWinAt_sub_le_tvAt {P Q : Behavior K} (hP : IsBehavior P) (hQ : IsBehavior Q)
    (x y : Bool) :
    |chshWinAt P x y - chshWinAt Q x y| ≤ tvAt P Q x y := by
  have hsumP : P x y false false + P x y false true + P x y true false + P x y true true = 1 := by
    have h := hP.2 x y; simp only [Fintype.sum_bool] at h; linarith
  have hsumQ : Q x y false false + Q x y false true + Q x y true false + Q x y true true = 1 := by
    have h := hQ.2 x y; simp only [Fintype.sum_bool] at h; linarith
  let d00 := P x y false false - Q x y false false
  let d01 := P x y false true  - Q x y false true
  let d10 := P x y true  false - Q x y true  false
  let d11 := P x y true  true  - Q x y true  true
  have hzero : d00 + d01 + d10 + d11 = 0 := by dsimp only [d00, d01, d10, d11]; linarith
  have htv : tvAt P Q x y = (|d00| + |d01| + |d10| + |d11|) / 2 := by
    unfold tvAt; simp only [Fintype.sum_bool]; dsimp only [d00, d01, d10, d11]; ring
  rw [htv]
  cases hx : x <;> cases hy : y
  · have hw : chshWinAt P false false - chshWinAt Q false false = d00 + d11 := by
      unfold chshWinAt; simp only [Fintype.sum_bool, chshPred, Bool.and_false, bne,
        Bool.false_beq, Bool.true_beq, Bool.not_false, Bool.not_true, ↓reduceIte,
        Bool.false_eq_true, add_zero, zero_add]; dsimp only [d00, d11, hx, hy]; ring
    rw [hw]
    have h1 : |d00 + d11| ≤ |d00| + |d11| := abs_add_le d00 d11
    have h2 : |d00 + d11| ≤ |d01| + |d10| := by
      have heq : d00 + d11 = -(d01 + d10) := by linarith
      rw [heq, abs_neg]; exact abs_add_le d01 d10
    linarith
  · have hw : chshWinAt P false true - chshWinAt Q false true = d00 + d11 := by
      unfold chshWinAt; simp only [Fintype.sum_bool, chshPred, Bool.false_and, bne,
        Bool.false_beq, Bool.true_beq, Bool.not_false, Bool.not_true, ↓reduceIte,
        Bool.false_eq_true, add_zero, zero_add]; dsimp only [d00, d11, hx, hy]; ring
    rw [hw]
    have h1 : |d00 + d11| ≤ |d00| + |d11| := abs_add_le d00 d11
    have h2 : |d00 + d11| ≤ |d01| + |d10| := by
      have heq : d00 + d11 = -(d01 + d10) := by linarith
      rw [heq, abs_neg]; exact abs_add_le d01 d10
    linarith
  · have hw : chshWinAt P true false - chshWinAt Q true false = d00 + d11 := by
      unfold chshWinAt; simp only [Fintype.sum_bool, chshPred, Bool.and_false, bne,
        Bool.false_beq, Bool.true_beq, Bool.not_false, Bool.not_true, ↓reduceIte,
        Bool.false_eq_true, add_zero, zero_add]; dsimp only [d00, d11, hx, hy]; ring
    rw [hw]
    have h1 : |d00 + d11| ≤ |d00| + |d11| := abs_add_le d00 d11
    have h2 : |d00 + d11| ≤ |d01| + |d10| := by
      have heq : d00 + d11 = -(d01 + d10) := by linarith
      rw [heq, abs_neg]; exact abs_add_le d01 d10
    linarith
  · have hw : chshWinAt P true true - chshWinAt Q true true = d01 + d10 := by
      unfold chshWinAt; simp only [Fintype.sum_bool, chshPred, Bool.and_true, bne,
        Bool.false_beq, Bool.true_beq, Bool.not_false, Bool.not_true, ↓reduceIte,
        Bool.false_eq_true, add_zero, zero_add]; dsimp only [d01, d10, hx, hy]; ring
    rw [hw]
    have h1 : |d01 + d10| ≤ |d01| + |d10| := abs_add_le d01 d10
    have h2 : |d01 + d10| ≤ |d00| + |d11| := by
      have heq : d01 + d10 = -(d00 + d11) := by linarith
      rw [heq, abs_neg]; exact abs_add_le d00 d11
    linarith

-- Principal Theorem 1: Universal lower bounds on BOTH `avgTV` and `maxTV` from CHSH violation.
theorem chsh_avgTV_lower_bound {P Q : Behavior K} (hP : IsBehavior P) (hQ : IsLocalMixture Q) :
    (chshWin P - 3) / 4 ≤ avgTV P Q ∧ (1 - chshWin P) / 4 ≤ avgTV P Q := by
  have hQb := isLocalMixture_isBehavior hQ
  rcases chshWin_local_bounds hQ with ⟨hQ1, hQ3⟩
  have h00 := abs_chshWinAt_sub_le_tvAt hP hQb false false
  have h01 := abs_chshWinAt_sub_le_tvAt hP hQb false true
  have h10 := abs_chshWinAt_sub_le_tvAt hP hQb true false
  have h11 := abs_chshWinAt_sub_le_tvAt hP hQb true true
  have h00' := abs_le.mp h00
  have h01' := abs_le.mp h01
  have h10' := abs_le.mp h10
  have h11' := abs_le.mp h11
  unfold avgTV chshWin at *
  constructor <;> linarith

theorem chsh_maxTV_lower_bound {P Q : Behavior K} (hP : IsBehavior P) (hQ : IsLocalMixture Q) :
    (chshWin P - 3) / 4 ≤ maxTV P Q ∧ (1 - chshWin P) / 4 ≤ maxTV P Q := by
  rcases chsh_avgTV_lower_bound hP hQ with ⟨h1, h2⟩
  exact ⟨le_trans h1 (avgTV_le_maxTV P Q), le_trans h2 (avgTV_le_maxTV P Q)⟩

theorem chsh_maxTV_lower_bound_factorizable {P Q : Behavior K}
    (hP : IsBehavior P) (hQ : IsFactorizableLHV Q) :
    (chshWin P - 3) / 4 ≤ maxTV P Q ∧ (1 - chshWin P) / 4 ≤ maxTV P Q :=
  chsh_maxTV_lower_bound hP ((isLocalMixture_iff_isFactorizableLHV Q).mpr hQ)

theorem chsh_value_maxTV_lower_bound {P Q : Behavior K}
    (hP : IsBehavior P) (hQ : IsLocalMixture Q) :
    (chshValue P - 2) / 8 ≤ maxTV P Q := by
  have h1 := (chsh_maxTV_lower_bound hP hQ).1
  rw [chshValue_eq_two_mul_chshWin_sub_four hP]
  linarith

-- No-signaling lower bound: every local behavior obeys no-signaling, so signaling forces `maxTV > 0`.
theorem signaling_alice_lower_bound {P Q : Behavior K} (hP : IsBehavior P) (hQ : IsLocalMixture Q)
    (x y₁ y₂ a : Bool) :
    |(∑ b : Bool, P x y₁ a b) - (∑ b : Bool, P x y₂ a b)| / 2 ≤ maxTV P Q := by
  have hQb := isLocalMixture_isBehavior hQ
  have hns := (isLocalMixture_isNoSignaling hQ).1 x y₁ y₂ a
  have hmarg : ∀ y : Bool, |(∑ b : Bool, P x y a b) - (∑ b : Bool, Q x y a b)| ≤ tvAt P Q x y := by
    intro y
    have hsumP : P x y false false + P x y false true + P x y true false + P x y true true = 1 := by
      have h := hP.2 x y; simp only [Fintype.sum_bool] at h; linarith
    have hsumQ : Q x y false false + Q x y false true + Q x y true false + Q x y true true = 1 := by
      have h := hQb.2 x y; simp only [Fintype.sum_bool] at h; linarith
    let d00 := P x y false false - Q x y false false
    let d01 := P x y false true  - Q x y false true
    let d10 := P x y true  false - Q x y true  false
    let d11 := P x y true  true  - Q x y true  true
    have hzero : d00 + d01 + d10 + d11 = 0 := by dsimp only [d00, d01, d10, d11]; linarith
    have htv : tvAt P Q x y = (|d00| + |d01| + |d10| + |d11|) / 2 := by
      unfold tvAt; simp only [Fintype.sum_bool]; dsimp only [d00, d01, d10, d11]; ring
    rw [htv]
    cases a
    · have hsub : (∑ b : Bool, P x y false b) - (∑ b : Bool, Q x y false b) = d00 + d01 := by
        simp only [Fintype.sum_bool]; dsimp only [d00, d01]; ring
      rw [hsub]
      have h1 : |d00 + d01| ≤ |d00| + |d01| := abs_add_le d00 d01
      have h2 : |d00 + d01| ≤ |d10| + |d11| := by
        have heq : d00 + d01 = -(d10 + d11) := by linarith
        rw [heq, abs_neg]; exact abs_add_le d10 d11
      linarith
    · have hsub : (∑ b : Bool, P x y true b) - (∑ b : Bool, Q x y true b) = d10 + d11 := by
        simp only [Fintype.sum_bool]; dsimp only [d10, d11]; ring
      rw [hsub]
      have h1 : |d10 + d11| ≤ |d10| + |d11| := abs_add_le d10 d11
      have h2 : |d10 + d11| ≤ |d00| + |d01| := by
        have heq : d10 + d11 = -(d00 + d01) := by linarith
        rw [heq, abs_neg]; exact abs_add_le d00 d01
      linarith
  have htri : |(∑ b : Bool, P x y₁ a b) - (∑ b : Bool, P x y₂ a b)| ≤
      |(∑ b : Bool, P x y₁ a b) - (∑ b : Bool, Q x y₁ a b)| +
      |(∑ b : Bool, P x y₂ a b) - (∑ b : Bool, Q x y₂ a b)| := by
    have heq : (∑ b : Bool, P x y₁ a b) - (∑ b : Bool, P x y₂ a b) =
        ((∑ b : Bool, P x y₁ a b) - (∑ b : Bool, Q x y₁ a b)) +
        -((∑ b : Bool, P x y₂ a b) - (∑ b : Bool, Q x y₂ a b)) := by rw [hns]; ring
    rw [heq]
    exact (abs_add_le _ _).trans (by rw [abs_neg])
  have h1 := le_trans (hmarg y₁) (tvAt_le_maxTV P Q x y₁)
  have h2 := le_trans (hmarg y₂) (tvAt_le_maxTV P Q x y₂)
  linarith

/-!
## 3. Exact Attainment for ALL Balanced CHSH Tables (Universal Family Theorem)
-/

def balancedChsh (p : Bool → Bool → K) : Behavior K :=
  fun x y a b => if chshPred x y a b then p x y / 2 else (1 - p x y) / 2

def isoChsh (p : K) : Behavior K :=
  balancedChsh (fun _ _ => p)

theorem balancedChsh_isBehavior {p : Bool → Bool → K}
    (hp : ∀ x y, 0 ≤ p x y ∧ p x y ≤ 1) : IsBehavior (balancedChsh p) := by
  refine ⟨fun x y a b => ?_, fun x y => ?_⟩
  · dsimp only [balancedChsh]
    split_ifs
    · exact div_nonneg (hp x y).1 (by norm_num)
    · exact div_nonneg (by linarith [(hp x y).2]) (by norm_num)
  · cases x <;> cases y <;>
      (simp only [balancedChsh, Fintype.sum_bool, chshPred, Bool.and_false, Bool.and_true,
         Bool.false_and, bne, Bool.false_beq, Bool.true_beq, Bool.not_false, Bool.not_true,
         ↓reduceIte, Bool.false_eq_true]
       ring)

theorem balancedChsh_isNoSignaling (p : Bool → Bool → K) : IsNoSignaling (balancedChsh p) := by
  constructor
  · intro x y₁ y₂ a
    cases x <;> cases y₁ <;> cases y₂ <;> cases a <;>
      (simp only [balancedChsh, Fintype.sum_bool, chshPred, Bool.and_false, Bool.and_true,
         Bool.false_and, bne, Bool.false_beq, Bool.true_beq, Bool.not_false, Bool.not_true,
         ↓reduceIte, Bool.false_eq_true]
       ring)
  · intro x₁ x₂ y b
    cases x₁ <;> cases x₂ <;> cases y <;> cases b <;>
      (simp only [balancedChsh, Fintype.sum_bool, chshPred, Bool.and_false, Bool.and_true,
         Bool.false_and, bne, Bool.false_beq, Bool.true_beq, Bool.not_false, Bool.not_true,
         ↓reduceIte, Bool.false_eq_true]
       ring)

theorem chshWin_balancedChsh (p : Bool → Bool → K) :
    chshWin (balancedChsh p) =
      p false false + p false true + p true false + p true true := by
  unfold chshWin chshWinAt balancedChsh
  simp only [Fintype.sum_bool, chshPred, Bool.and_false, Bool.and_true, Bool.false_and,
    bne, Bool.false_beq, Bool.true_beq, Bool.not_false, Bool.not_true, ↓reduceIte,
    Bool.false_eq_true, add_zero, zero_add]
  ring

-- Explicit 8-vertex convex mixture attaining the exact CHSH lower bound for ANY `W(p) ≥ 3`.
def optMixWeights (p : Bool → Bool → K) : DetStrat → K :=
  let δ := (p false false + p false true + p true false + p true true - 3) / 4
  fun
  | (false, true,  true,  false) => (1 - p false false + δ) / 2
  | (true,  false, false, true)  => (1 - p false false + δ) / 2
  | (false, false, false, true)  => (1 - p false true  + δ) / 2
  | (true,  true,  true,  false) => (1 - p false true  + δ) / 2
  | (false, true,  false, false) => (1 - p true  false + δ) / 2
  | (true,  false, true,  true)  => (1 - p true  false + δ) / 2
  | (false, false, false, false) => (1 - p true  true  + δ) / 2
  | (true,  true,  true,  true)  => (1 - p true  true  + δ) / 2
  | _                            => 0

-- Explicit 8-vertex convex mixture attaining the exact anti-CHSH lower bound for ANY `W(p) ≤ 1`.
def antiMixWeights (p : Bool → Bool → K) : DetStrat → K :=
  let δ := (1 - (p false false + p false true + p true false + p true true)) / 4
  fun
  | (false, true,  false, true)  => (p false false + δ) / 2
  | (true,  false, true,  false) => (p false false + δ) / 2
  | (false, false, true,  false) => (p false true  + δ) / 2
  | (true,  true,  false, true)  => (p false true  + δ) / 2
  | (true,  false, false, false) => (p true  false + δ) / 2
  | (false, true,  true,  true)  => (p true  false + δ) / 2
  | (false, false, true,  true)  => (p true  true  + δ) / 2
  | (true,  true,  false, false) => (p true  true  + δ) / 2
  | _                            => 0

theorem optMixWeights_isLocalMixture {p : Bool → Bool → K}
    (hp1 : ∀ x y, p x y ≤ 1)
    (hW : 3 ≤ p false false + p false true + p true false + p true true) :
    IsLocalMixture (mixBehavior (optMixWeights p)) := by
  refine ⟨optMixWeights p, fun s => ?_, ?_, rfl⟩
  · rcases s with ⟨a0, a1, b0, b1⟩
    have hδ : 0 ≤ (p false false + p false true + p true false + p true true - 3) / 4 := by linarith
    cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;>
      (dsimp only [optMixWeights]; first | exact le_rfl | linarith [hp1 false false, hp1 false true, hp1 true false, hp1 true true])
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, optMixWeights]
    ring

theorem mixBehavior_optMixWeights_eq (p : Bool → Bool → K) :
    let δ := (p false false + p false true + p true false + p true true - 3) / 4
    mixBehavior (optMixWeights p) = balancedChsh (fun x y => p x y - δ) := by
  funext x y a b
  cases x <;> cases y <;> cases a <;> cases b <;>
    (simp only [mixBehavior, detBehavior, aliceOut, bobOut, Fintype.sum_prod_type,
       Fintype.sum_bool, optMixWeights, balancedChsh, chshPred, Bool.and_false, Bool.and_true,
       Bool.false_and, bne, Bool.false_beq, Bool.true_beq, Bool.not_false, Bool.not_true,
       Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, and_self, and_false, false_and,
       mul_one, mul_zero, zero_mul, add_zero, zero_add]
     ring)

-- Principal Theorem 2: Exact max-TV and avg-TV distance for ALL balanced CHSH tables with `W(p) ≥ 3`.
theorem balancedChsh_sharp_separation {p : Bool → Bool → K}
    (hp : ∀ x y, 0 ≤ p x y ∧ p x y ≤ 1)
    (hW : 3 ≤ p false false + p false true + p true false + p true true) :
    let P := balancedChsh p
    let Q := mixBehavior (optMixWeights p)
    let δ := (p false false + p false true + p true false + p true true - 3) / 4
    IsLocalMixture Q ∧
    (∀ x y : Bool, tvAt P Q x y = δ) ∧
    maxTV P Q = δ ∧
    avgTV P Q = δ ∧
    (∀ Q' : Behavior K, IsLocalMixture Q' → δ ≤ maxTV P Q') ∧
    (∀ Q' : Behavior K, IsFactorizableLHV Q' → δ ≤ maxTV P Q') ∧
    IsLeast { d : K | ∃ Q' : Behavior K, IsLocalMixture Q' ∧ maxTV P Q' = d } δ := by
  let P := balancedChsh p
  let Q := mixBehavior (optMixWeights p)
  let δ := (p false false + p false true + p true false + p true true - 3) / 4
  have hδ : 0 ≤ δ := by dsimp only [δ]; linarith
  have hQloc : IsLocalMixture Q := optMixWeights_isLocalMixture (fun x y => (hp x y).2) hW
  have hQeq : Q = balancedChsh (fun x y => p x y - δ) := mixBehavior_optMixWeights_eq p
  have htv : ∀ x y : Bool, tvAt P Q x y = δ := by
    intro x y
    rw [hQeq]
    unfold tvAt P balancedChsh
    cases x <;> cases y <;>
      (simp only [Fintype.sum_bool, chshPred, Bool.and_false, Bool.and_true, Bool.false_and,
         bne, Bool.false_beq, Bool.true_beq, Bool.not_false, Bool.not_true, ↓reduceIte,
         Bool.false_eq_true]
       have hpos : p _ _ / 2 - (p _ _ - δ) / 2 = δ / 2 := by ring
       have hneg : (1 - p _ _) / 2 - (1 - (p _ _ - δ)) / 2 = -(δ / 2) := by ring
       rw [hpos, hneg, abs_neg, abs_of_nonneg (by linarith : 0 ≤ δ / 2)]
       ring)
  have hmax : maxTV P Q = δ := by
    simp only [maxTV, htv, max_self]
  have havg : avgTV P Q = δ := by
    unfold avgTV; rw [htv, htv, htv, htv]; ring
  have hlb : ∀ Q' : Behavior K, IsLocalMixture Q' → δ ≤ maxTV P Q' := by
    intro Q' hQ'
    have h := (chsh_maxTV_lower_bound (balancedChsh_isBehavior hp) hQ').1
    rwa [chshWin_balancedChsh] at h
  have hlb_f : ∀ Q' : Behavior K, IsFactorizableLHV Q' → δ ≤ maxTV P Q' :=
    fun Q' hQ' => hlb Q' ((isLocalMixture_iff_isFactorizableLHV Q').mpr hQ')
  refine ⟨hQloc, htv, hmax, havg, hlb, hlb_f, ⟨Q, hQloc, hmax⟩, ?_⟩
  rintro d ⟨Q', hQ', rfl⟩
  exact hlb Q' hQ'

-- Dual exact separation for anti-CHSH tables (`W(p) ≤ 1`) and locality for isotropic `1/4 ≤ p ≤ 3/4`.
theorem antiMixWeights_isLocalMixture {p : Bool → Bool → K}
    (hp0 : ∀ x y, 0 ≤ p x y)
    (hW : p false false + p false true + p true false + p true true ≤ 1) :
    IsLocalMixture (mixBehavior (antiMixWeights p)) := by
  refine ⟨antiMixWeights p, fun s => ?_, ?_, rfl⟩
  · rcases s with ⟨a0, a1, b0, b1⟩
    have hδ : 0 ≤ (1 - (p false false + p false true + p true false + p true true)) / 4 := by linarith
    cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;>
      (dsimp only [antiMixWeights]; first | exact le_rfl | linarith [hp0 false false, hp0 false true, hp0 true false, hp0 true true])
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, antiMixWeights]
    ring

theorem mixBehavior_antiMixWeights_eq (p : Bool → Bool → K) :
    let δ := (1 - (p false false + p false true + p true false + p true true)) / 4
    mixBehavior (antiMixWeights p) = balancedChsh (fun x y => p x y + δ) := by
  funext x y a b
  cases x <;> cases y <;> cases a <;> cases b <;>
    (simp only [mixBehavior, detBehavior, aliceOut, bobOut, Fintype.sum_prod_type,
       Fintype.sum_bool, antiMixWeights, balancedChsh, chshPred, Bool.and_false, Bool.and_true,
       Bool.false_and, bne, Bool.false_beq, Bool.true_beq, Bool.not_false, Bool.not_true,
       Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, and_self, and_false, false_and,
       mul_one, mul_zero, zero_mul, add_zero, zero_add]
     ring)

theorem isoChsh_isLocalMixture_of_mem_Icc {p : K} (hlo : (1 : K) / 4 ≤ p) (hhi : p ≤ 3 / 4) :
    IsLocalMixture (isoChsh p) := by
  let α : K := 2 * p - 1 / 2
  let w : DetStrat → K := fun s =>
    α * optMixWeights (fun _ _ => 3 / 4) s + (1 - α) * antiMixWeights (fun _ _ => 1 / 4) s
  have hα0 : 0 ≤ α := by dsimp only [α]; linarith
  have hα1 : 0 ≤ 1 - α := by dsimp only [α]; linarith
  have hopt := optMixWeights_isLocalMixture (p := fun _ _ => (3 : K) / 4)
    (fun _ _ => by norm_num) (by norm_num)
  have hanti := antiMixWeights_isLocalMixture (p := fun _ _ => (1 : K) / 4)
    (fun _ _ => by norm_num) (by norm_num)
  rcases hopt with ⟨w₁, hw₁, hs₁, hQ₁⟩
  rcases hanti with ⟨w₂, hw₂, hs₂, hQ₂⟩
  have hw_nn : ∀ s : DetStrat, 0 ≤ w s := fun s => by
    have h1 : 0 ≤ optMixWeights (fun _ _ => (3 : K) / 4) s := by
      rcases s with ⟨a0, a1, b0, b1⟩
      cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> (dsimp [optMixWeights]; norm_num)
    have h2 : 0 ≤ antiMixWeights (fun _ _ => (1 : K) / 4) s := by
      rcases s with ⟨a0, a1, b0, b1⟩
      cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> (dsimp [antiMixWeights]; norm_num)
    exact add_nonneg (mul_nonneg hα0 h1) (mul_nonneg hα1 h2)
  have hw_sum : ∑ s : DetStrat, w s = 1 := by
    simp only [w, Fintype.sum_prod_type, Fintype.sum_bool, optMixWeights, antiMixWeights]
    ring
  refine ⟨w, hw_nn, hw_sum, ?_⟩
  funext x y a b
  have hEq1 := congrFun (congrFun (congrFun (congrFun
    (mixBehavior_optMixWeights_eq (fun _ _ => (3 : K) / 4)) x) y) a) b
  have hEq2 := congrFun (congrFun (congrFun (congrFun
    (mixBehavior_antiMixWeights_eq (fun _ _ => (1 : K) / 4)) x) y) a) b
  have hlin : mixBehavior w x y a b =
      α * mixBehavior (optMixWeights (fun _ _ => 3 / 4)) x y a b +
      (1 - α) * mixBehavior (antiMixWeights (fun _ _ => 1 / 4)) x y a b := by
    unfold mixBehavior w
    simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hlin, hEq1, hEq2]
  dsimp only [isoChsh, balancedChsh, α]
  split_ifs <;> ring

-- Preservation and reflection under global outcome-flip symmetry `(a, b) ↦ (!a, !b)`.
def flipOutcomes (P : Behavior K) : Behavior K :=
  fun x y a b => P x y (!a) (!b)

theorem flipOutcomes_chshWin (P : Behavior K) : chshWin (flipOutcomes P) = chshWin P := by
  unfold chshWin chshWinAt flipOutcomes
  simp only [Fintype.sum_bool, chshPred, Bool.and_false, Bool.and_true, Bool.false_and,
    bne, Bool.false_beq, Bool.true_beq, Bool.not_false, Bool.not_true, ↓reduceIte,
    Bool.false_eq_true, add_zero, zero_add]
  ring

theorem flipOutcomes_maxTV (P Q : Behavior K) :
    maxTV (flipOutcomes P) (flipOutcomes Q) = maxTV P Q := by
  have htv : ∀ x y : Bool, tvAt (flipOutcomes P) (flipOutcomes Q) x y = tvAt P Q x y := by
    intro x y
    unfold tvAt flipOutcomes
    simp only [Fintype.sum_bool, Bool.not_false, Bool.not_true]
    ring
  simp only [maxTV, htv]

theorem flipOutcomes_isLocalMixture_iff (Q : Behavior K) :
    IsLocalMixture (flipOutcomes Q) ↔ IsLocalMixture Q := by
  let flipS : DetStrat → DetStrat := fun s => (!s.1, !s.2.1, !s.2.2.1, !s.2.2.2)
  have hinv : ∀ s : DetStrat, flipS (flipS s) = s := by
    rintro ⟨a0, a1, b0, b1⟩
    cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> rfl
  let e : DetStrat ≃ DetStrat := ⟨flipS, flipS, hinv, hinv⟩
  have hdet : ∀ s x y a b, detBehavior (K := K) (flipS s) x y a b = detBehavior s x y (!a) (!b) := by
    rintro ⟨a0, a1, b0, b1⟩ x y a b
    cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> cases x <;> cases y <;> cases a <;> cases b <;>
      simp [flipS, detBehavior, aliceOut, bobOut]
  have hfwd : ∀ R : Behavior K, IsLocalMixture R → IsLocalMixture (flipOutcomes R) := by
    rintro R ⟨w, hw, hsum, rfl⟩
    refine ⟨fun s => w (flipS s), fun s => hw (flipS s),
      (Fintype.sum_equiv e _ w (fun _ => rfl)).trans hsum, ?_⟩
    funext x y a b
    unfold flipOutcomes mixBehavior
    refine (Fintype.sum_equiv e _ _ (fun s => ?_)).symm
    change w (flipS (flipS s)) * detBehavior (flipS s) x y a b = w s * detBehavior s x y (!a) (!b)
    rw [hinv s, hdet]
  exact ⟨fun h => by
    have h2 := hfwd _ h
    have hEq : flipOutcomes (flipOutcomes Q) = Q := by
      funext x y a b; simp [flipOutcomes]
    rwa [hEq] at h2, hfwd Q⟩

-- Operational depolarization reachability vs equivalence closure.
def DepolarizeStep (Q : Behavior K) (P₁ P₂ : Behavior K) : Prop :=
  ∃ t : K, 0 ≤ t ∧ t ≤ 1 ∧ P₂ = fun x y a b => (1 - t) * P₁ x y a b + t * Q x y a b

theorem depolarizeStep_contracts_maxTV {Q P₁ P₂ : Behavior K} (h : DepolarizeStep Q P₁ P₂) :
    maxTV P₂ Q ≤ maxTV P₁ Q := by
  rcases h with ⟨t, ht0, ht1, rfl⟩
  rw [maxTV_le_iff]
  intro x y
  have htv : tvAt (fun x y a b => (1 - t) * P₁ x y a b + t * Q x y a b) Q x y =
      (1 - t) * tvAt P₁ Q x y := by
    unfold tvAt
    have hterm : ∀ a b : Bool,
        |(1 - t) * P₁ x y a b + t * Q x y a b - Q x y a b| =
        (1 - t) * |P₁ x y a b - Q x y a b| := by
      intro a b
      have heq : (1 - t) * P₁ x y a b + t * Q x y a b - Q x y a b =
          (1 - t) * (P₁ x y a b - Q x y a b) := by ring
      rw [heq, abs_mul, abs_of_nonneg (by linarith)]
    simp_rw [hterm, ← Finset.mul_sum]
    ring
  rw [htv]
  have hle : (1 - t) * tvAt P₁ Q x y ≤ 1 * tvAt P₁ Q x y :=
    mul_le_mul_of_nonneg_right (by linarith) (tvAt_nonneg P₁ Q x y)
  simpa using le_trans hle (tvAt_le_maxTV P₁ Q x y)

theorem depolarizeReachable_contracts_maxTV {Q P₁ P₂ : Behavior K}
    (h : Relation.ReflTransGen (DepolarizeStep Q) P₁ P₂) :
    maxTV P₂ Q ≤ maxTV P₁ Q := by
  induction h with
  | refl => exact le_rfl
  | @tail _ _ _ hstep ih => exact le_trans (depolarizeStep_contracts_maxTV hstep) ih

end OrderedFieldCHSH

/-!
## 4. The Sharp Rational CHSH Table (`17/40`, `3/40`) with Exact Distance `1/10`
-/

-- Canonical quantum-realizable rational CHSH table:
-- winning probability `17/20` per setting (entries `17/40` winning, `3/40` losing),
-- correlators `7/10, 7/10, 7/10, -7/10`, CHSH value `14/5 = 2.8 < 2√2`.
def rationalChshTable : Behavior ℚ :=
  isoChsh (17 / 20 : ℚ)

-- Explicit attaining uniform `1/8` convex mixture of the 8 CHSH-optimal deterministic vertices.
def rationalOptWeights : DetStrat → ℚ :=
  fun
  | (false, true,  true,  false) => 1 / 8
  | (true,  false, false, true)  => 1 / 8
  | (false, false, false, true)  => 1 / 8
  | (true,  true,  true,  false) => 1 / 8
  | (false, true,  false, false) => 1 / 8
  | (true,  false, true,  true)  => 1 / 8
  | (false, false, false, false) => 1 / 8
  | (true,  true,  true,  true)  => 1 / 8
  | _                            => 0

def rationalOptLocal : Behavior ℚ :=
  mixBehavior rationalOptWeights

theorem rationalOptWeights_eq_optMixWeights :
    rationalOptWeights = optMixWeights (fun _ _ => (17 / 20 : ℚ)) := by
  funext ⟨a0, a1, b0, b1⟩
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;>
    (dsimp only [rationalOptWeights, optMixWeights]; norm_num)

-- Principal Theorem 3: Sharp `1/10` separation for the rational CHSH table.
theorem rationalChshTable_sharp_one_tenth :
    IsBehavior rationalChshTable ∧
    IsNoSignaling rationalChshTable ∧
    chshWin rationalChshTable = 17 / 5 ∧
    chshValue rationalChshTable = 14 / 5 ∧
    (chshValue rationalChshTable) ^ 2 < 8 ∧
    -- Universal lower bound over ALL 16-vertex mixtures and ALL finite factorizable LHV models:
    (∀ Q : Behavior ℚ, IsLocalMixture Q → (1 / 10 : ℚ) ≤ maxTV rationalChshTable Q) ∧
    (∀ Q : Behavior ℚ, IsFactorizableLHV Q → (1 / 10 : ℚ) ≤ maxTV rationalChshTable Q) ∧
    -- Explicit attaining 1/8 convex mixture of the 8 CHSH-optimal deterministic vertices:
    IsLocalMixture rationalOptLocal ∧
    (∀ x y : Bool, tvAt rationalChshTable rationalOptLocal x y = 1 / 10) ∧
    maxTV rationalChshTable rationalOptLocal = 1 / 10 ∧
    avgTV rationalChshTable rationalOptLocal = 1 / 10 ∧
    -- Exact minimum distance characterization:
    IsLeast { d : ℚ | ∃ Q : Behavior ℚ, IsLocalMixture Q ∧ maxTV rationalChshTable Q = d } (1 / 10) := by
  have hbeh : IsBehavior rationalChshTable :=
    balancedChsh_isBehavior (fun _ _ => ⟨by norm_num, by norm_num⟩)
  have hns : IsNoSignaling rationalChshTable :=
    balancedChsh_isNoSignaling _
  have hwin : chshWin rationalChshTable = 17 / 5 := by
    unfold rationalChshTable isoChsh
    rw [chshWin_balancedChsh]
    norm_num
  have hval : chshValue rationalChshTable = 14 / 5 := by
    rw [chshValue_eq_two_mul_chshWin_sub_four hbeh, hwin]
    norm_num
  have htsir : (chshValue rationalChshTable) ^ 2 < 8 := by
    rw [hval]; norm_num
  have hmain := balancedChsh_sharp_separation (p := fun _ _ => (17 / 20 : ℚ))
    (fun _ _ => ⟨by norm_num, by norm_num⟩) (by norm_num)
  have hδ : ((17 / 20 : ℚ) + 17 / 20 + 17 / 20 + 17 / 20 - 3) / 4 = 1 / 10 := by norm_num
  have hQeq : mixBehavior (optMixWeights (fun _ _ => (17 / 20 : ℚ))) = rationalOptLocal := by
    unfold rationalOptLocal
    rw [rationalOptWeights_eq_optMixWeights]
  rw [hδ, hQeq] at hmain
  rcases hmain with ⟨hloc, htv, hmax, havg, hlb, hlbF, hleast⟩
  exact ⟨hbeh, hns, hwin, hval, htsir, hlb, hlbF, hloc, htv, hmax, havg, hleast⟩

-- Exact PR-box corollary (`p = 1` → exact distance `1/4`).
theorem prBox_sharp_one_fourth :
    let PR : Behavior ℚ := isoChsh 1
    IsLeast { d : ℚ | ∃ Q : Behavior ℚ, IsLocalMixture Q ∧ maxTV PR Q = d } (1 / 4) := by
  have hmain := balancedChsh_sharp_separation (p := fun _ _ => (1 : ℚ))
    (fun _ _ => ⟨by norm_num, by norm_num⟩) (by norm_num)
  have hδ : ((1 : ℚ) + 1 + 1 + 1 - 3) / 4 = 1 / 4 := by norm_num
  simpa only [hδ, isoChsh] using hmain.2.2.2.2.2.2

-- Asymmetric rational CHSH table `(1, 1, 1, 2/5)` ALSO has exact distance `1/10`
-- (and separates avg-TV optimality from max-TV optimality!).
def asymChshProb (x y : Bool) : ℚ :=
  if x && y then 2 / 5 else 1

def asymChshTable : Behavior ℚ :=
  balancedChsh asymChshProb

/-!
## 5. Explicit Countermodels and Structural Separations
-/

-- Countermodel 1: CHSH bound alone does NOT certify locality or exact distance —
-- instantaneous signaling table has `chshWin = 2 ∈ [1, 3]` yet exact `maxTV = 1/2` from `L`!
def signalingTable : Behavior ℚ :=
  fun _ y a b => if a = y ∧ b = false then 1 else 0

theorem cm1_signaling_satisfies_chsh_yet_distance_half :
    IsBehavior signalingTable ∧
    chshWin signalingTable = 2 ∧
    (∀ Q : Behavior ℚ, IsLocalMixture Q → (1 / 2 : ℚ) ≤ maxTV signalingTable Q) ∧
    IsLeast { d : ℚ | ∃ Q : Behavior ℚ, IsLocalMixture Q ∧ maxTV signalingTable Q = d } (1 / 2) := by
  have hbeh : IsBehavior signalingTable := by
    refine ⟨fun x y a b => by dsimp [signalingTable]; split_ifs <;> norm_num, fun x y => ?_⟩
    cases x <;> cases y <;> simp [signalingTable, Fintype.sum_bool]
  have hwin : chshWin signalingTable = 2 := by
    unfold chshWin chshWinAt signalingTable
    simp [Fintype.sum_bool, chshPred]
    norm_num
  have hlb : ∀ Q : Behavior ℚ, IsLocalMixture Q → (1 / 2 : ℚ) ≤ maxTV signalingTable Q := by
    intro Q hQ
    have h := signaling_alice_lower_bound hbeh hQ false false true false
    have hsig : |(∑ b : Bool, signalingTable false false false b) -
        (∑ b : Bool, signalingTable false true false b)| / 2 = (1 / 2 : ℚ) := by
      simp [signalingTable, Fintype.sum_bool]
    rwa [hsig] at h
  -- Attaining 50-50 local mixture of `(false, false, false, false)` and `(true, true, false, false)`.
  let w : DetStrat → ℚ := fun
    | (false, false, false, false) => 1 / 2
    | (true,  true,  false, false) => 1 / 2
    | _                            => 0
  have hQloc : IsLocalMixture (mixBehavior w) := by
    refine ⟨w, fun ⟨a0, a1, b0, b1⟩ => ?_, ?_, rfl⟩
    · cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> (dsimp [w]; norm_num)
    · simp only [Fintype.sum_prod_type, Fintype.sum_bool, w]; norm_num
  have hQmax : maxTV signalingTable (mixBehavior w) = 1 / 2 := by
    have htv : ∀ x y : Bool, tvAt signalingTable (mixBehavior w) x y = 1 / 2 := by
      intro x y
      cases x <;> cases y <;>
        (simp only [tvAt, signalingTable, mixBehavior, detBehavior, aliceOut, bobOut,
           Fintype.sum_prod_type, Fintype.sum_bool, w, ↓reduceIte, Bool.true_eq_false,
           Bool.false_eq_true, and_self, and_false, false_and, mul_one, mul_zero,
           zero_mul, add_zero, zero_add]
         norm_num)
    simp only [maxTV, htv, max_self]
  refine ⟨hbeh, hwin, hlb, ⟨mixBehavior w, hQloc, hQmax⟩, ?_⟩
  rintro d ⟨Q', hQ', rfl⟩
  exact hlb Q' hQ'

-- Countermodel 2: Non-uniqueness of optimal local mixtures achieving `1/10`,
-- plus strict separation between feasible (`7/20`) and minimal (`1/10`) local approximations.
def altOptWeights : DetStrat → ℚ :=
  fun
  | (false, true,  true,  false) => 11 / 80
  | (true,  false, false, true)  => 9  / 80
  | (false, false, false, true)  => 11 / 80
  | (true,  true,  true,  false) => 9  / 80
  | (false, true,  false, false) => 11 / 80
  | (true,  false, true,  true)  => 9  / 80
  | (false, false, false, false) => 11 / 80
  | (true,  true,  true,  true)  => 9  / 80
  | _                            => 0

theorem cm2_nonunique_minimizers_and_feasibility_vs_minimality :
    let Qalt := mixBehavior altOptWeights
    let Qunif := isoChsh (1 / 2 : ℚ)
    IsLocalMixture Qalt ∧
    Qalt ≠ rationalOptLocal ∧
    maxTV rationalChshTable Qalt = 1 / 10 ∧
    IsLocalMixture Qunif ∧
    maxTV rationalChshTable Qunif = 7 / 20 := by
  let Qalt := mixBehavior altOptWeights
  let Qunif := isoChsh (1 / 2 : ℚ)
  have hQalt_loc : IsLocalMixture Qalt := by
    refine ⟨altOptWeights, fun ⟨a0, a1, b0, b1⟩ => ?_, ?_, rfl⟩
    · cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> (dsimp [altOptWeights]; norm_num)
    · simp only [Fintype.sum_prod_type, Fintype.sum_bool, altOptWeights]; norm_num
  have hne : Qalt ≠ rationalOptLocal := by
    intro hEq
    have hval := congrFun (congrFun (congrFun (congrFun hEq false) false) false) false
    simp only [Qalt, rationalOptLocal, mixBehavior, detBehavior, aliceOut, bobOut,
      Fintype.sum_prod_type, Fintype.sum_bool, altOptWeights, rationalOptWeights,
      ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, and_self, and_false, false_and,
      mul_one, mul_zero, zero_mul, add_zero, zero_add] at hval
    norm_num at hval
  have hQalt_tv : maxTV rationalChshTable Qalt = 1 / 10 := by
    have htv : ∀ x y : Bool, tvAt rationalChshTable Qalt x y = 1 / 10 := by
      intro x y
      cases x <;> cases y <;>
        (simp only [tvAt, rationalChshTable, isoChsh, balancedChsh, chshPred, Qalt, mixBehavior,
           detBehavior, aliceOut, bobOut, Fintype.sum_prod_type, Fintype.sum_bool, altOptWeights,
           Bool.and_false, Bool.and_true, Bool.false_and, bne, Bool.false_beq, Bool.true_beq,
           Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
           and_self, and_false, false_and, mul_one, mul_zero, zero_mul, add_zero, zero_add]
         norm_num)
    simp only [maxTV, htv, max_self]
  have hQunif_loc : IsLocalMixture Qunif :=
    isoChsh_isLocalMixture_of_mem_Icc (by norm_num) (by norm_num)
  have hQunif_tv : maxTV rationalChshTable Qunif = 7 / 20 := by
    have htv : ∀ x y : Bool, tvAt rationalChshTable Qunif x y = 7 / 20 := by
      intro x y
      cases x <;> cases y <;>
        (simp only [tvAt, rationalChshTable, Qunif, isoChsh, balancedChsh, chshPred,
           Fintype.sum_bool, Bool.and_false, Bool.and_true, Bool.false_and, bne,
           Bool.false_beq, Bool.true_beq, Bool.not_false, Bool.not_true, ↓reduceIte,
           Bool.false_eq_true]
         norm_num)
    simp only [maxTV, htv, max_self]
  exact ⟨hQalt_loc, hne, hQalt_tv, hQunif_loc, hQunif_tv⟩

-- Countermodel 3: Average-TV optimality does NOT imply Max-TV optimality (`1/10` vs `2/5`),
-- and operational `DepolarizeStep` reachability strictly differs from `EqvGen`.
theorem cm3_avgTV_vs_maxTV_and_depolarize_ne_eqv :
    let V11 := mixBehavior (fun s : DetStrat =>
      if s = (false, false, false, false) ∨ s = (true, true, true, true) then (1 / 2 : ℚ) else 0)
    IsLocalMixture V11 ∧
    avgTV asymChshTable V11 = 1 / 10 ∧
    maxTV asymChshTable V11 = 2 / 5 ∧
    IsLeast { d : ℚ | ∃ Q : Behavior ℚ, IsLocalMixture Q ∧ maxTV asymChshTable Q = d } (1 / 10) ∧
    DepolarizeStep rationalOptLocal rationalChshTable rationalOptLocal ∧
    Relation.EqvGen (DepolarizeStep rationalOptLocal) rationalOptLocal rationalChshTable ∧
    ¬ Relation.ReflTransGen (DepolarizeStep rationalOptLocal) rationalOptLocal rationalChshTable := by
  let w11 : DetStrat → ℚ := fun s =>
    if s = (false, false, false, false) ∨ s = (true, true, true, true) then 1 / 2 else 0
  let V11 := mixBehavior w11
  have hV11_loc : IsLocalMixture V11 := by
    refine ⟨w11, fun ⟨a0, a1, b0, b1⟩ => ?_, ?_, rfl⟩
    · cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> (dsimp [w11]; norm_num)
    · simp only [Fintype.sum_prod_type, Fintype.sum_bool, w11]; norm_num
  have htv00 : tvAt asymChshTable V11 false false = 0 := by
    simp only [tvAt, asymChshTable, balancedChsh, asymChshProb, chshPred, V11, mixBehavior,
      detBehavior, aliceOut, bobOut, Fintype.sum_prod_type, Fintype.sum_bool, w11,
      Bool.and_false, bne, Bool.false_beq, Bool.true_beq, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, and_self, and_false, false_and,
      mul_one, mul_zero, zero_mul, add_zero, zero_add]
    norm_num
  have htv01 : tvAt asymChshTable V11 false true = 0 := by
    simp only [tvAt, asymChshTable, balancedChsh, asymChshProb, chshPred, V11, mixBehavior,
      detBehavior, aliceOut, bobOut, Fintype.sum_prod_type, Fintype.sum_bool, w11,
      Bool.false_and, bne, Bool.false_beq, Bool.true_beq, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, and_self, and_false, false_and,
      mul_one, mul_zero, zero_mul, add_zero, zero_add]
    norm_num
  have htv10 : tvAt asymChshTable V11 true false = 0 := by
    simp only [tvAt, asymChshTable, balancedChsh, asymChshProb, chshPred, V11, mixBehavior,
      detBehavior, aliceOut, bobOut, Fintype.sum_prod_type, Fintype.sum_bool, w11,
      Bool.and_false, bne, Bool.false_beq, Bool.true_beq, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, and_self, and_false, false_and,
      mul_one, mul_zero, zero_mul, add_zero, zero_add]
    norm_num
  have htv11 : tvAt asymChshTable V11 true true = 2 / 5 := by
    simp only [tvAt, asymChshTable, balancedChsh, asymChshProb, chshPred, V11, mixBehavior,
      detBehavior, aliceOut, bobOut, Fintype.sum_prod_type, Fintype.sum_bool, w11,
      Bool.and_true, bne, Bool.false_beq, Bool.true_beq, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, and_self, and_false, false_and,
      mul_one, mul_zero, zero_mul, add_zero, zero_add]
    norm_num
  have havg : avgTV asymChshTable V11 = 1 / 10 := by
    unfold avgTV; rw [htv00, htv01, htv10, htv11]; norm_num
  have hmax : maxTV asymChshTable V11 = 2 / 5 := by
    unfold maxTV; rw [htv00, htv01, htv10, htv11]; norm_num
  have hasym_least :
      IsLeast { d : ℚ | ∃ Q : Behavior ℚ, IsLocalMixture Q ∧ maxTV asymChshTable Q = d } (1 / 10) := by
    have hmain := balancedChsh_sharp_separation (p := asymChshProb)
      (fun x y => by cases x <;> cases y <;> simp [asymChshProb] <;> norm_num)
      (by simp [asymChshProb]; norm_num)
    have hδ : (asymChshProb false false + asymChshProb false true +
        asymChshProb true false + asymChshProb true true - 3) / 4 = 1 / 10 := by
      simp [asymChshProb]; norm_num
    simpa only [hδ, asymChshTable] using hmain.2.2.2.2.2.2
  have hdep : DepolarizeStep rationalOptLocal rationalChshTable rationalOptLocal :=
    ⟨1, by norm_num, le_rfl, by funext x y a b; ring⟩
  have heqv : Relation.EqvGen (DepolarizeStep rationalOptLocal) rationalOptLocal rationalChshTable :=
    Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hdep)
  have hnot : ¬ Relation.ReflTransGen (DepolarizeStep rationalOptLocal)
      rationalOptLocal rationalChshTable := by
    intro hr
    have hle := depolarizeReachable_contracts_maxTV hr
    rw [maxTV_self, rationalChshTable_sharp_one_tenth.2.2.2.2.2.2.2.2.2.1] at hle
    norm_num at hle
  exact ⟨hV11_loc, havg, hmax, hasym_least, hdep, heqv, hnot⟩

end SharpCHSHSeparation

#print axioms SharpCHSHSeparation.isLocalMixture_isBehavior
#print axioms SharpCHSHSeparation.isLocalMixture_isNoSignaling
#print axioms SharpCHSHSeparation.isLocalMixture_iff_isFactorizableLHV
#print axioms SharpCHSHSeparation.chshWin_detBehavior_eq_one_or_three
#print axioms SharpCHSHSeparation.chshWin_local_bounds
#print axioms SharpCHSHSeparation.abs_chshWinAt_sub_le_tvAt
#print axioms SharpCHSHSeparation.chsh_avgTV_lower_bound
#print axioms SharpCHSHSeparation.chsh_maxTV_lower_bound
#print axioms SharpCHSHSeparation.chsh_maxTV_lower_bound_factorizable
#print axioms SharpCHSHSeparation.chsh_value_maxTV_lower_bound
#print axioms SharpCHSHSeparation.signaling_alice_lower_bound
#print axioms SharpCHSHSeparation.balancedChsh_sharp_separation
#print axioms SharpCHSHSeparation.isoChsh_isLocalMixture_of_mem_Icc
#print axioms SharpCHSHSeparation.flipOutcomes_isLocalMixture_iff
#print axioms SharpCHSHSeparation.depolarizeReachable_contracts_maxTV
#print axioms SharpCHSHSeparation.rationalChshTable_sharp_one_tenth
#print axioms SharpCHSHSeparation.prBox_sharp_one_fourth
#print axioms SharpCHSHSeparation.cm1_signaling_satisfies_chsh_yet_distance_half
#print axioms SharpCHSHSeparation.cm2_nonunique_minimizers_and_feasibility_vs_minimality
#print axioms SharpCHSHSeparation.cm3_avgTV_vs_maxTV_and_depolarize_ne_eqv