import dag.derivations.«09_information».f2_score_bounds.ScoreBounds
import dag.derivations.«09_information».f2_real_host_audit.CompatibilityProbe

/-! F2 Milestones C & D: real-host omniscience reductions, constructive tight-order
apartness bridge prototype, conditional real-host specialization, and Q end-to-end theorems.
No Classical.choice, sorryAx, Mathlib, or unapproved axiom is introduced. -/
namespace F2RealHostDecision
open Lean.Grind Std WitnessedDifference.LocalCalculus
open WitnessedDifference.ConstructiveOrderedField F2IntervalDomain F2FundamentalCalculus
open WitnessedDifference.DyadicPresentation F2DyadicSchedules F2ScoreBounds F2RealHostAudit
open Preorder OrderedAdd
universe u

set_option linter.unusedSectionVars false
set_option autoImplicit false
attribute [local instance] Semiring.natCast Ring.intCast

/-! ### Part 1: Constructive omniscience principles and bounded hit search -/

/-- Informative decision of unbounded boolean search in `Type`. -/
def HaltingDecider : Type :=
  (f : Nat → Bool) → Decidable (∃ n : Nat, f n = true)

/-- Limited Principle of Omniscience in `Prop`. -/
def LPO : Prop :=
  ∀ f : Nat → Bool, (∀ n : Nat, f n = false) ∨ (∃ n : Nat, f n = true)

/-- At-most-one-hit predicate for binary sequences. -/
def UniqueHit (f : Nat → Bool) : Prop :=
  ∀ m n : Nat, f m = true → f n = true → m = n

/-- Lesser Limited Principle of Omniscience in `Prop`. -/
def LLPO : Prop :=
  ∀ f : Nat → Bool, UniqueHit f →
    (∀ k : Nat, f (2 * k) = false) ∨ (∀ k : Nat, f (2 * k + 1) = false)

theorem haltingDecider_implies_lpo (dec : HaltingDecider) : LPO := by
  intro f
  cases dec f with
  | isFalse hno =>
    refine Or.inl (fun n => ?_)
    cases hfn : f n with
    | false => rfl
    | true => exact False.elim (hno ⟨n, hfn⟩)
  | isTrue hyes => exact Or.inr hyes

theorem lpo_implies_llpo (hlpo : LPO) : LLPO := by
  intro f huniq
  cases hlpo f with
  | inl hall => exact Or.inl (fun k => hall (2 * k))
  | inr hhit =>
    obtain ⟨n, hn⟩ := hhit
    by_cases hpar : n % 2 = 0
    · refine Or.inr (fun k => ?_)
      cases hfk : f (2 * k + 1) with
      | false => rfl
      | true =>
        have heq := huniq n (2 * k + 1) hn hfk
        omega
    · refine Or.inl (fun k => ?_)
      cases hfk : f (2 * k) with
      | false => rfl
      | true =>
        have heq := huniq n (2 * k) hn hfk
        omega

/-- Total bounded search carrying either a complete zero-certificate up to `k` or the least hit. -/
def searchUpTo (f : Nat → Bool) :
    (k : Nat) → PSum (∀ m : Nat, m ≤ k → f m = false)
      {n : Nat // n ≤ k ∧ f n = true ∧ ∀ m : Nat, m < n → f m = false}
  | 0 =>
    match h0 : f 0 with
    | false =>
      PSum.inl (fun m hm => by
        have hz : m = 0 := by omega
        rw [hz]
        exact h0)
    | true => PSum.inr ⟨0, Nat.le_refl 0, h0, fun _ hm => False.elim (Nat.not_lt_zero _ hm)⟩
  | k + 1 =>
    match searchUpTo f k with
    | PSum.inr ⟨n, hnk, hn, hmin⟩ =>
      PSum.inr ⟨n, Nat.le_trans hnk (Nat.le_succ k), hn, hmin⟩
    | PSum.inl hnone =>
      match hk1 : f (k + 1) with
      | false =>
        PSum.inl (fun m hm => by
          by_cases hmk : m ≤ k
          · exact hnone m hmk
          · have heq : m = k + 1 := by omega
            subst heq
            exact hk1)
      | true =>
        PSum.inr ⟨k + 1, Nat.le_refl (k + 1), hk1, fun m hm => hnone m (by omega)⟩

theorem least_hit_unique {f : Nat → Bool} {n1 n2 : Nat}
    (h1 : f n1 = true) (hm1 : ∀ m, m < n1 → f m = false)
    (h2 : f n2 = true) (hm2 : ∀ m, m < n2 → f m = false) : n1 = n2 := by
  by_cases hlt : n1 < n2
  · have hf := hm2 n1 hlt
    rw [h1] at hf
    cases hf
  · by_cases hgt : n2 < n1
    · have hf := hm1 n2 hgt
      rw [h2] at hf
      cases hf
    · omega

theorem searchUpTo_hit_of_true {f : Nat → Bool} {n k : Nat}
    (hnk : n ≤ k) (hn : f n = true) :
    ∃ w : {n0 : Nat // n0 ≤ k ∧ f n0 = true ∧ ∀ m : Nat, m < n0 → f m = false},
      searchUpTo f k = PSum.inr w ∧ w.val ≤ n := by
  cases hs : searchUpTo f k with
  | inl hnone =>
    have hf := hnone n hnk
    rw [hn] at hf
    cases hf
  | inr w =>
    refine ⟨w, rfl, ?_⟩
    by_cases hle : w.val ≤ n
    · exact hle
    · have hlt : n < w.val := by omega
      have hf := w.property.2.2 n hlt
      rw [hn] at hf
      cases hf

/-! ### Omniscience Reduction 1: Current F2 interface + Archimedean + Completion decides halting -/

section CurrentInterfaceReduction
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [DecidableLE R]

def dyadicUnit (n : Nat) : R := (1 : R) / (order (n + 1) : R)

theorem dyadicUnit_pos (n : Nat) : (0 : R) < dyadicUnit (R := R) n :=
  positive_div OrderedRing.zero_lt_one (order_cast_pos (n + 1))

theorem dyadicUnit_nonneg (n : Nat) : (0 : R) ≤ dyadicUnit (R := R) n :=
  Preorder.le_of_lt (dyadicUnit_pos n)

theorem order_mono {m n : Nat} (hmn : m ≤ n) : order m ≤ order n := by
  induction hmn with
  | refl => exact Nat.le_refl _
  | @step k hmk ih =>
    simp only [order]
    omega

theorem dyadicUnit_antitone {m n : Nat} (hmn : m ≤ n) :
    dyadicUnit (R := R) n ≤ dyadicUnit (R := R) m := by
  unfold dyadicUnit
  have hm_pos : (0 : R) < (order (m + 1) : R) := order_cast_pos (m + 1)
  have hn_pos : (0 : R) < (order (n + 1) : R) := order_cast_pos (n + 1)
  have hle : (order (m + 1) : R) ≤ (order (n + 1) : R) :=
    natCast_mono (order_mono (Nat.succ_le_succ hmn))
  by_cases h : (1 : R) / (order (n + 1) : R) ≤ (1 : R) / (order (m + 1) : R)
  · exact h
  · have hlt := lt_of_not_le h
    have hmul1 := OrderedRing.mul_lt_mul_of_pos_right hlt hm_pos
    rw [Field.div_mul_cancel (Preorder.ne_of_gt hm_pos)] at hmul1
    have hmul2 := OrderedRing.mul_lt_mul_of_pos_right hmul1 hn_pos
    have hsimp : ((1 : R) / (order (n + 1) : R) * (order (m + 1) : R)) * (order (n + 1) : R) =
        (order (m + 1) : R) := by
      calc
        ((1 : R) / (order (n + 1) : R) * (order (m + 1) : R)) * (order (n + 1) : R)
          = ((1 : R) / (order (n + 1) : R) * (order (n + 1) : R)) * (order (m + 1) : R) := by ac_rfl
        _ = 1 * (order (m + 1) : R) := by rw [Field.div_mul_cancel (Preorder.ne_of_gt hn_pos)]
        _ = (order (m + 1) : R) := Semiring.one_mul _
    rw [hsimp, Semiring.one_mul] at hmul2
    exact False.elim (not_lt_of_le hle hmul2)

def hitSeq (f : Nat → Bool) (k : Nat) : R :=
  match searchUpTo f k with
  | PSum.inl _ => 0
  | PSum.inr w => dyadicUnit w.val

theorem hitSeq_nonneg (f : Nat → Bool) (k : Nat) : (0 : R) ≤ hitSeq f k := by
  unfold hitSeq
  cases searchUpTo f k with
  | inl _ => exact le_refl 0
  | inr w => exact dyadicUnit_nonneg w.val

theorem hitSeq_const_of_least_hit {f : Nat → Bool} {n0 k : Nat}
    (hn0 : f n0 = true) (hmin : ∀ m, m < n0 → f m = false) (hk : n0 ≤ k) :
    hitSeq (R := R) f k = dyadicUnit n0 := by
  unfold hitSeq
  cases hs : searchUpTo f k with
  | inl hnone =>
    have hf := hnone n0 hk
    rw [hn0] at hf
    cases hf
  | inr w =>
    have heq : w.val = n0 := least_hit_unique w.property.2.1 w.property.2.2 hn0 hmin
    exact congrArg dyadicUnit heq

theorem hitSeq_le_of_prefix_false {f : Nat → Bool} {N : Nat}
    (hfalse : ∀ m, m ≤ N → f m = false) (k : Nat) :
    hitSeq (R := R) f k ≤ dyadicUnit N := by
  unfold hitSeq
  cases hs : searchUpTo f k with
  | inl _ => exact dyadicUnit_nonneg N
  | inr w =>
    have hgt : N ≤ w.val := by
      by_cases hle : w.val ≤ N
      · have hf := hfalse w.val hle
        rw [w.property.2.1] at hf
        cases hf
      · omega
    exact dyadicUnit_antitone hgt

theorem hitSeq_diff_bound (f : Nat → Bool) {N m n : Nat}
    (hm : N ≤ m) (hn : N ≤ n) :
    mag (hitSeq (R := R) f m - hitSeq (R := R) f n) ≤ dyadicUnit N := by
  cases hs : searchUpTo f N with
  | inr w =>
    have h1 := hitSeq_const_of_least_hit (R := R) w.property.2.1 w.property.2.2
      (Nat.le_trans w.property.1 hm)
    have h2 := hitSeq_const_of_least_hit (R := R) w.property.2.1 w.property.2.2
      (Nat.le_trans w.property.1 hn)
    rw [h1, h2, AddCommGroup.sub_self, mag_zero]
    exact dyadicUnit_nonneg N
  | inl hfalse =>
    have hm0 : (0 : R) ≤ hitSeq f m := hitSeq_nonneg f m
    have hn0 : (0 : R) ≤ hitSeq f n := hitSeq_nonneg f n
    have hmB : hitSeq (R := R) f m ≤ dyadicUnit N := hitSeq_le_of_prefix_false hfalse m
    have hnB : hitSeq (R := R) f n ≤ dyadicUnit N := hitSeq_le_of_prefix_false hfalse n
    apply mag_le
    · simpa only [Ring.sub_eq_add_neg, AddCommGroup.neg_zero, AddCommMonoid.add_zero] using
        sub_mono hmB hn0
    · rw [AddCommGroup.neg_sub]
      simpa only [Ring.sub_eq_add_neg, AddCommGroup.neg_zero, AddCommMonoid.add_zero] using
        sub_mono hnB hm0

theorem hitSeq_cauchy (hArch : Archimedean R) (f : Nat → Bool) :
    Cauchy (hitSeq (R := R) f) := by
  intro e he
  obtain ⟨N, hN⟩ := dyadic_step_lt hArch (L := (1 : R)) he
  refine ⟨N, fun m n hm hn => ?_⟩
  have hb := hitSeq_diff_bound (R := R) f hm hn
  have hlt : dyadicUnit (R := R) N < e := by
    unfold dyadicUnit
    exact hN (N + 1) (Nat.le_succ N)
  exact Preorder.lt_of_le_of_lt hb hlt

theorem seqLimit_const_tail {s : Nat → R} {l c : R} {N0 : Nat}
    (hl : SeqLimit s l) (hc : ∀ k, N0 ≤ k → s k = c) : l = c := by
  have hconst : SeqLimit s c := by
    intro e he
    refine ⟨N0, fun k hk => ?_⟩
    rw [hc k hk, AddCommGroup.sub_self, mag_zero]
    exact he
  exact seq_unique hl hconst

/-- Omniscience Reduction 1: Over the current F2 scalar interface (`DecidableLE R` + `Field R` +
`IsLinearOrder R` + `OrderedRing R`), supplying `Archimedean R` and `Completion R` constructs a
total `Type`-level halting decider for arbitrary `f : Nat → Bool` with zero `Classical.choice`. -/
def decidableLE_complete_archimedean_decides_halting
    (hArch : Archimedean R) (K : Completion R) : HaltingDecider := fun f =>
  let limPack := K.complete (hitSeq (R := R) f) (hitSeq_cauchy hArch f)
  let l := limPack.val
  let hl := limPack.property
  if hle : l ≤ 0 then
    isFalse (by
      rintro ⟨n, hn⟩
      obtain ⟨w, _, _⟩ := searchUpTo_hit_of_true (Nat.le_refl n) hn
      have hlc : l = dyadicUnit (R := R) w.val :=
        seqLimit_const_tail hl (fun k hk =>
          hitSeq_const_of_least_hit w.property.2.1 w.property.2.2 hk)
      rw [hlc] at hle
      exact not_lt_of_le hle (dyadicUnit_pos w.val))
  else
    isTrue (by
      have hl_pos : (0 : R) < l := lt_of_not_le hle
      obtain ⟨N, hN⟩ := dyadic_step_lt hArch (L := (1 : R)) hl_pos
      cases hs : searchUpTo f N with
      | inr w => exact ⟨w.val, w.property.2.1⟩
      | inl hfalse =>
        have hb : mag (l - 0) ≤ dyadicUnit (R := R) N := by
          apply seq_closed_bound hl
          intro k
          have hk0 : (0 : R) ≤ hitSeq f k := hitSeq_nonneg f k
          have hkB : hitSeq (R := R) f k ≤ dyadicUnit N := hitSeq_le_of_prefix_false hfalse k
          simpa only [Ring.sub_eq_add_neg, AddCommGroup.neg_zero, AddCommMonoid.add_zero,
            mag_of_nonneg hk0] using hkB
        have hmag : mag (l - 0) = l := by
          simpa only [Ring.sub_eq_add_neg, AddCommGroup.neg_zero, AddCommMonoid.add_zero] using
            mag_of_nonneg (Preorder.le_of_lt hl_pos)
        rw [hmag] at hb
        have hlt : dyadicUnit (R := R) N < l := hN (N + 1) (Nat.le_succ N)
        exact False.elim (not_lt_of_le hb hlt))

theorem decidableLE_complete_archimedean_implies_lpo
    (hArch : Archimedean R) (K : Completion R) : LPO :=
  haltingDecider_implies_lpo (decidableLE_complete_archimedean_decides_halting hArch K)

end CurrentInterfaceReduction

/-! ### Omniscience Reduction 2: Total `Field.inv` + tight/cotransitive order + Archimedean +
Cauchy completion entails `LPO` (and `Type`-level halting with selector), WITHOUT `DecidableLE`
and WITHOUT `IsLinearOrder`. Removing `DecidableLE` alone does not remove the constructive
real-host obstruction so long as `Field.inv` is total on `S`. -/

section TotalInvWithoutDecidableOrder
variable {S : Type u} [Field S] [LE S] [LT S] [LawfulOrderLT S] [IsPartialOrder S] [OrderedRing S]

/-- Two-sided strict interval bound `-e < x ∧ x < e`, avoiding `DecidableLE`-based `mag`. -/
def AbsLt (x e : S) : Prop := -e < x ∧ x < e

def OrderCauchy (s : Nat → S) : Prop :=
  ∀ e : S, 0 < e → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → AbsLt (s m - s n) e

def OrderSeqLimit (s : Nat → S) (l : S) : Prop :=
  ∀ e : S, 0 < e → ∃ N : Nat, ∀ n : Nat, N ≤ n → AbsLt (s n - l) e

theorem pOrder_not_lt_of_le {a b : S} (h : a ≤ b) : ¬ b < a :=
  fun hba => (LawfulOrderLT.lt_iff b a).mp hba |>.2 h

theorem pOrder_ne_of_gt {a b : S} (h : b < a) : a ≠ b := by
  intro heq
  subst heq
  exact Preorder.lt_irrefl a h

theorem pOrder_natCast_nonneg : ∀ n : Nat, (0 : S) ≤ (n : S)
  | 0 => by rw [Semiring.natCast_zero]; exact le_refl 0
  | n + 1 => by
    rw [Semiring.natCast_succ]
    have h1 : (0 : S) ≤ 1 := Preorder.le_of_lt OrderedRing.zero_lt_one
    simpa only [AddCommMonoid.zero_add] using add_le_add (pOrder_natCast_nonneg n) h1

theorem pOrder_natCast_mono {m k : Nat} (h : m ≤ k) : (m : S) ≤ (k : S) := by
  induction h with
  | refl => exact le_refl _
  | @step j hmj ih =>
    rw [Semiring.natCast_succ]
    have h1 : (0 : S) ≤ 1 := Preorder.le_of_lt OrderedRing.zero_lt_one
    simpa only [AddCommMonoid.add_zero] using add_le_add ih h1

theorem pOrder_natCast_strictMono {m k : Nat} (h : m < k) : (m : S) < (k : S) := by
  have hm1 : m + 1 ≤ k := h
  have hlt : (m : S) < ((m + 1 : Nat) : S) := by
    rw [Semiring.natCast_succ]
    simpa only [AddCommMonoid.add_zero] using add_lt_right (m : S) OrderedRing.zero_lt_one
  exact Preorder.lt_of_lt_of_le hlt (pOrder_natCast_mono hm1)

theorem pOrder_two_pos : (0 : S) < 1 + 1 := by
  have h : (1 : S) < 1 + 1 := by
    simpa only [AddCommMonoid.add_zero] using add_lt_right (1 : S) OrderedRing.zero_lt_one
  exact Preorder.lt_trans OrderedRing.zero_lt_one h

def twoInv : S := (1 + 1 : S)⁻¹

theorem twoInv_add_twoInv : twoInv (S := S) + twoInv (S := S) = 1 := by
  unfold twoInv
  have h2 : (1 + 1 : S) ≠ 0 := pOrder_ne_of_gt pOrder_two_pos
  calc
    (1 + 1 : S)⁻¹ + (1 + 1 : S)⁻¹ = (1 + 1 : S) * (1 + 1 : S)⁻¹ := by
      rw [Semiring.right_distrib, Semiring.one_mul]
    _ = 1 := Field.mul_inv_cancel h2

theorem twoInv_pos (hcotrans : ∀ a b c : S, a < c → a < b ∨ b < c) :
    (0 : S) < twoInv (S := S) := by
  have hsum : (0 : S) < twoInv (S := S) + twoInv (S := S) := by
    rw [twoInv_add_twoInv]
    exact OrderedRing.zero_lt_one
  have hneg_lt : -twoInv (S := S) < twoInv (S := S) := by
    have h := add_lt_left hsum (-twoInv (S := S))
    simpa only [AddCommMonoid.zero_add, Semiring.add_assoc, AddCommGroup.add_neg_cancel,
      AddCommMonoid.add_zero] using h
  cases hcotrans (-twoInv (S := S)) 0 (twoInv (S := S)) hneg_lt with
  | inl hn =>
    have h := add_lt_right (twoInv (S := S)) hn
    simpa only [AddCommGroup.add_neg_cancel, AddCommMonoid.add_zero] using h
  | inr hp => exact hp

def twoInvPow : Nat → S
  | 0 => 1
  | n + 1 => twoInv * twoInvPow n

theorem twoInvPow_pos (hcotrans : ∀ a b c : S, a < c → a < b ∨ b < c) :
    ∀ n : Nat, (0 : S) < twoInvPow (S := S) n
  | 0 => OrderedRing.zero_lt_one
  | n + 1 => OrderedRing.mul_pos (twoInv_pos hcotrans) (twoInvPow_pos hcotrans n)

theorem order_mul_twoInvPow : ∀ n : Nat, ((order n : Nat) : S) * twoInvPow (S := S) n = 1
  | 0 => by
    simp only [order, twoInvPow, Semiring.natCast_one, Semiring.mul_one]
  | n + 1 => by
    have h2 : ((order (n + 1) : Nat) : S) = (1 + 1 : S) * ((order n : Nat) : S) := by
      have hm : order (n + 1) = order n + order n := Nat.two_mul (order n)
      rw [hm]
      have hcast : ∀ a b : Nat, ((a + b : Nat) : S) = (a : S) + (b : S) := by
        intro a b
        induction b with
        | zero => rw [Nat.add_zero, Semiring.natCast_zero, AddCommMonoid.add_zero]
        | succ b ih => rw [← Nat.add_assoc, Semiring.natCast_succ, ih, Semiring.natCast_succ, Semiring.add_assoc]
      rw [hcast, Semiring.right_distrib, Semiring.one_mul]
    rw [h2, twoInvPow]
    calc
      ((1 + 1 : S) * ((order n : Nat) : S)) * (twoInv * twoInvPow n)
        = ((1 + 1 : S) * twoInv) * (((order n : Nat) : S) * twoInvPow n) := by ac_rfl
      _ = 1 * 1 := by
        unfold twoInv
        rw [Field.mul_inv_cancel (pOrder_ne_of_gt pOrder_two_pos), order_mul_twoInvPow n]
      _ = 1 := Semiring.mul_one 1

theorem twoInvPow_antitone (hcotrans : ∀ a b c : S, a < c → a < b ∨ b < c)
    {m n : Nat} (hmn : m ≤ n) : twoInvPow (S := S) n ≤ twoInvPow (S := S) m := by
  induction hmn with
  | refl => exact le_refl _
  | @step k hmk ih =>
    have hu : (0 : S) < twoInv (S := S) := twoInv_pos hcotrans
    have hpk : (0 : S) < twoInvPow (S := S) k := twoInvPow_pos hcotrans k
    have hstep : twoInvPow (S := S) (k + 1) < twoInvPow (S := S) k := by
      have h1 : twoInv (S := S) < 1 := by
        have h := add_lt_left hu (twoInv (S := S))
        rw [AddCommMonoid.zero_add, twoInv_add_twoInv] at h
        exact h
      have hm := OrderedRing.mul_lt_mul_of_pos_right h1 hpk
      simpa only [twoInvPow, Semiring.one_mul] using hm
    exact le_trans (Preorder.le_of_lt hstep) ih

theorem constructive_inv_pos (hcotrans : ∀ a b c : S, a < c → a < b ∨ b < c)
    (hArch : ∀ x : S, ∃ n : Nat, x < (n : S)) {e : S} (he : 0 < e) : (0 : S) < e⁻¹ := by
  obtain ⟨M, hM⟩ := hArch e
  have hord : e < ((order (M + 1) : Nat) : S) := by
    have h1 : (M : S) < ((order M : Nat) : S) := pOrder_natCast_strictMono (lt_order M)
    have h2 : ((order M : Nat) : S) ≤ ((order (M + 1) : Nat) : S) :=
      pOrder_natCast_mono (order_mono (Nat.le_succ M))
    exact Preorder.lt_trans hM (Preorder.lt_of_lt_of_le h1 h2)
  have hu : (0 : S) < twoInvPow (S := S) (M + 1) := twoInvPow_pos hcotrans (M + 1)
  cases hcotrans 0 (e⁻¹) (twoInvPow (S := S) (M + 1)) hu with
  | inl hpos => exact hpos
  | inr hlt =>
    have hm1 := OrderedRing.mul_lt_mul_of_pos_left hlt he
    rw [Field.mul_inv_cancel (pOrder_ne_of_gt he)] at hm1
    have hm2 := OrderedRing.mul_lt_mul_of_pos_right hord hu
    rw [order_mul_twoInvPow (M + 1)] at hm2
    exact False.elim (Preorder.lt_irrefl (1 : S) (Preorder.lt_trans hm1 hm2))

theorem twoInvPow_small (hcotrans : ∀ a b c : S, a < c → a < b ∨ b < c)
    (hArch : ∀ x : S, ∃ n : Nat, x < (n : S)) {e : S} (he : 0 < e) :
    ∃ N : Nat, twoInvPow (S := S) (N + 1) < e := by
  obtain ⟨N, hN⟩ := hArch (e⁻¹)
  refine ⟨N, ?_⟩
  have hNo : e⁻¹ < ((order (N + 1) : Nat) : S) := by
    have h1 : (N : S) < ((order N : Nat) : S) := pOrder_natCast_strictMono (lt_order N)
    have h2 : ((order N : Nat) : S) ≤ ((order (N + 1) : Nat) : S) :=
      pOrder_natCast_mono (order_mono (Nat.le_succ N))
    exact Preorder.lt_trans hN (Preorder.lt_of_lt_of_le h1 h2)
  have hm1 := OrderedRing.mul_lt_mul_of_pos_left hNo he
  rw [Field.mul_inv_cancel (pOrder_ne_of_gt he)] at hm1
  have hu : (0 : S) < twoInvPow (S := S) (N + 1) := twoInvPow_pos hcotrans (N + 1)
  have hm2 := OrderedRing.mul_lt_mul_of_pos_right hm1 hu
  have hsimp : (e * ((order (N + 1) : Nat) : S)) * twoInvPow (S := S) (N + 1) = e := by
    calc
      (e * ((order (N + 1) : Nat) : S)) * twoInvPow (S := S) (N + 1)
        = e * (((order (N + 1) : Nat) : S) * twoInvPow (S := S) (N + 1)) := Semiring.mul_assoc _ _ _
      _ = e * 1 := by rw [order_mul_twoInvPow (N + 1)]
      _ = e := Semiring.mul_one e
  rw [Semiring.one_mul, hsimp] at hm2
  exact hm2

def orderHitSeq (f : Nat → Bool) (k : Nat) : S :=
  match searchUpTo f k with
  | PSum.inl _ => 0
  | PSum.inr w => twoInvPow (w.val + 1)

theorem orderHitSeq_nonneg (hcotrans : ∀ a b c : S, a < c → a < b ∨ b < c)
    (f : Nat → Bool) (k : Nat) : (0 : S) ≤ orderHitSeq f k := by
  unfold orderHitSeq
  cases searchUpTo f k with
  | inl _ => exact le_refl 0
  | inr w => exact Preorder.le_of_lt (twoInvPow_pos hcotrans (w.val + 1))

theorem orderHitSeq_const_of_least_hit {f : Nat → Bool} {n0 k : Nat}
    (hn0 : f n0 = true) (hmin : ∀ m, m < n0 → f m = false) (hk : n0 ≤ k) :
    orderHitSeq (S := S) f k = twoInvPow (n0 + 1) := by
  unfold orderHitSeq
  cases hs : searchUpTo f k with
  | inl hnone =>
    have hf := hnone n0 hk
    rw [hn0] at hf
    cases hf
  | inr w =>
    have heq : w.val = n0 := least_hit_unique w.property.2.1 w.property.2.2 hn0 hmin
    exact congrArg (fun j => twoInvPow (j + 1)) heq

theorem orderHitSeq_le_of_prefix_false (hcotrans : ∀ a b c : S, a < c → a < b ∨ b < c)
    {f : Nat → Bool} {N : Nat} (hfalse : ∀ m, m ≤ N → f m = false) (k : Nat) :
    orderHitSeq (S := S) f k ≤ twoInvPow (N + 1) := by
  unfold orderHitSeq
  cases hs : searchUpTo f k with
  | inl _ => exact Preorder.le_of_lt (twoInvPow_pos hcotrans (N + 1))
  | inr w =>
    have hgt : N ≤ w.val := by
      by_cases hle : w.val ≤ N
      · have hf := hfalse w.val hle
        rw [w.property.2.1] at hf
        cases hf
      · omega
    exact twoInvPow_antitone hcotrans (Nat.succ_le_succ hgt)

theorem orderHitSeq_cauchy (hcotrans : ∀ a b c : S, a < c → a < b ∨ b < c)
    (hArch : ∀ x : S, ∃ n : Nat, x < (n : S)) (f : Nat → Bool) :
    OrderCauchy (orderHitSeq (S := S) f) := by
  intro e he
  obtain ⟨N, hN⟩ := twoInvPow_small hcotrans hArch he
  refine ⟨N, fun m n hm hn => ?_⟩
  cases hs : searchUpTo f N with
  | inr w =>
    have h1 := orderHitSeq_const_of_least_hit (S := S) w.property.2.1 w.property.2.2
      (Nat.le_trans w.property.1 hm)
    have h2 := orderHitSeq_const_of_least_hit (S := S) w.property.2.1 w.property.2.2
      (Nat.le_trans w.property.1 hn)
    rw [h1, h2, AddCommGroup.sub_self]
    exact ⟨neg_lt_iff.mpr (by simpa only [AddCommGroup.neg_zero] using he), he⟩
  | inl hfalse =>
    have hm0 := orderHitSeq_nonneg (S := S) hcotrans f m
    have hn0 := orderHitSeq_nonneg (S := S) hcotrans f n
    have hmB := orderHitSeq_le_of_prefix_false (S := S) hcotrans hfalse m
    have hnB := orderHitSeq_le_of_prefix_false (S := S) hcotrans hfalse n
    have psub : ∀ {a b c d : S}, a ≤ b → c ≤ d → a - d ≤ b - c := by
      intro a b c d hab hcd
      have hn : -d ≤ -c := neg_le_iff.mpr (by simpa only [AddCommGroup.neg_neg] using hcd)
      simpa only [Ring.sub_eq_add_neg] using add_le_add hab hn
    have hupper : orderHitSeq (S := S) f m - orderHitSeq (S := S) f n ≤ twoInvPow (N + 1) := by
      simpa only [Ring.sub_eq_add_neg, AddCommGroup.neg_zero, AddCommMonoid.add_zero] using
        psub hmB hn0
    have hlower : -twoInvPow (N + 1) ≤ orderHitSeq (S := S) f m - orderHitSeq (S := S) f n := by
      simpa only [Ring.sub_eq_add_neg, AddCommMonoid.zero_add] using psub hm0 hnB
    exact ⟨Preorder.lt_of_lt_of_le
      (neg_lt_iff.mpr (by simpa only [AddCommGroup.neg_neg] using hN)) hlower,
      Preorder.lt_of_le_of_lt hupper hN⟩

theorem orderSeqLimit_unique (htight : ∀ x y : S, ¬ (x < y) → y ≤ x)
    (hcotrans : ∀ a b c : S, a < c → a < b ∨ b < c)
    {s : Nat → S} {l m : S} (hl : OrderSeqLimit s l) (hm : OrderSeqLimit s m) : l = m := by
  have half_pos_S : ∀ e : S, 0 < e → 0 < twoInv * e :=
    fun _ he => OrderedRing.mul_pos (twoInv_pos hcotrans) he
  have half_add_S : ∀ e : S, twoInv * e + twoInv * e = e := fun e => by
    rw [← Semiring.right_distrib, twoInv_add_twoInv, Semiring.one_mul]
  have hle : ∀ a b : S, OrderSeqLimit s a → OrderSeqLimit s b → a ≤ b := by
    intro a b ha hb
    apply htight
    intro hlt
    have hd : 0 < a - b := sub_pos_iff.mpr hlt
    obtain ⟨N1, hN1⟩ := ha (twoInv * (a - b)) (half_pos_S _ hd)
    obtain ⟨N2, hN2⟩ := hb (twoInv * (a - b)) (half_pos_S _ hd)
    let k := max N1 N2
    have h1 := (hN1 k (Nat.le_max_left _ _)).1
    have h2 := (hN2 k (Nat.le_max_right _ _)).2
    have h1' : a - s k < twoInv * (a - b) := by
      have hn := neg_lt_iff.mp h1
      simpa only [AddCommGroup.neg_sub] using hn
    have hsum := add_lt_add h1' h2
    have htel : (a - s k) + (s k - b) = a - b := by
      calc
        (a - s k) + (s k - b) = a + (-s k + (s k + -b)) := by
          simp only [Ring.sub_eq_add_neg, Semiring.add_assoc]
        _ = a + ((-s k + s k) + -b) := by rw [← Semiring.add_assoc (-s k)]
        _ = a - b := by
          rw [AddCommGroup.neg_add_cancel, AddCommMonoid.zero_add, ← Ring.sub_eq_add_neg]
    rw [htel, half_add_S] at hsum
    exact Preorder.lt_irrefl _ hsum
  exact IsPartialOrder.le_antisymm l m (hle l m hl hm) (hle m l hm hl)

theorem orderSeqLimit_const_tail (htight : ∀ x y : S, ¬ (x < y) → y ≤ x)
    (hcotrans : ∀ a b c : S, a < c → a < b ∨ b < c)
    {s : Nat → S} {l c : S} {N0 : Nat}
    (hl : OrderSeqLimit s l) (hc : ∀ k, N0 ≤ k → s k = c) : l = c := by
  have hconst : OrderSeqLimit s c := by
    intro e he
    refine ⟨N0, fun k hk => ?_⟩
    rw [hc k hk, AddCommGroup.sub_self]
    exact ⟨neg_lt_iff.mpr (by simpa only [AddCommGroup.neg_zero] using he), he⟩
  exact orderSeqLimit_unique htight hcotrans hl hconst

/-- Omniscience Reduction 2 (`Prop` form): Even without `DecidableLE S` and without `IsLinearOrder S`,
any tight cotransitive Archimedean field with total `Inv S` (`a ≠ 0 → a * a⁻¹ = 1`) and Cauchy
completion entails `LPO` (`0 Classical.choice`). Applying `hArch` to `l⁻¹` bounds any possible
first hit index in finite time. -/
theorem total_inv_complete_archimedean_implies_lpo
    (htight : ∀ x y : S, ¬ (x < y) → y ≤ x)
    (hcotrans : ∀ a b c : S, a < c → a < b ∨ b < c)
    (hArch : ∀ x : S, ∃ n : Nat, x < (n : S))
    (hComp : ∀ s : Nat → S, OrderCauchy s → ∃ l : S, OrderSeqLimit s l) : LPO := by
  intro f
  obtain ⟨l, hl⟩ := hComp (orderHitSeq (S := S) f) (orderHitSeq_cauchy hcotrans hArch f)
  obtain ⟨M, hM⟩ := hArch (l⁻¹)
  cases hs : searchUpTo f M with
  | inr w => exact Or.inr ⟨w.val, w.property.2.1⟩
  | inl hfalse =>
    refine Or.inl (fun n => ?_)
    cases hfn : f n with
    | false => rfl
    | true =>
      obtain ⟨w, _, _⟩ := searchUpTo_hit_of_true (Nat.le_refl n) hfn
      have hgt : M < w.val + 1 := by
        by_cases hle : w.val ≤ M
        · have hf := hfalse w.val hle
          rw [w.property.2.1] at hf
          cases hf
        · omega
      have hlc : l = twoInvPow (S := S) (w.val + 1) :=
        orderSeqLimit_const_tail htight hcotrans hl (fun k hk =>
          orderHitSeq_const_of_least_hit w.property.2.1 w.property.2.2 hk)
      have hl_pos : (0 : S) < l := by
        rw [hlc]
        exact twoInvPow_pos hcotrans (w.val + 1)
      have hlinv : l⁻¹ = ((order (w.val + 1) : Nat) : S) := by
        have hmul1 : l * l⁻¹ = 1 := Field.mul_inv_cancel (pOrder_ne_of_gt hl_pos)
        have hmul2 : l * ((order (w.val + 1) : Nat) : S) = 1 := by
          rw [hlc, CommRing.mul_comm, order_mul_twoInvPow (w.val + 1)]
        calc
          l⁻¹ = 1 * l⁻¹ := (Semiring.one_mul _).symm
          _ = (((order (w.val + 1) : Nat) : S) * l) * l⁻¹ := by
            rw [CommRing.mul_comm ((order (w.val + 1) : Nat) : S) l, hmul2]
          _ = ((order (w.val + 1) : Nat) : S) * (l * l⁻¹) := Semiring.mul_assoc _ _ _
          _ = ((order (w.val + 1) : Nat) : S) * 1 := by rw [hmul1]
          _ = ((order (w.val + 1) : Nat) : S) := Semiring.mul_one _
      rw [hlinv] at hM
      have hord : (M : S) < ((order (w.val + 1) : Nat) : S) :=
        Preorder.lt_trans (pOrder_natCast_strictMono hgt)
          (pOrder_natCast_strictMono (lt_order (w.val + 1)))
      exact False.elim (Preorder.lt_irrefl _ (Preorder.lt_trans hM hord))

/-- Omniscience Reduction 2 (`Type` form): With `Type`-valued Cauchy completion and Archimedean
selector, total `Field.inv` decides unbounded halting in `Type` without `DecidableLE` or `IsLinearOrder`. -/
def total_inv_selector_decides_halting
    (htight : ∀ x y : S, ¬ (x < y) → y ≤ x)
    (hcotrans : ∀ a b c : S, a < c → a < b ∨ b < c)
    (sel : ArchimedeanSelector S)
    (comp : (s : Nat → S) → OrderCauchy s → {l : S // OrderSeqLimit s l}) : HaltingDecider :=
  fun f =>
    let hArch : ∀ x : S, ∃ n : Nat, x < (n : S) := selector_archimedean sel
    let limPack := comp (orderHitSeq (S := S) f) (orderHitSeq_cauchy hcotrans hArch f)
    let l := limPack.val
    let hl := limPack.property
    let MPack := sel.select (l⁻¹)
    let M := MPack.val
    match hs : searchUpTo f M with
    | PSum.inr w => isTrue ⟨w.val, w.property.2.1⟩
    | PSum.inl hfalse =>
      isFalse (by
        rintro ⟨n, hfn⟩
        have hM : l⁻¹ < (M : S) := MPack.property
        obtain ⟨w, _, _⟩ := searchUpTo_hit_of_true (Nat.le_refl n) hfn
        have hgt : M < w.val + 1 := by
          by_cases hle : w.val ≤ M
          · have hf := hfalse w.val hle
            rw [w.property.2.1] at hf
            cases hf
          · omega
        have hlc : l = twoInvPow (S := S) (w.val + 1) :=
          orderSeqLimit_const_tail htight hcotrans hl (fun k hk =>
            orderHitSeq_const_of_least_hit w.property.2.1 w.property.2.2 hk)
        have hl_pos : (0 : S) < l := by
          rw [hlc]
          exact twoInvPow_pos hcotrans (w.val + 1)
        have hlinv : l⁻¹ = ((order (w.val + 1) : Nat) : S) := by
          have hmul1 : l * l⁻¹ = 1 := Field.mul_inv_cancel (pOrder_ne_of_gt hl_pos)
          have hmul2 : l * ((order (w.val + 1) : Nat) : S) = 1 := by
            rw [hlc, CommRing.mul_comm, order_mul_twoInvPow (w.val + 1)]
          calc
            l⁻¹ = 1 * l⁻¹ := (Semiring.one_mul _).symm
            _ = (((order (w.val + 1) : Nat) : S) * l) * l⁻¹ := by
              rw [CommRing.mul_comm ((order (w.val + 1) : Nat) : S) l, hmul2]
            _ = ((order (w.val + 1) : Nat) : S) * (l * l⁻¹) := Semiring.mul_assoc _ _ _
            _ = ((order (w.val + 1) : Nat) : S) * 1 := by rw [hmul1]
            _ = ((order (w.val + 1) : Nat) : S) := Semiring.mul_one _
        rw [hlinv] at hM
        have hord : (M : S) < ((order (w.val + 1) : Nat) : S) :=
          Preorder.lt_trans (pOrder_natCast_strictMono hgt)
            (pOrder_natCast_strictMono (lt_order (w.val + 1)))
        exact Preorder.lt_irrefl _ (Preorder.lt_trans hM hord))

end TotalInvWithoutDecidableOrder

/-! ### Omniscience Reduction 3: `IsLinearOrder` + dyadic halving + Eudoxus Archimedean +
Cauchy completion entails `LLPO`, WITHOUT `DecidableLE` and WITHOUT `Field` / `Inv`. -/

section LinearOrderWithoutFieldOrDecidable
variable {S : Type u} [CommRing S] [LE S] [LT S] [LawfulOrderLT S] [IsLinearOrder S] [OrderedRing S]

def RingAbsLt (x e : S) : Prop := -e < x ∧ x < e

def RingCauchy (s : Nat → S) : Prop :=
  ∀ e : S, 0 < e → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → RingAbsLt (s m - s n) e

def RingSeqLimit (s : Nat → S) (l : S) : Prop :=
  ∀ e : S, 0 < e → ∃ N : Nat, ∀ n : Nat, N ≤ n → RingAbsLt (s n - l) e

def EudoxusArchimedean (S : Type u) [CommRing S] [LT S] : Prop :=
  ∀ x y : S, 0 < y → ∃ n : Nat, x < ((n : Nat) : S) * y

def halfPow (halfOp : S → S) : Nat → S
  | 0 => 1
  | n + 1 => halfOp (halfPow halfOp n)

theorem ring_lt_of_not_le {a b : S} (h : ¬ a ≤ b) : b < a :=
  lt_iff_le_and_not_ge.mpr ⟨(IsLinearOrder.le_total a b).resolve_left h, h⟩

theorem ring_not_lt_of_le {a b : S} (h : a ≤ b) : ¬ b < a :=
  fun hn => (lt_iff_le_and_not_ge.mp hn).2 h

theorem halfOp_pos {halfOp : S → S} (htwo : ∀ x : S, halfOp x + halfOp x = x)
    {x : S} (hx : 0 < x) : 0 < halfOp x := by
  apply ring_lt_of_not_le
  intro hle
  have hsum : halfOp x + halfOp x ≤ 0 := by
    simpa only [AddCommMonoid.add_zero] using add_le_add hle hle
  rw [htwo x] at hsum
  exact ring_not_lt_of_le hsum hx

theorem halfPow_pos {halfOp : S → S} (htwo : ∀ x : S, halfOp x + halfOp x = x) :
    ∀ n : Nat, (0 : S) < halfPow halfOp n
  | 0 => OrderedRing.zero_lt_one
  | n + 1 => halfOp_pos htwo (halfPow_pos htwo n)

theorem halfPow_antitone {halfOp : S → S} (htwo : ∀ x : S, halfOp x + halfOp x = x)
    {m n : Nat} (hmn : m ≤ n) : halfPow halfOp n ≤ halfPow halfOp m := by
  induction hmn with
  | refl => exact le_refl _
  | @step k hmk ih =>
    have hp : (0 : S) < halfPow halfOp (k + 1) := halfPow_pos htwo (k + 1)
    have hlt : halfPow halfOp (k + 1) < halfPow halfOp k := by
      have h := add_lt_left hp (halfPow halfOp (k + 1))
      rw [AddCommMonoid.zero_add] at h
      have hdef : halfPow halfOp (k + 1) + halfPow halfOp (k + 1) = halfPow halfOp k :=
        htwo (halfPow halfOp k)
      rw [hdef] at h
      exact h
    exact le_trans (Preorder.le_of_lt hlt) ih

theorem ring_natCast_add (a b : Nat) : ((a + b : Nat) : S) = (a : S) + (b : S) := by
  induction b with
  | zero => rw [Nat.add_zero, Semiring.natCast_zero, AddCommMonoid.add_zero]
  | succ b ih => rw [← Nat.add_assoc, Semiring.natCast_succ, ih, Semiring.natCast_succ, Semiring.add_assoc]

theorem order_mul_halfPow {halfOp : S → S} (htwo : ∀ x : S, halfOp x + halfOp x = x) :
    ∀ n : Nat, ((order n : Nat) : S) * halfPow halfOp n = 1
  | 0 => by simp only [order, halfPow, Semiring.natCast_one, Semiring.one_mul]
  | n + 1 => by
    have h2 : ((order (n + 1) : Nat) : S) = ((order n : Nat) : S) + ((order n : Nat) : S) := by
      have hm : order (n + 1) = order n + order n := Nat.two_mul (order n)
      rw [hm]
      exact ring_natCast_add (order n) (order n)
    rw [h2, halfPow, Semiring.right_distrib, ← Semiring.left_distrib, htwo, order_mul_halfPow htwo n]

theorem ring_natCast_pos_of_pos {n : Nat} (hn : 0 < n) : (0 : S) < (n : S) := by
  induction n with
  | zero => cases hn
  | succ k ih =>
    cases k with
    | zero =>
      rw [Semiring.natCast_one]
      exact OrderedRing.zero_lt_one
    | succ j =>
      rw [Semiring.natCast_succ]
      have hk : (0 : S) < ((j + 1 : Nat) : S) := ih (Nat.succ_pos j)
      have h1 : (0 : S) < 1 := OrderedRing.zero_lt_one
      simpa only [AddCommMonoid.add_zero] using add_lt_add hk h1

theorem ring_natCast_mul_le_left : ∀ (m : Nat) {x y : S}, x ≤ y → ((m : Nat) : S) * x ≤ ((m : Nat) : S) * y
  | 0, _, _, _ => by
    simp only [Semiring.natCast_zero, Semiring.zero_mul]
    exact le_refl 0
  | m + 1, x, y, hxy => by
    simp only [Semiring.natCast_succ, Semiring.right_distrib, Semiring.one_mul]
    exact add_le_add (ring_natCast_mul_le_left m hxy) hxy

theorem halfPow_small {halfOp : S → S} (htwo : ∀ x : S, halfOp x + halfOp x = x)
    (hEudox : EudoxusArchimedean S) {e : S} (he : 0 < e) :
    ∃ N : Nat, halfPow halfOp (N + 1) < e := by
  obtain ⟨N, hN⟩ := hEudox 1 e he
  refine ⟨N, ?_⟩
  have hord_gt : N < order (N + 1) :=
    Nat.lt_of_lt_of_le (lt_order N) (order_mono (Nat.le_succ N))
  have hcast_lt : ((N : Nat) : S) < ((order (N + 1) : Nat) : S) := by
    have hd : 0 < order (N + 1) - N := Nat.sub_pos_of_lt hord_gt
    have hsplit : order (N + 1) = N + (order (N + 1) - N) :=
      (Nat.add_sub_of_le (Nat.le_of_lt hord_gt)).symm
    rw [hsplit, ring_natCast_add]
    simpa only [AddCommMonoid.add_zero] using add_lt_right (N : S) (ring_natCast_pos_of_pos hd)
  have hm := OrderedRing.mul_lt_mul_of_pos_right hcast_lt he
  have h1lt : (1 : S) < ((order (N + 1) : Nat) : S) * e := Preorder.lt_trans hN hm
  rw [← order_mul_halfPow htwo (N + 1)] at h1lt
  apply ring_lt_of_not_le
  intro hle
  exact ring_not_lt_of_le (ring_natCast_mul_le_left (order (N + 1)) hle) h1lt

def altHitSeq (halfOp : S → S) (f : Nat → Bool) (k : Nat) : S :=
  match searchUpTo f k with
  | PSum.inl _ => 0
  | PSum.inr w =>
    if w.val % 2 = 0 then halfPow halfOp (w.val + 1) else -halfPow halfOp (w.val + 1)

theorem altHitSeq_const_of_least_hit (halfOp : S → S) {f : Nat → Bool} {n0 k : Nat}
    (hn0 : f n0 = true) (hmin : ∀ m, m < n0 → f m = false) (hk : n0 ≤ k) :
    altHitSeq halfOp f k =
      (if n0 % 2 = 0 then halfPow halfOp (n0 + 1) else -halfPow halfOp (n0 + 1)) := by
  unfold altHitSeq
  cases hs : searchUpTo f k with
  | inl hnone =>
    have hf := hnone n0 hk
    rw [hn0] at hf
    cases hf
  | inr w =>
    have heq : w.val = n0 := least_hit_unique w.property.2.1 w.property.2.2 hn0 hmin
    exact congrArg (fun j => if j % 2 = 0 then halfPow halfOp (j + 1) else -halfPow halfOp (j + 1)) heq

theorem altHitSeq_bounds_of_prefix_false {halfOp : S → S}
    (htwo : ∀ x : S, halfOp x + halfOp x = x)
    {f : Nat → Bool} {N : Nat} (hfalse : ∀ m, m ≤ N → f m = false) (k : Nat) :
    -halfPow halfOp (N + 1) ≤ altHitSeq halfOp f k ∧
      altHitSeq halfOp f k ≤ halfPow halfOp (N + 1) := by
  have hpN : (0 : S) ≤ halfPow halfOp (N + 1) := Preorder.le_of_lt (halfPow_pos htwo (N + 1))
  have hnN : -halfPow halfOp (N + 1) ≤ 0 :=
    neg_le_iff.mpr (by simpa only [AddCommGroup.neg_zero] using hpN)
  unfold altHitSeq
  cases hs : searchUpTo f k with
  | inl _ => exact ⟨hnN, hpN⟩
  | inr w =>
    have hgt : N ≤ w.val := by
      by_cases hle : w.val ≤ N
      · have hf := hfalse w.val hle
        rw [w.property.2.1] at hf
        cases hf
      · omega
    have hant : halfPow halfOp (w.val + 1) ≤ halfPow halfOp (N + 1) :=
      halfPow_antitone htwo (Nat.succ_le_succ hgt)
    have hpw : (0 : S) ≤ halfPow halfOp (w.val + 1) :=
      Preorder.le_of_lt (halfPow_pos htwo (w.val + 1))
    by_cases hpar : w.val % 2 = 0
    · simp only [hpar, if_true]
      exact ⟨le_trans hnN hpw, hant⟩
    · simp only [hpar, if_false]
      have hneg_ant : -halfPow halfOp (N + 1) ≤ -halfPow halfOp (w.val + 1) :=
        neg_le_iff.mpr (by simpa only [AddCommGroup.neg_neg] using hant)
      have hneg_np : -halfPow halfOp (w.val + 1) ≤ 0 :=
        neg_le_iff.mpr (by simpa only [AddCommGroup.neg_zero] using hpw)
      exact ⟨hneg_ant, le_trans hneg_np hpN⟩

theorem altHitSeq_cauchy {halfOp : S → S} (htwo : ∀ x : S, halfOp x + halfOp x = x)
    (hEudox : EudoxusArchimedean S) (f : Nat → Bool) :
    RingCauchy (altHitSeq halfOp f) := by
  intro e he
  obtain ⟨N, hN⟩ := halfPow_small htwo (halfOp := halfOp) hEudox (halfOp_pos htwo he)
  refine ⟨N, fun m n hm hn => ?_⟩
  cases hs : searchUpTo f N with
  | inr w =>
    have h1 := altHitSeq_const_of_least_hit halfOp w.property.2.1 w.property.2.2
      (Nat.le_trans w.property.1 hm)
    have h2 := altHitSeq_const_of_least_hit halfOp w.property.2.1 w.property.2.2
      (Nat.le_trans w.property.1 hn)
    rw [h1, h2, AddCommGroup.sub_self]
    exact ⟨neg_lt_iff.mpr (by simpa only [AddCommGroup.neg_zero] using he), he⟩
  | inl hfalse =>
    have hbm := altHitSeq_bounds_of_prefix_false htwo hfalse m
    have hbn := altHitSeq_bounds_of_prefix_false htwo hfalse n
    have h2N : halfPow halfOp (N + 1) + halfPow halfOp (N + 1) < e := by
      have hs2 := add_lt_add hN hN
      rw [htwo e] at hs2
      exact hs2
    have hup : altHitSeq halfOp f m - altHitSeq halfOp f n ≤
        halfPow halfOp (N + 1) + halfPow halfOp (N + 1) := by
      have hn_neg : -altHitSeq halfOp f n ≤ halfPow halfOp (N + 1) :=
        neg_le_iff.mpr (by simpa only [AddCommGroup.neg_neg] using hbn.1)
      simpa only [Ring.sub_eq_add_neg] using add_le_add hbm.2 hn_neg
    have hlo : -(halfPow halfOp (N + 1) + halfPow halfOp (N + 1)) ≤
        altHitSeq halfOp f m - altHitSeq halfOp f n := by
      have hn_neg : -halfPow halfOp (N + 1) ≤ -altHitSeq halfOp f n :=
        neg_le_iff.mpr (by simpa only [AddCommGroup.neg_neg] using hbn.2)
      have hs2 := add_le_add hbm.1 hn_neg
      simpa only [AddCommGroup.neg_add, Ring.sub_eq_add_neg] using hs2
    exact ⟨Preorder.lt_of_lt_of_le
      (neg_lt_iff.mpr (by simpa only [AddCommGroup.neg_neg] using h2N)) hlo,
      Preorder.lt_of_le_of_lt hup h2N⟩

/-- Omniscience Reduction 3: Even without `DecidableLE S` and without `Field S` or `Inv S`,
any linearly ordered commutative ring (`IsLinearOrder S : a ≤ b ∨ b ≤ a`) with dyadic halving,
Eudoxus Archimedeanness, and Cauchy completion entails `LLPO` (`0 Classical.choice`). -/
theorem linear_order_complete_archimedean_implies_llpo
    {halfOp : S → S} (htwo : ∀ x : S, halfOp x + halfOp x = x)
    (hEudox : EudoxusArchimedean S)
    (hComp : ∀ s : Nat → S, RingCauchy s → ∃ l : S, RingSeqLimit s l) : LLPO := by
  intro f huniq
  obtain ⟨l, hl⟩ := hComp (altHitSeq halfOp f) (altHitSeq_cauchy htwo hEudox f)
  cases IsLinearOrder.le_total (0 : S) l with
  | inl hnonneg =>
    refine Or.inr (fun j => ?_)
    cases hfj : f (2 * j + 1) with
    | false => rfl
    | true =>
      have hmin : ∀ m, m < 2 * j + 1 → f m = false := by
        intro m hm
        cases hfm : f m with
        | false => rfl
        | true =>
          have heq := huniq m (2 * j + 1) hfm hfj
          omega
      let c := halfPow halfOp (2 * j + 2)
      obtain ⟨N, hN⟩ := hl c (halfPow_pos htwo (2 * j + 2))
      let k := max N (2 * j + 1)
      have hstep := (hN k (Nat.le_max_left N (2 * j + 1))).1
      have hc := altHitSeq_const_of_least_hit halfOp hfj hmin (Nat.le_max_right N (2 * j + 1))
      have hodd : (2 * j + 1) % 2 ≠ 0 := by omega
      simp only [hodd, if_false] at hc
      rw [hc] at hstep
      have hstep2 := add_lt_right c hstep
      have hsimpL : c + -c = (0 : S) := AddCommGroup.add_neg_cancel c
      have hsimpR : c + (-c - l) = -l := by
        calc
          c + (-c - l) = (c + -c) + -l := by
            simp only [Ring.sub_eq_add_neg, Semiring.add_assoc]
          _ = -l := by rw [AddCommGroup.add_neg_cancel, AddCommMonoid.zero_add]
      rw [hsimpL, hsimpR] at hstep2
      have hl_neg : l < 0 := by
        have hn := add_lt_left hstep2 l
        simpa only [AddCommMonoid.zero_add, AddCommGroup.neg_add_cancel] using hn
      exact False.elim (ring_not_lt_of_le hnonneg hl_neg)
  | inr hnonpos =>
    refine Or.inl (fun j => ?_)
    cases hfj : f (2 * j) with
    | false => rfl
    | true =>
      have hmin : ∀ m, m < 2 * j → f m = false := by
        intro m hm
        cases hfm : f m with
        | false => rfl
        | true =>
          have heq := huniq m (2 * j) hfm hfj
          omega
      let c := halfPow halfOp (2 * j + 1)
      obtain ⟨N, hN⟩ := hl c (halfPow_pos htwo (2 * j + 1))
      let k := max N (2 * j)
      have hstep := (hN k (Nat.le_max_left N (2 * j))).2
      have hc := altHitSeq_const_of_least_hit halfOp hfj hmin (Nat.le_max_right N (2 * j))
      have heven : (2 * j) % 2 = 0 := by omega
      simp only [heven, if_true] at hc
      rw [hc] at hstep
      have hstep2 := add_lt_right (-c) hstep
      have hsimpL : -c + (c - l) = -l := by
        calc
          -c + (c - l) = (-c + c) + -l := by
            simp only [Ring.sub_eq_add_neg, Semiring.add_assoc]
          _ = -l := by rw [AddCommGroup.neg_add_cancel, AddCommMonoid.zero_add]
      have hsimpR : -c + c = (0 : S) := AddCommGroup.neg_add_cancel c
      rw [hsimpL, hsimpR] at hstep2
      have hl_pos : (0 : S) < l := by
        have hn := add_lt_left hstep2 l
        simpa only [AddCommGroup.neg_add_cancel, AddCommMonoid.zero_add] using hn
      exact False.elim (ring_not_lt_of_le hnonpos hl_pos)

end LinearOrderWithoutFieldOrDecidable

/-! ### Part 3a: Option (i) constructive tight-order / apartness local calculus and F2 bridge -/

/-- Order apartness (`x < y ∨ y < x`), avoiding `DecidableEq`, `IsLinearOrder`, and total `Inv`. -/
def Apart {S : Type u} [LT S] (x y : S) : Prop := x < y ∨ y < x

/-- Symmetric strict interval bound `-e < x ∧ x < e`, avoiding `DecidableLE`-based `mag`. -/
def AbsClose {S : Type u} [LT S] [Neg S] (x e : S) : Prop := -e < x ∧ x < e

/-- Option (i) constructive real-calculus host over a partially ordered commutative ring:
partial inverse guarded by `Apart x 0`, cotransitivity, tightness, nonnegativity of products
and squares, and positive binary meet. Carries NO `DecidableLE`, NO `IsLinearOrder`,
NO total `Inv`/`Field`, NO `Archimedean`, and NO `Completion`. -/
structure ConstructiveRealHost (S : Type u) [CommRing S] [LE S] [LT S]
    [LawfulOrderLT S] [IsPartialOrder S] [OrderedRing S] : Type u where
  pinv : (x : S) → Apart x 0 → S
  mul_pinv : ∀ (x : S) (hx : Apart x 0), x * pinv x hx = 1
  pinv_pos : ∀ (x : S) (hx : 0 < x), 0 < pinv x (Or.inr hx)
  cotrans : ∀ a b c : S, a < c → a < b ∨ b < c
  tight_le : ∀ a b : S, ¬ (a < b) → b ≤ a
  mul_nonneg : ∀ a b : S, 0 ≤ a → 0 ≤ b → 0 ≤ a * b
  sq_nonneg : ∀ x : S, 0 ≤ x * x
  posMeet : ∀ a b : S, 0 < a → 0 < b → {m : S // 0 < m ∧ m ≤ a ∧ m ≤ b}

section ConstructiveTightCalculus
variable {S : Type u} [CommRing S] [LE S] [LT S]
  [LawfulOrderLT S] [IsPartialOrder S] [OrderedRing S]

local instance : Std.Associative (fun a b : S => a + b) := ⟨Semiring.add_assoc⟩
local instance : Std.Commutative (fun a b : S => a + b) := ⟨Semiring.add_comm⟩
local instance : Std.Associative (fun a b : S => a * b) := ⟨Semiring.mul_assoc⟩
local instance : Std.Commutative (fun a b : S => a * b) := ⟨CommRing.mul_comm⟩

theorem cNot_lt_of_le {a b : S} (h : a ≤ b) : ¬ (b < a) :=
  fun hba => (lt_iff_le_and_not_ge.mp hba).2 h

theorem cTwo_pos : (0 : S) < 1 + 1 := by
  have h1 : (0 : S) < 1 := OrderedRing.zero_lt_one
  have h2 : (1 : S) < 1 + 1 := by simpa only [AddCommMonoid.add_zero] using add_lt_right (1 : S) h1
  exact Preorder.lt_trans h1 h2

/-- Apartness-guarded division `num * pinv den hden`. -/
def pdiv (H : ConstructiveRealHost S) (num den : S) (hden : Apart den 0) : S :=
  num * H.pinv den hden

def cHalf (H : ConstructiveRealHost S) (x : S) : S :=
  pdiv H x (1 + 1) (Or.inr cTwo_pos)

theorem pinv_eq_of_mul_eq_one (H : ConstructiveRealHost S) {x u : S}
    (hx : Apart x 0) (hu : x * u = 1) : H.pinv x hx = u := by
  calc
    H.pinv x hx = H.pinv x hx * 1 := (Semiring.mul_one _).symm
    _ = H.pinv x hx * (x * u) := by rw [hu]
    _ = (x * H.pinv x hx) * u := by ac_rfl
    _ = 1 * u := by rw [H.mul_pinv x hx]
    _ = u := Semiring.one_mul u

theorem pinv_neg_of_neg (H : ConstructiveRealHost S) {x : S} (hx : x < 0) :
    H.pinv x (Or.inl hx) < 0 := by
  have hx' : (0 : S) < -x := neg_pos_iff.mpr hx
  let u := H.pinv (-x) (Or.inr hx')
  have hu_pos : (0 : S) < u := H.pinv_pos (-x) hx'
  have hmul : x * (-u) = 1 := by
    calc
      x * (-u) = (-x) * u := by rw [Ring.mul_neg, ← Ring.neg_mul]
      _ = 1 := H.mul_pinv (-x) (Or.inr hx')
  rw [pinv_eq_of_mul_eq_one H (Or.inl hx) hmul]
  exact neg_lt_iff.mpr (by simpa only [AddCommGroup.neg_zero] using hu_pos)

theorem cHalf_pos (H : ConstructiveRealHost S) {x : S} (hx : 0 < x) : 0 < cHalf H x :=
  OrderedRing.mul_pos hx (H.pinv_pos (1 + 1) cTwo_pos)

theorem cHalf_two_mul (H : ConstructiveRealHost S) (x : S) :
    cHalf H ((1 + 1) * x) = x := by
  unfold cHalf pdiv
  calc
    ((1 + 1) * x) * H.pinv (1 + 1) (Or.inr cTwo_pos)
      = ((1 + 1) * H.pinv (1 + 1) (Or.inr cTwo_pos)) * x := by ac_rfl
    _ = 1 * x := by rw [H.mul_pinv (1 + 1) (Or.inr cTwo_pos)]
    _ = x := Semiring.one_mul x

theorem cHalf_add (H : ConstructiveRealHost S) (x : S) :
    cHalf H x + cHalf H x = x := by
  unfold cHalf pdiv
  calc
    x * H.pinv (1 + 1) (Or.inr cTwo_pos) + x * H.pinv (1 + 1) (Or.inr cTwo_pos)
      = x * ((1 + 1) * H.pinv (1 + 1) (Or.inr cTwo_pos)) := by
          simp only [Semiring.left_distrib, Semiring.right_distrib, Semiring.one_mul]
    _ = x * 1 := by rw [H.mul_pinv (1 + 1) (Or.inr cTwo_pos)]
    _ = x := Semiring.mul_one x

theorem cHalf_lt (H : ConstructiveRealHost S) {x : S} (hx : 0 < x) : cHalf H x < x := by
  have h := add_lt_right (cHalf H x) (cHalf_pos H hx)
  simpa only [AddCommMonoid.add_zero, cHalf_add H x] using h

theorem pdiv_mul_cancel (H : ConstructiveRealHost S) (x b : S) (hb : Apart b 0) :
    pdiv H x b hb * b = x := by
  unfold pdiv
  calc
    (x * H.pinv b hb) * b = x * (b * H.pinv b hb) := by ac_rfl
    _ = x * 1 := by rw [H.mul_pinv b hb]
    _ = x := Semiring.mul_one x

theorem absClose_zero {e : S} (he : 0 < e) : AbsClose (0 : S) e :=
  ⟨neg_lt_iff.mpr (by simpa only [AddCommGroup.neg_zero] using he), he⟩

theorem absClose_neg {x e : S} (h : AbsClose x e) : AbsClose (-x) e :=
  ⟨neg_lt_iff.mpr (by simpa only [AddCommGroup.neg_neg] using h.2),
   neg_lt_iff.mp h.1⟩

theorem absClose_mono {x d e : S} (h : AbsClose x d) (hde : d ≤ e) : AbsClose x e :=
  ⟨Preorder.lt_of_le_of_lt (neg_le_iff.mpr (by simpa only [AddCommGroup.neg_neg] using hde)) h.1,
   Preorder.lt_of_lt_of_le h.2 hde⟩

theorem absClose_add {x y a b : S} (hx : AbsClose x a) (hy : AbsClose y b) :
    AbsClose (x + y) (a + b) :=
  ⟨by simpa only [AddCommGroup.neg_add] using add_lt_add hx.1 hy.1,
   add_lt_add hx.2 hy.2⟩

/-- Sign-split-free product bound in any constructive tight ordered ring:
`(a + x)(b ± y) + (a - x)(b ∓ y) = 2(ab ± xy) > 0`. -/
theorem absClose_mul (H : ConstructiveRealHost S) {x y a b : S}
    (hx : AbsClose x a) (hy : AbsClose y b) : AbsClose (x * y) (a * b) := by
  have hapx : (0 : S) < a + x := by
    simpa only [AddCommGroup.add_neg_cancel] using add_lt_right a hx.1
  have hamx : (0 : S) < a - x := sub_pos_iff.mpr hx.2
  have hbpy : (0 : S) < b + y := by
    simpa only [AddCommGroup.add_neg_cancel] using add_lt_right b hy.1
  have hbmy : (0 : S) < b - y := sub_pos_iff.mpr hy.2
  have hsum_lo : (0 : S) < (a + x) * (b + y) + (a - x) * (b - y) := by
    simpa only [AddCommMonoid.add_zero] using
      add_lt_add (OrderedRing.mul_pos hapx hbpy) (OrderedRing.mul_pos hamx hbmy)
  have hid_lo : (a + x) * (b + y) + (a - x) * (b - y) = (1 + 1) * (a * b + x * y) := by
    calc
      (a + x) * (b + y) + (a - x) * (b - y)
        = (a * y + -(a * y)) + (x * b + -(x * b)) + ((a * b + a * b) + (x * y + x * y)) := by
            simp only [Ring.sub_eq_add_neg, Semiring.left_distrib, Semiring.right_distrib,
              Ring.neg_mul, Ring.mul_neg, AddCommGroup.neg_add, AddCommGroup.neg_neg,
              Semiring.add_assoc, Semiring.add_comm, AddCommMonoid.add_left_comm]
      _ = (1 + 1) * (a * b + x * y) := by
            rw [AddCommGroup.add_neg_cancel, AddCommGroup.add_neg_cancel,
              AddCommMonoid.zero_add, AddCommMonoid.zero_add]
            simp only [Semiring.right_distrib, Semiring.left_distrib, Semiring.one_mul,
              Semiring.add_assoc, Semiring.add_comm]
  rw [hid_lo] at hsum_lo
  have hlo_pos : (0 : S) < a * b + x * y := by
    simpa only [cHalf_two_mul H] using cHalf_pos H hsum_lo
  have hlo : -(a * b) < x * y := by
    simpa only [AddCommMonoid.add_zero, ← Semiring.add_assoc, AddCommGroup.neg_add_cancel,
      AddCommMonoid.zero_add] using add_lt_right (-(a * b)) hlo_pos
  have hsum_hi : (0 : S) < (a + x) * (b - y) + (a - x) * (b + y) := by
    simpa only [AddCommMonoid.add_zero] using
      add_lt_add (OrderedRing.mul_pos hapx hbmy) (OrderedRing.mul_pos hamx hbpy)
  have hid_hi : (a + x) * (b - y) + (a - x) * (b + y) = (1 + 1) * (a * b - x * y) := by
    calc
      (a + x) * (b - y) + (a - x) * (b + y)
        = (a * y + -(a * y)) + (x * b + -(x * b)) + ((a * b + a * b) + (-(x * y) + -(x * y))) := by
            simp only [Ring.sub_eq_add_neg, Semiring.left_distrib, Semiring.right_distrib,
              Ring.neg_mul, Ring.mul_neg, AddCommGroup.neg_add,
              Semiring.add_assoc, Semiring.add_comm, AddCommMonoid.add_left_comm]
      _ = (1 + 1) * (a * b - x * y) := by
            rw [AddCommGroup.add_neg_cancel, AddCommGroup.add_neg_cancel,
              AddCommMonoid.zero_add, AddCommMonoid.zero_add]
            simp only [Ring.sub_eq_add_neg, Semiring.right_distrib, Semiring.left_distrib,
              Semiring.one_mul, Ring.mul_neg, AddCommGroup.neg_add, Semiring.add_assoc]
  rw [hid_hi] at hsum_hi
  have hhi_pos : (0 : S) < a * b - x * y := by
    simpa only [cHalf_two_mul H] using cHalf_pos H hsum_hi
  exact ⟨hlo, sub_pos_iff.mp hhi_pos⟩

/-- Constructive positive majorant `1 + x^2` without `absVal` or `DecidableLE`. -/
def sqBound (x : S) : S := 1 + x * x

theorem sqBound_pos (H : ConstructiveRealHost S) (x : S) : 0 < sqBound x :=
  Preorder.lt_of_lt_of_le OrderedRing.zero_lt_one
    (by simpa only [sqBound, AddCommMonoid.add_zero] using add_le_add (le_refl (1 : S)) (H.sq_nonneg x))

theorem absClose_sqBound (H : ConstructiveRealHost S) (x : S) : AbsClose x (sqBound x) := by
  have h1 : (0 : S) < 1 := OrderedRing.zero_lt_one
  have hs_lo : (0 : S) ≤ (1 + x) * (1 + x) + x * x := by
    simpa only [AddCommMonoid.add_zero] using add_le_add (H.sq_nonneg (1 + x)) (H.sq_nonneg x)
  have hle_lo : (1 : S) ≤ 1 + ((1 + x) * (1 + x) + x * x) := by
    simpa only [AddCommMonoid.add_zero] using add_le_add (le_refl (1 : S)) hs_lo
  have hlo2 : (0 : S) < 1 + ((1 + x) * (1 + x) + x * x) := Preorder.lt_of_lt_of_le h1 hle_lo
  have hid_lo : 1 + ((1 + x) * (1 + x) + x * x) = (1 + 1) * (sqBound x + x) := by
    unfold sqBound
    simp only [Semiring.left_distrib, Semiring.right_distrib, Semiring.one_mul, Semiring.mul_one]
    ac_rfl
  rw [hid_lo] at hlo2
  have hlo_pos : (0 : S) < sqBound x + x := by
    simpa only [cHalf_two_mul H] using cHalf_pos H hlo2
  have hlo : -sqBound x < x := by
    simpa only [AddCommMonoid.add_zero, ← Semiring.add_assoc, AddCommGroup.neg_add_cancel,
      AddCommMonoid.zero_add] using add_lt_right (-sqBound x) hlo_pos
  have hs_hi : (0 : S) ≤ (1 - x) * (1 - x) + x * x := by
    simpa only [AddCommMonoid.add_zero] using add_le_add (H.sq_nonneg (1 - x)) (H.sq_nonneg x)
  have hle_hi : (1 : S) ≤ 1 + ((1 - x) * (1 - x) + x * x) := by
    simpa only [AddCommMonoid.add_zero] using add_le_add (le_refl (1 : S)) hs_hi
  have hhi2 : (0 : S) < 1 + ((1 - x) * (1 - x) + x * x) := Preorder.lt_of_lt_of_le h1 hle_hi
  have hid_hi : 1 + ((1 - x) * (1 - x) + x * x) = (1 + 1) * (sqBound x - x) := by
    unfold sqBound
    simp only [Ring.sub_eq_add_neg, Semiring.left_distrib, Semiring.right_distrib,
      Ring.neg_mul, Ring.mul_neg, AddCommGroup.neg_add, AddCommGroup.neg_neg,
      Semiring.one_mul, Semiring.mul_one]
    ac_rfl
  rw [hid_hi] at hhi2
  have hhi_pos : (0 : S) < sqBound x - x := by
    simpa only [cHalf_two_mul H] using cHalf_pos H hhi2
  exact ⟨hlo, sub_pos_iff.mp hhi_pos⟩

/-- Constructive punctured limit using apartness `Apart h 0`. -/
def ConstructiveLimit (_H : ConstructiveRealHost S)
    (q : (h : S) → Apart h 0 → S) (l : S) : Prop :=
  ∀ e, 0 < e → ∃ d, 0 < d ∧ ∀ h (hne : Apart h 0), AbsClose h d → AbsClose (q h hne - l) e

/-- Constructive difference-quotient derivative with apartness-guarded division. -/
def HasConstructiveDerivAt (H : ConstructiveRealHost S) (f : S → S) (a v : S) : Prop :=
  ConstructiveLimit H (fun h hne => pdiv H (f (a + h) - f a) h hne) v

def ConstructiveLocalMax (f : S → S) (a : S) : Prop :=
  ∃ r, 0 < r ∧ ∀ h, AbsClose h r → f (a + h) ≤ f a

def ConstructiveUnitLocalMax (f : S → S) (a : S) : Prop :=
  ∃ r, 0 < r ∧ ∀ x, 0 ≤ x → x ≤ 1 → AbsClose (x - a) r → f x ≤ f a

theorem cLimit_congr (H : ConstructiveRealHost S)
    {q r : (h : S) → Apart h 0 → S} {l : S}
    (hq : ConstructiveLimit H q l)
    (heq : ∀ h (hne : Apart h 0), r h hne = q h hne) : ConstructiveLimit H r l := by
  intro e he
  obtain ⟨d, hd, hh⟩ := hq e he
  exact ⟨d, hd, fun h hne hb => by rw [heq h hne]; exact hh h hne hb⟩

theorem cLimit_const (H : ConstructiveRealHost S) (c : S) :
    ConstructiveLimit H (fun _ _ => c) c :=
  fun _ he => ⟨1, OrderedRing.zero_lt_one, fun _ _ _ => by
    simpa only [AddCommGroup.sub_self] using absClose_zero he⟩

theorem cLimit_id (H : ConstructiveRealHost S) :
    ConstructiveLimit H (fun h _ => h) 0 :=
  fun e he => ⟨e, he, fun _ _ hb => by
    simpa only [Ring.sub_eq_add_neg, AddCommGroup.neg_zero, AddCommMonoid.add_zero] using hb⟩

theorem cLimit_add (H : ConstructiveRealHost S)
    {q r : (h : S) → Apart h 0 → S} {l m : S}
    (hq : ConstructiveLimit H q l) (hr : ConstructiveLimit H r m) :
    ConstructiveLimit H (fun h hne => q h hne + r h hne) (l + m) := by
  intro e he
  obtain ⟨d1, hd1, hq'⟩ := hq (cHalf H e) (cHalf_pos H he)
  obtain ⟨d2, hd2, hr'⟩ := hr (cHalf H e) (cHalf_pos H he)
  let m12 := H.posMeet d1 d2 hd1 hd2
  refine ⟨m12.val, m12.property.1, fun h hne hb => ?_⟩
  have hb1 := absClose_mono hb m12.property.2.1
  have hb2 := absClose_mono hb m12.property.2.2
  have hsum := absClose_add (hq' h hne hb1) (hr' h hne hb2)
  have heq : (q h hne + r h hne) - (l + m) = (q h hne - l) + (r h hne - m) := by
    simp only [Ring.sub_eq_add_neg, AddCommGroup.neg_add]
    ac_rfl
  rw [heq]
  simpa only [cHalf_add H e] using hsum

theorem cLimit_neg (H : ConstructiveRealHost S)
    {q : (h : S) → Apart h 0 → S} {l : S}
    (hq : ConstructiveLimit H q l) :
    ConstructiveLimit H (fun h hne => -q h hne) (-l) := by
  intro e he
  obtain ⟨d, hd, hh⟩ := hq e he
  refine ⟨d, hd, fun h hne hb => ?_⟩
  have heq : -q h hne - (-l) = -(q h hne - l) := by
    simp only [Ring.sub_eq_add_neg, AddCommGroup.neg_add, AddCommGroup.neg_neg]
  rw [heq]
  exact absClose_neg (hh h hne hb)

theorem cLimit_sub (H : ConstructiveRealHost S)
    {q r : (h : S) → Apart h 0 → S} {l m : S}
    (hq : ConstructiveLimit H q l) (hr : ConstructiveLimit H r m) :
    ConstructiveLimit H (fun h hne => q h hne - r h hne) (l - m) := by
  simpa only [Ring.sub_eq_add_neg] using cLimit_add H hq (cLimit_neg H hr)

theorem cLimit_mul (H : ConstructiveRealHost S)
    {q r : (h : S) → Apart h 0 → S} {l m : S}
    (hq : ConstructiveLimit H q l) (hr : ConstructiveLimit H r m) :
    ConstructiveLimit H (fun h hne => q h hne * r h hne) (l * m) := by
  intro e he
  let Bm := sqBound m
  let Bg := 1 + Bm
  let Bl := sqBound l
  have hBg : (0 : S) < Bg := by
    simpa only [Bg, AddCommMonoid.add_zero] using
      add_lt_add OrderedRing.zero_lt_one (sqBound_pos H m)
  have hBl : (0 : S) < Bl := sqBound_pos H l
  have heq_f : (0 : S) < pdiv H (cHalf H e) Bg (Or.inr hBg) :=
    OrderedRing.mul_pos (cHalf_pos H he) (H.pinv_pos Bg hBg)
  have heq_g : (0 : S) < pdiv H (cHalf H e) Bl (Or.inr hBl) :=
    OrderedRing.mul_pos (cHalf_pos H he) (H.pinv_pos Bl hBl)
  obtain ⟨d1, hd1, hq'⟩ := hq (pdiv H (cHalf H e) Bg (Or.inr hBg)) heq_f
  obtain ⟨d2, hd2, hr'⟩ := hr (pdiv H (cHalf H e) Bl (Or.inr hBl)) heq_g
  obtain ⟨d3, hd3, hrB⟩ := hr 1 OrderedRing.zero_lt_one
  let m23 := H.posMeet d2 d3 hd2 hd3
  let m123 := H.posMeet d1 m23.val hd1 m23.property.1
  refine ⟨m123.val, m123.property.1, fun h hne hb => ?_⟩
  have hb1 := absClose_mono hb m123.property.2.1
  have hb23 := absClose_mono hb m123.property.2.2
  have hb2 := absClose_mono hb23 m23.property.2.1
  have hb3 := absClose_mono hb23 m23.property.2.2
  have hrg : AbsClose (r h hne) Bg := by
    have hs := absClose_add (hrB h hne hb3) (absClose_sqBound H m)
    have hid : (r h hne - m) + m = r h hne := AddCommGroup.sub_add_cancel
    rw [hid] at hs
    exact hs
  have hp1 := absClose_mul H (hq' h hne hb1) hrg
  rw [pdiv_mul_cancel H (cHalf H e) Bg (Or.inr hBg)] at hp1
  have hp2 := absClose_mul H (absClose_sqBound H l) (hr' h hne hb2)
  rw [CommRing.mul_comm Bl (pdiv H (cHalf H e) Bl (Or.inr hBl)),
    pdiv_mul_cancel H (cHalf H e) Bl (Or.inr hBl)] at hp2
  have htot := absClose_add hp1 hp2
  rw [cHalf_add H e] at htot
  have hdecomp : q h hne * r h hne - l * m =
      (q h hne - l) * r h hne + l * (r h hne - m) := by
    simp only [Ring.sub_eq_add_neg, Semiring.left_distrib, Semiring.right_distrib,
      Ring.neg_mul, Ring.mul_neg]
    calc
      q h hne * r h hne + -(l * m)
        = q h hne * r h hne + (-(l * r h hne) + l * r h hne) + -(l * m) := by
            rw [AddCommGroup.neg_add_cancel, AddCommMonoid.add_zero]
      _ = (q h hne * r h hne + -(l * r h hne)) + (l * r h hne + -(l * m)) := by ac_rfl
  rw [hdecomp]
  exact htot

theorem cDeriv_const (H : ConstructiveRealHost S) (c a : S) :
    HasConstructiveDerivAt H (fun _ => c) a 0 := by
  apply cLimit_congr H (cLimit_const H 0)
  intro h hne
  simp only [pdiv, AddCommGroup.sub_self, Semiring.zero_mul]

theorem cDeriv_id (H : ConstructiveRealHost S) (a : S) :
    HasConstructiveDerivAt H (fun x => x) a 1 := by
  apply cLimit_congr H (cLimit_const H 1)
  intro h hne
  unfold pdiv
  rw [Semiring.add_comm a h, AddCommGroup.add_sub_cancel, H.mul_pinv h hne]

theorem cDeriv_add (H : ConstructiveRealHost S) {f g : S → S} {a v w : S}
    (hf : HasConstructiveDerivAt H f a v) (hg : HasConstructiveDerivAt H g a w) :
    HasConstructiveDerivAt H (fun x => f x + g x) a (v + w) := by
  apply cLimit_congr H (cLimit_add H hf hg)
  intro h hne
  unfold pdiv
  have heq : (f (a + h) + g (a + h)) - (f a + g a) =
      (f (a + h) - f a) + (g (a + h) - g a) := by
    simp only [Ring.sub_eq_add_neg, AddCommGroup.neg_add]
    ac_rfl
  rw [heq, Semiring.right_distrib]

theorem cDeriv_neg (H : ConstructiveRealHost S) {f : S → S} {a v : S}
    (hf : HasConstructiveDerivAt H f a v) :
    HasConstructiveDerivAt H (fun x => -f x) a (-v) := by
  apply cLimit_congr H (cLimit_neg H hf)
  intro h hne
  unfold pdiv
  have heq : -f (a + h) - -f a = -(f (a + h) - f a) := by
    simp only [Ring.sub_eq_add_neg, AddCommGroup.neg_add, AddCommGroup.neg_neg]
  rw [heq, Ring.neg_mul]

theorem cDeriv_sub (H : ConstructiveRealHost S) {f g : S → S} {a v w : S}
    (hf : HasConstructiveDerivAt H f a v) (hg : HasConstructiveDerivAt H g a w) :
    HasConstructiveDerivAt H (fun x => f x - g x) a (v - w) := by
  simpa only [Ring.sub_eq_add_neg] using cDeriv_add H hf (cDeriv_neg H hg)

theorem cDeriv_continuous (H : ConstructiveRealHost S) {f : S → S} {a v : S}
    (hf : HasConstructiveDerivAt H f a v) :
    ConstructiveLimit H (fun h _ => f (a + h)) (f a) := by
  have hp := cLimit_mul H hf (cLimit_id H)
  rw [Semiring.mul_zero] at hp
  have hs := cLimit_add H hp (cLimit_const H (f a))
  rw [AddCommMonoid.zero_add] at hs
  apply cLimit_congr H hs
  intro h hne
  rw [pdiv_mul_cancel H (f (a + h) - f a) h hne, AddCommGroup.sub_add_cancel]

theorem cDeriv_mul (H : ConstructiveRealHost S) {f g : S → S} {a v w : S}
    (hf : HasConstructiveDerivAt H f a v) (hg : HasConstructiveDerivAt H g a w) :
    HasConstructiveDerivAt H (fun x => f x * g x) a (v * g a + f a * w) := by
  apply cLimit_congr H
    (cLimit_add H (cLimit_mul H hf (cDeriv_continuous H hg))
      (cLimit_mul H (cLimit_const H (f a)) hg))
  intro h hne
  unfold pdiv
  have hnum : f (a + h) * g (a + h) - f a * g a =
      (f (a + h) - f a) * g (a + h) + f a * (g (a + h) - g a) := by
    simp only [Ring.sub_eq_add_neg, Semiring.left_distrib, Semiring.right_distrib,
      Ring.neg_mul, Ring.mul_neg]
    calc
      f (a + h) * g (a + h) + -(f a * g a)
        = f (a + h) * g (a + h) + (-(f a * g (a + h)) + f a * g (a + h)) + -(f a * g a) := by
            rw [AddCommGroup.neg_add_cancel, AddCommMonoid.add_zero]
      _ = (f (a + h) * g (a + h) + -(f a * g (a + h))) + (f a * g (a + h) + -(f a * g a)) := by
            ac_rfl
  rw [hnum, Semiring.right_distrib]
  ac_rfl

/-- Constructive activation score `C(x) * (1 - D(x))` over any ring. -/
def cScore (C D : S → S) (x : S) : S := C x * (1 - D x)

/-- Constructive activation score slope `c * (1 - D(a)) - C(a) * d`. -/
def cSlope (C D : S → S) (a c d : S) : S := c * (1 - D a) - C a * d

theorem cActivation_derivative (H : ConstructiveRealHost S)
    {C D : S → S} {a c d : S}
    (hC : HasConstructiveDerivAt H C a c) (hD : HasConstructiveDerivAt H D a d) :
    HasConstructiveDerivAt H (cScore C D) a (cSlope C D a c d) := by
  change HasConstructiveDerivAt H (fun x => C x * (1 - D x)) a (cSlope C D a c d)
  simpa only [cScore, cSlope, Ring.sub_eq_add_neg, AddCommMonoid.zero_add, Ring.mul_neg] using
    cDeriv_mul H hC (cDeriv_sub H (cDeriv_const H 1 a) hD)

theorem cLocal_max_deriv_zero (H : ConstructiveRealHost S) {f : S → S} {a v : S}
    (hf : HasConstructiveDerivAt H f a v) (hm : ConstructiveLocalMax f a) : v = 0 := by
  obtain ⟨r, hr, hm⟩ := hm
  have hv_le : v ≤ 0 := by
    apply H.tight_le 0 v
    intro vp
    obtain ⟨d, hd, hf'⟩ := hf v vp
    let m := H.posMeet d r hd hr
    let h := cHalf H m.val
    have hp : (0 : S) < h := cHalf_pos H m.property.1
    have hlt_m : h < m.val := cHalf_lt H m.property.1
    have hneg_m : -m.val < h := Preorder.lt_trans
      (neg_lt_iff.mpr (by simpa only [AddCommGroup.neg_zero] using m.property.1)) hp
    have hbm : AbsClose h m.val := ⟨hneg_m, hlt_m⟩
    have err := hf' h (Or.inr hp) (absClose_mono hbm m.property.2.1)
    have hsub_np : f (a + h) - f a ≤ 0 := by
      simpa only [Ring.sub_eq_add_neg, AddCommGroup.add_neg_cancel] using
        add_le_add (hm h (absClose_mono hbm m.property.2.2)) (le_refl (-f a))
    have hinv_nn : (0 : S) ≤ H.pinv h (Or.inr hp) :=
      Preorder.le_of_lt (H.pinv_pos h hp)
    have hquot_np : pdiv H (f (a + h) - f a) h (Or.inr hp) ≤ 0 := by
      unfold pdiv
      have hnn := H.mul_nonneg (-(f (a + h) - f a)) (H.pinv h (Or.inr hp))
        (neg_nonneg_iff.mpr hsub_np) hinv_nn
      rw [Ring.neg_mul] at hnn
      exact neg_nonneg_iff.mp hnn
    have hquot_pos : (0 : S) < pdiv H (f (a + h) - f a) h (Or.inr hp) := by
      have hl := add_lt_left err.1 v
      simpa only [AddCommGroup.neg_add_cancel, AddCommGroup.sub_add_cancel] using hl
    exact cNot_lt_of_le hquot_np hquot_pos
  have hv_ge : (0 : S) ≤ v := by
    apply H.tight_le v 0
    intro vn
    obtain ⟨d, hd, hf'⟩ := hf (-v) (neg_pos_iff.mpr vn)
    let m := H.posMeet d r hd hr
    let t := cHalf H m.val
    have tp : (0 : S) < t := cHalf_pos H m.property.1
    have hn : -t < 0 := neg_lt_iff.mpr (by simpa only [AddCommGroup.neg_zero] using tp)
    have hbm : AbsClose (-t) m.val := absClose_neg ⟨Preorder.lt_trans
      (neg_lt_iff.mpr (by simpa only [AddCommGroup.neg_zero] using m.property.1)) tp,
      cHalf_lt H m.property.1⟩
    have err := hf' (-t) (Or.inl hn) (absClose_mono hbm m.property.2.1)
    have hsub_np : f (a + -t) - f a ≤ 0 := by
      simpa only [Ring.sub_eq_add_neg, AddCommGroup.add_neg_cancel] using
        add_le_add (hm (-t) (absClose_mono hbm m.property.2.2)) (le_refl (-f a))
    have hinv_np : H.pinv (-t) (Or.inl hn) ≤ 0 :=
      Preorder.le_of_lt (pinv_neg_of_neg H hn)
    have hquot_nn : (0 : S) ≤ pdiv H (f (a + -t) - f a) (-t) (Or.inl hn) := by
      unfold pdiv
      have hnn := H.mul_nonneg (-(f (a + -t) - f a)) (-H.pinv (-t) (Or.inl hn))
        (neg_nonneg_iff.mpr hsub_np) (neg_nonneg_iff.mpr hinv_np)
      simpa only [Ring.neg_mul, Ring.mul_neg, AddCommGroup.neg_neg] using hnn
    have hquot_neg : pdiv H (f (a + -t) - f a) (-t) (Or.inl hn) < 0 := by
      have hu := add_lt_left err.2 v
      simpa only [AddCommGroup.sub_add_cancel, AddCommGroup.neg_add_cancel] using hu
    exact cNot_lt_of_le hquot_nn hquot_neg
  exact IsPartialOrder.le_antisymm v 0 hv_le hv_ge

theorem cInterior_local_max (H : ConstructiveRealHost S) {f : S → S} {a : S}
    (ha : 0 < a) (ha1 : a < 1) (hm : ConstructiveUnitLocalMax f a) :
    ConstructiveLocalMax f a := by
  obtain ⟨r, hr, hm⟩ := hm
  have hp : (0 : S) < 1 - a := sub_pos_iff.mpr ha1
  let ma := H.posMeet a (1 - a) ha hp
  let mr := H.posMeet r ma.val hr ma.property.1
  refine ⟨mr.val, mr.property.1, fun h hh => ?_⟩
  have hma := absClose_mono hh mr.property.2.2
  have ha_cl := absClose_mono hma ma.property.2.1
  have h1_cl := absClose_mono hma ma.property.2.2
  have hlow : (0 : S) < a + h := by
    simpa only [AddCommGroup.add_neg_cancel] using add_lt_right a ha_cl.1
  have hupp : a + h < 1 := by
    have he := add_lt_left h1_cl.2 a
    rw [AddCommGroup.sub_add_cancel, Semiring.add_comm h a] at he
    exact he
  apply hm (a + h) (Preorder.le_of_lt hlow) (Preorder.le_of_lt hupp)
  rw [Semiring.add_comm a h, AddCommGroup.add_sub_cancel]
  exact absClose_mono hh mr.property.2.1

/-- Constructive F2 interior local-maximum balance theorem without `DecidableLE`,
`IsLinearOrder`, or total `Inv`. -/
theorem cActivation_interior_condition (H : ConstructiveRealHost S)
    {C D : S → S} {a c d : S}
    (ha : 0 < a) (ha1 : a < 1)
    (hC : HasConstructiveDerivAt H C a c)
    (hD : HasConstructiveDerivAt H D a d)
    (hm : ConstructiveUnitLocalMax (cScore C D) a) :
    c * (1 - D a) = C a * d :=
  AddCommGroup.sub_eq_zero_iff.mp
    (cLocal_max_deriv_zero H (cActivation_derivative H hC hD)
      (cInterior_local_max H ha ha1 hm))

end ConstructiveTightCalculus

section OrderedFieldBridge
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [DecidableLE R]

/-- Every F2 ordered field instantiates `ConstructiveRealHost`. -/
def orderedFieldConstructiveHost : ConstructiveRealHost R where
  pinv x _ := x⁻¹
  mul_pinv x hx := by
    have hne : x ≠ 0 := by
      cases hx with
      | inl h => exact Preorder.ne_of_lt h
      | inr h => exact Preorder.ne_of_gt h
    exact Field.mul_inv_cancel hne
  pinv_pos _ hx := WitnessedDifference.ConstructiveOrderedField.inv_pos hx
  cotrans a b c hac := by
    by_cases hab : a < b
    · exact Or.inl hab
    · exact Or.inr (Preorder.lt_of_le_of_lt
        (WitnessedDifference.ConstructiveOrderedField.le_of_not_lt hab) hac)
  tight_le _ _ h := WitnessedDifference.ConstructiveOrderedField.le_of_not_lt h
  mul_nonneg _ _ ha hb := WitnessedDifference.ConstructiveOrderedField.mul_nonneg ha hb
  sq_nonneg x := sq_nonneg_field x
  posMeet a b ha hb := ⟨meet a b, meet_pos ha hb, meet_le_left a b, meet_le_right a b⟩

theorem apart_zero_iff_ne (x : R) : Apart x 0 ↔ x ≠ 0 := by
  constructor
  · intro hx
    cases hx with
    | inl h => exact Preorder.ne_of_lt h
    | inr h => exact Preorder.ne_of_gt h
  · intro hne
    by_cases hx : x ≤ 0
    · exact Or.inl (WitnessedDifference.ConstructiveOrderedField.lt_of_le_of_ne hx hne)
    · exact Or.inr (WitnessedDifference.ConstructiveOrderedField.lt_of_not_le hx)

theorem constructiveDeriv_iff_hasDerivAt (f : R → R) (a v : R) :
    HasConstructiveDerivAt (orderedFieldConstructiveHost (R := R)) f a v ↔
      HasDerivAt f a v := by
  constructor
  · intro hc e he
    obtain ⟨d, hd, hh⟩ := hc e he
    refine ⟨d, hd, fun h hne hb => ?_⟩
    have hap : Apart h 0 := (apart_zero_iff_ne h).mpr hne
    have hcl : AbsClose h d := (mag_lt_iff h d).mp hb
    have herr := (mag_lt_iff _ e).mpr (hh h hap hcl)
    simpa only [pdiv, orderedFieldConstructiveHost, Field.div_eq_mul_inv] using herr
  · intro hd e he
    obtain ⟨d, hd', hh⟩ := hd e he
    refine ⟨d, hd', fun h hap hcl => ?_⟩
    have hne : h ≠ 0 := (apart_zero_iff_ne h).mp hap
    have hb : mag h < d := (mag_lt_iff h d).mpr hcl
    have herr := (mag_lt_iff _ e).mp (hh h hne hb)
    unfold AbsClose
    simpa only [pdiv, orderedFieldConstructiveHost, Field.div_eq_mul_inv] using herr

theorem constructiveUnitLocalMax_iff_unitLocalMax (f : R → R) (a : R) :
    ConstructiveUnitLocalMax f a ↔ UnitLocalMax f a := by
  constructor
  · rintro ⟨r, hr, hh⟩
    exact ⟨r, hr, fun x hx0 hx1 hb => hh x hx0 hx1 ((mag_lt_iff (x - a) r).mp hb)⟩
  · rintro ⟨r, hr, hh⟩
    exact ⟨r, hr, fun x hx0 hx1 hcl => hh x hx0 hx1 ((mag_lt_iff (x - a) r).mpr hcl)⟩

/-- Two-way `F2RealHostAudit.Adapter` witnessing that Option (i) preserves the exact
derivative and local-maximum semantics on every F2 ordered field. -/
theorem constructiveHostAdapter :
    F2RealHostAudit.Adapter
      (HasConstructiveDerivAt (orderedFieldConstructiveHost (R := R)))
      (ConstructiveUnitLocalMax (S := R)) :=
  ⟨constructiveDeriv_iff_hasDerivAt, constructiveUnitLocalMax_iff_unitLocalMax⟩

end OrderedFieldBridge
end F2RealHostDecision
