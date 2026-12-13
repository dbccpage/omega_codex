import Aleph.«0.4.1.12.2.CycleQuotient»
import Aleph.«0.4.0.0.0.CyclePeriod»

/-!
# Anchored cycle exactness

Source: `atlas/papers/003_projection_obstruction/040_so_k_invariant_gauge_classification`,
claim C13 and `gs002_l003_07_cycle_exactness`. The paper indexes the cycle by
`Option A`, with `none` the closing edge. Here index `0` of `Fin (n + 1)` is
the closing edge and `i.succ` runs through the tail.

A cochain has circulation zero exactly when its closing edge is the negative
of the tail sum. Two cochains have the same circulation exactly when their
difference is such an anchored cochain, and exactly when one is the other
plus an anchored cochain.

`Aleph.CyclePeriod` is the three-edge vertex-potential form of the same
circulation. The bridge records that agreement.

AuthorityEffect: None.

Terms: the tail is an arbitrary `Fin n → Int`.
-/

namespace Aleph.AnchoredCycle

open Aleph.CycleQuotient

def anchored {n : Nat} (tail : Fin n → Int) : Fin (n + 1) → Int :=
  fun e => if h : e = 0 then - finSum tail else tail (e.pred h)

theorem finSum_anchored {n : Nat} (tail : Fin n → Int) :
    finSum (anchored tail) = 0 := by
  simp only [finSum]
  have htail : (fun i : Fin n => anchored tail i.succ) = tail := by
    funext i
    have hne : i.succ ≠ 0 := Fin.succ_ne_zero i
    simp [anchored, hne, Fin.pred_succ]
  rw [htail]
  simp [anchored]
  omega

theorem cycleCirculation_add {n : Nat} (η θ : Fin n → Int) :
    finSum (fun e => η e + θ e) = finSum η + finSum θ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih]
    omega

theorem zero_circulation_iff_anchored {n : Nat} (η : Fin (n + 1) → Int) :
    finSum η = 0 ↔ ∃ tail : Fin n → Int, η = anchored tail := by
  constructor
  · intro h
    refine ⟨fun i => η i.succ, ?_⟩
    funext e
    cases e using Fin.cases with
    | zero =>
      have hs : η 0 + finSum (fun i : Fin n => η i.succ) = 0 := by
        simpa [finSum] using h
      have h0 : η 0 = - finSum (fun i => η i.succ) := by omega
      simp [anchored, h0]
    | succ i =>
      simp [anchored, Fin.succ_ne_zero, Fin.pred_succ]
  · rintro ⟨tail, rfl⟩
    exact finSum_anchored tail

theorem same_circulation_iff_difference_anchored {n : Nat}
    (η θ : Fin (n + 1) → Int) :
    finSum η = finSum θ ↔
      ∃ tail : Fin n → Int, (fun e => η e - θ e) = anchored tail := by
  rw [same_cycle_circulation_iff_zero_difference, zero_circulation_iff_anchored]

theorem same_circulation_iff_anchored_coset {n : Nat}
    (η θ : Fin (n + 1) → Int) :
    finSum θ = finSum η ↔
      ∃ tail : Fin n → Int, θ = fun e => η e + anchored tail e := by
  constructor
  · intro h
    rcases (same_circulation_iff_difference_anchored θ η).mp h with ⟨tail, htail⟩
    refine ⟨tail, ?_⟩
    funext e
    have heq := congrFun htail e
    have htheta : θ e = anchored tail e + η e := by
      have hsub : θ e - η e = anchored tail e := heq
      omega
    rw [htheta, Int.add_comm]
  · rintro ⟨tail, rfl⟩
    rw [cycleCirculation_add, finSum_anchored, Int.add_zero]

/-- On `Fin 3`, `CycleQuotient.finSum` agrees with `CyclePeriod.period`. -/
theorem finSum_eq_period (g : Aleph.CyclePeriod.C1) :
    finSum g = Aleph.CyclePeriod.period g := by
  show g ⟨0, by decide⟩ + (g ⟨1, by decide⟩ + (g ⟨2, by decide⟩ + 0)) =
    g ⟨0, by decide⟩ + g ⟨1, by decide⟩ + g ⟨2, by decide⟩
  omega

/-- Exact cochains in `CyclePeriod` are precisely anchored cochains with a 2-edge tail. -/
theorem cyclePeriod_isExact_iff_anchored (g : Aleph.CyclePeriod.C1) :
    Aleph.CyclePeriod.IsExact g ↔ ∃ tail : Fin 2 → Int, g = anchored tail := by
  rw [Aleph.CyclePeriod.exact_iff_period_zero, ← finSum_eq_period g,
    zero_circulation_iff_anchored]

/-- Every coboundary `CyclePeriod.d0 f` is an anchored cochain with a 2-edge tail. -/
theorem cyclePeriod_d0_is_anchored (f : Aleph.CyclePeriod.C0) :
    ∃ tail : Fin 2 → Int, Aleph.CyclePeriod.d0 f = anchored tail :=
  (cyclePeriod_isExact_iff_anchored (Aleph.CyclePeriod.d0 f)).mp ⟨f, rfl⟩

#print axioms finSum_anchored
#print axioms zero_circulation_iff_anchored
#print axioms same_circulation_iff_difference_anchored
#print axioms same_circulation_iff_anchored_coset
#print axioms finSum_eq_period
#print axioms cyclePeriod_isExact_iff_anchored
#print axioms cyclePeriod_d0_is_anchored

end Aleph.AnchoredCycle
