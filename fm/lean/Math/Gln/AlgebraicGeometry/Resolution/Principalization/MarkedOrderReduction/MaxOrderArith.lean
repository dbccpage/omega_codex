import Mathlib
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Derivations.OrderArithmetic
import Gln.AlgebraicGeometry.Resolution.Derivations.OrderComap
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReduction

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

section MaxOrderOverall

variable {X : Scheme.{u}}

theorem mem_upperBounds_orderSet (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) :
    B ∈ upperBounds {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ orderAt N x} := by
  intro n hn
  obtain ⟨x, hx⟩ := hn
  have h : (n : ℕ∞) ≤ (B : ℕ∞) := le_trans hx (hB x)
  exact_mod_cast h

theorem bddAbove_orderSet (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) :
    BddAbove {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ orderAt N x} := by
  refine ⟨B, ?_⟩
  intro n hn
  obtain ⟨x, hx⟩ := hn
  have hnB : (n : ℕ∞) ≤ (B : ℕ∞) := le_trans hx (hB x)
  exact_mod_cast hnB

theorem orderAt_le_maxOrderNat (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) (x : ↥X) :
    orderAt N x ≤ ((maxOrderNat N : ℕ) : ℕ∞) := by
  have hxB : orderAt N x ≤ (B : ℕ∞) := hB x
  have hBtop : (B : ℕ∞) ≠ ⊤ := by simp
  have hne : orderAt N x ≠ ⊤ := by
    intro h
    rw [h] at hxB
    exact hBtop (top_le_iff.mp hxB)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
  have hmem : ∃ y : ↥X, (m : ℕ∞) ≤ orderAt N y := ⟨x, hm.le⟩
  have hle : m ≤ maxOrderNat N := le_csSup (bddAbove_orderSet N hB) hmem
  rw [← hm]
  exact_mod_cast hle

theorem maxOrderNat_le_of_bound (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) :
    maxOrderNat N ≤ B := by
  show sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ orderAt N x} ≤ B
  exact csSup_le' (mem_upperBounds_orderSet N hB)

theorem exists_orderAt_eq_maxOrderNat [Nonempty ↥X] (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) :
    ∃ x : ↥X, orderAt N x = ((maxOrderNat N : ℕ) : ℕ∞) := by
  have hbdd : BddAbove {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ orderAt N x} := bddAbove_orderSet N hB
  have hnonempty : {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ orderAt N x}.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty ↥X›
    exact ⟨0, x₀, by simp⟩
  have hmem := Nat.sSup_mem hnonempty hbdd
  obtain ⟨x, hx⟩ := hmem
  have hdef : maxOrderNat N = sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ orderAt N x} := rfl
  refine ⟨x, ?_⟩
  rw [hdef]
  refine le_antisymm ?_ hx
  have hBx : orderAt N x ≤ (B : ℕ∞) := hB x
  have hne_top : orderAt N x ≠ ⊤ := by
    intro h
    rw [h] at hBx
    simp at hBx
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne_top
  have hmemn : n ∈ {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ orderAt N x} := ⟨x, le_of_eq hn⟩
  have hle : n ≤ sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ orderAt N x} := le_csSup hbdd hmemn
  calc orderAt N x = (n : ℕ∞) := hn.symm
    _ ≤ ((sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ orderAt N x} : ℕ) : ℕ∞) := by exact_mod_cast hle

theorem coSupport_maxOrderNat_nonempty [Nonempty ↥X] (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) :
    (coSupport N (maxOrderNat N)).Nonempty := by
  obtain ⟨x, hx⟩ := exists_orderAt_eq_maxOrderNat N hB
  exact ⟨x, (mem_coSupport_iff N (maxOrderNat N) x).mpr hx.ge⟩

theorem maxOrderNat_eq_zero_of_isEmpty [IsEmpty ↥X] (N : X.IdealSheafData) :
    maxOrderNat N = 0 := by
  have h : {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ orderAt N x} = (∅ : Set ℕ) := by
    ext n
    simp
  have h0 : sSup (∅ : Set ℕ) = 0 := csSup_empty
  show sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ orderAt N x} = 0
  rw [h, h0]

theorem orderAt_lt_of_maxOrderNat_lt (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) {c : ℕ} (hc : maxOrderNat N < c) (x : ↥X) :
    orderAt N x < (c : ℕ∞) := by
  have h1 : orderAt N x ≤ ((maxOrderNat N : ℕ) : ℕ∞) := orderAt_le_maxOrderNat N hB x
  have h2 : ((maxOrderNat N : ℕ) : ℕ∞) < (c : ℕ∞) := by exact_mod_cast hc
  exact lt_of_le_of_lt h1 h2

theorem coSupport_eq_empty_of_maxOrderNat_lt (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) {c : ℕ} (hc : maxOrderNat N < c) :
    coSupport N c = ∅ := by
  ext x
  constructor
  · intro hx
    have h1 : (c : ℕ∞) ≤ orderAt N x := (mem_coSupport_iff N c x).mp hx
    exact absurd h1 (not_le.mpr (orderAt_lt_of_maxOrderNat_lt N hB hc x))
  · intro hx
    exact hx.elim

theorem maxOrderNat_lt_of_coSupport_eq_empty (N : X.IdealSheafData) {B : ℕ}
    (_hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) {c : ℕ} (hc : 1 ≤ c)
    (h : coSupport N c = ∅) :
    maxOrderNat N < c := by
  have key : maxOrderNat N ≤ c - 1 := by
    show sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ orderAt N x} ≤ c - 1
    refine csSup_le' ?_
    intro n hn
    obtain ⟨x, hx⟩ := hn
    have hlt : ¬ ((c : ℕ∞) ≤ orderAt N x) := by
      intro hcon
      have hmem : x ∈ coSupport N c := (mem_coSupport_iff N c x).mpr hcon
      rw [h] at hmem
      simp at hmem
    have hnc : n < c := by
      by_contra hcon
      push Not at hcon
      have hcast : (c : ℕ∞) ≤ (n : ℕ∞) := by exact_mod_cast hcon
      exact hlt (le_trans hcast hx)
    omega
  omega

end MaxOrderOverall

section MaxOrderOn

variable {X : Scheme.{u}}

theorem mem_upperBounds_orderSetOn (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) (S : Set ↥X) :
    B ∈ upperBounds {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ orderAt N x} := by
  intro n hn
  obtain ⟨x, _, hx⟩ := hn
  have h : (n : ℕ∞) ≤ (B : ℕ∞) := le_trans hx (hB x)
  exact_mod_cast h

theorem bddAbove_orderSetOn (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) (S : Set ↥X) :
    BddAbove {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ orderAt N x} := by
  refine ⟨B, ?_⟩
  intro n hn
  obtain ⟨x, _, hx⟩ := hn
  have hnB : (n : ℕ∞) ≤ (B : ℕ∞) := le_trans hx (hB x)
  exact_mod_cast hnB

theorem orderAt_le_maxOrderOnNat (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) (S : Set ↥X) {x : ↥X} (hx : x ∈ S) :
    orderAt N x ≤ ((maxOrderOnNat N S : ℕ) : ℕ∞) := by
  have hxB : orderAt N x ≤ (B : ℕ∞) := hB x
  have hne : orderAt N x ≠ ⊤ := by
    intro h
    rw [h] at hxB
    simp at hxB
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
  have hmem : m ∈ {n : ℕ | ∃ y ∈ S, (n : ℕ∞) ≤ orderAt N y} := ⟨x, hx, hm.le⟩
  have hle : m ≤ maxOrderOnNat N S := le_csSup (bddAbove_orderSetOn N hB S) hmem
  rw [← hm]
  exact_mod_cast hle

theorem maxOrderOnNat_le_of_bound (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) (S : Set ↥X) :
    maxOrderOnNat N S ≤ B := by
  show sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ orderAt N x} ≤ B
  exact csSup_le' (mem_upperBounds_orderSetOn N hB S)

theorem exists_mem_orderAt_eq_maxOrderOnNat (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) {S : Set ↥X} (hS : S.Nonempty) :
    ∃ x ∈ S, orderAt N x = ((maxOrderOnNat N S : ℕ) : ℕ∞) := by
  have hbdd : BddAbove {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ orderAt N x} := bddAbove_orderSetOn N hB S
  have hnonempty : {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ orderAt N x}.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hS
    exact ⟨0, x₀, hx₀, by simp⟩
  obtain ⟨x, hxS, hx⟩ := Nat.sSup_mem hnonempty hbdd
  have hdef : maxOrderOnNat N S = sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ orderAt N x} := rfl
  refine ⟨x, hxS, ?_⟩
  rw [hdef]
  refine le_antisymm ?_ hx
  have hBx : orderAt N x ≤ (B : ℕ∞) := hB x
  have hne_top : orderAt N x ≠ ⊤ := by
    intro h
    rw [h] at hBx
    simp at hBx
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne_top
  have hmemn : n ∈ {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ orderAt N x} := ⟨x, hxS, le_of_eq hn⟩
  have hle : n ≤ sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ orderAt N x} := le_csSup hbdd hmemn
  calc orderAt N x = (n : ℕ∞) := hn.symm
    _ ≤ ((sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ orderAt N x} : ℕ) : ℕ∞) := by exact_mod_cast hle

theorem maxOrderOnNat_empty (N : X.IdealSheafData) :
    maxOrderOnNat N (∅ : Set ↥X) = 0 := by
  have h : {n : ℕ | ∃ x ∈ (∅ : Set ↥X), (n : ℕ∞) ≤ orderAt N x} = (∅ : Set ℕ) := by
    ext n
    simp
  have h0 : sSup (∅ : Set ℕ) = 0 := csSup_empty
  show sSup {n : ℕ | ∃ x ∈ (∅ : Set ↥X), (n : ℕ∞) ≤ orderAt N x} = 0
  rw [h, h0]

theorem maxOrderOnNat_lt_of_forall_lt (N : X.IdealSheafData) {B : ℕ}
    (_hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) (S : Set ↥X) {c : ℕ} (hc : 1 ≤ c)
    (h : ∀ x ∈ S, orderAt N x < (c : ℕ∞)) :
    maxOrderOnNat N S < c := by
  have key : maxOrderOnNat N S ≤ c - 1 := by
    show sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ orderAt N x} ≤ c - 1
    refine csSup_le' ?_
    intro n hn
    obtain ⟨x, hxS, hx⟩ := hn
    have hlt : (n : ℕ∞) < (c : ℕ∞) := lt_of_le_of_lt hx (h x hxS)
    have hnc : n < c := by exact_mod_cast hlt
    omega
  omega

theorem orderAt_lt_of_maxOrderOnNat_lt (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) (S : Set ↥X) {c : ℕ}
    (hc : maxOrderOnNat N S < c) {x : ↥X} (hx : x ∈ S) :
    orderAt N x < (c : ℕ∞) := by
  have h1 : orderAt N x ≤ ((maxOrderOnNat N S : ℕ) : ℕ∞) :=
    orderAt_le_maxOrderOnNat N hB S hx
  have h2 : ((maxOrderOnNat N S : ℕ) : ℕ∞) < (c : ℕ∞) := by exact_mod_cast hc
  exact lt_of_le_of_lt h1 h2

theorem maxOrderOnNat_eq_zero_iff (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) (S : Set ↥X) :
    maxOrderOnNat N S = 0 ↔ ∀ x ∈ S, orderAt N x = 0 := by
  constructor
  · intro h x hx
    have h1 : orderAt N x ≤ ((maxOrderOnNat N S : ℕ) : ℕ∞) :=
      orderAt_le_maxOrderOnNat N hB S hx
    rw [h] at h1
    have h2 : orderAt N x ≤ (0 : ℕ∞) := by exact_mod_cast h1
    exact nonpos_iff_eq_zero.mp h2
  · intro h
    have hub : (0 : ℕ) ∈ upperBounds {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ orderAt N x} := by
      intro n hn
      obtain ⟨x, hxS, hx⟩ := hn
      rw [h x hxS] at hx
      have hn0 : (n : ℕ∞) = 0 := nonpos_iff_eq_zero.mp hx
      have hn1 : n = 0 := by exact_mod_cast hn0
      omega
    have key : maxOrderOnNat N S ≤ 0 := by
      show sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ orderAt N x} ≤ 0
      exact csSup_le' hub
    omega

end MaxOrderOn

section Combination

variable {X : Scheme.{u}}

theorem coSupport_sup (A J : X.IdealSheafData) (c : ℕ) :
    coSupport (A ⊔ J) c = coSupport A c ∩ coSupport J c := by
  ext x
  simp only [Set.mem_inter_iff, mem_coSupport_iff, orderAt_sup, le_min_iff]

theorem orderAt_pow_sup_pow (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (N I : X.IdealSheafData) (m s : ℕ) (x : ↥X) :
    orderAt (N ^ m ⊔ I ^ s) x
      = min ((m : ℕ∞) * orderAt N x) ((s : ℕ∞) * orderAt I x) := by
  rw [orderAt_sup, orderAt_pow k p, orderAt_pow k p]

theorem coSupport_pow_sup_pow (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (N I : X.IdealSheafData) {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) :
    coSupport (N ^ m ⊔ I ^ s) (m * s) = coSupport N s ∩ coSupport I m := by
  rw [coSupport_sup, coSupport_pow_mul k p N hm s, mul_comm m s,
    coSupport_pow_mul k p I hs m]

theorem orderAt_pow_sup_pow_le (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (N I : X.IdealSheafData) (m s : ℕ)
    (h : ∀ x ∈ coSupport I m, orderAt N x ≤ (s : ℕ∞)) (x : ↥X) :
    orderAt (N ^ m ⊔ I ^ s) x ≤ ((m * s : ℕ) : ℕ∞) := by
  rw [orderAt_pow_sup_pow k p N I m s x]
  by_cases hx : x ∈ coSupport I m
  · refine le_trans (min_le_left _ _) ?_
    have h1 : orderAt N x ≤ (s : ℕ∞) := h x hx
    calc (m : ℕ∞) * orderAt N x ≤ (m : ℕ∞) * (s : ℕ∞) := by gcongr
      _ = ((m * s : ℕ) : ℕ∞) := by rw [Nat.cast_mul]
  · refine le_trans (min_le_right _ _) ?_
    have hle : orderAt I x ≤ (m : ℕ∞) :=
      le_of_lt (not_le.mp (fun hc => hx ((mem_coSupport_iff I m x).mpr hc)))
    calc (s : ℕ∞) * orderAt I x ≤ (s : ℕ∞) * (m : ℕ∞) := by gcongr
      _ = ((m * s : ℕ) : ℕ∞) := by rw [Nat.cast_mul]; exact mul_comm _ _

theorem coSupport_pow_sup_pow_eq_empty_iff (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (N I : X.IdealSheafData) {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) :
    coSupport (N ^ m ⊔ I ^ s) (m * s) = ∅ ↔ ∀ x ∈ coSupport I m, orderAt N x < (s : ℕ∞) := by
  rw [coSupport_pow_sup_pow k p N I hm hs]
  constructor
  · intro h x hx
    by_contra hcon
    push Not at hcon
    have hmem : x ∈ coSupport N s ∩ coSupport I m :=
      ⟨(mem_coSupport_iff N s x).mpr hcon, hx⟩
    rw [h] at hmem
    exact hmem.elim
  · intro h
    ext x
    constructor
    · intro hx
      exact absurd ((mem_coSupport_iff N s x).mp hx.1) (not_le.mpr (h x hx.2))
    · intro hx
      exact hx.elim

end Combination

section SmoothPullback

variable {X Y : Scheme.{u}}

theorem orderAt_comap_le_of_bound (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) (y : ↥Y) :
    orderAt (N.comap h) y ≤ (B : ℕ∞) := by
  rw [orderAt_comap k p h N y]
  exact hB _

theorem maxOrderNat_comap_le (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) :
    maxOrderNat (N.comap h) ≤ maxOrderNat N := by
  show sSup {n : ℕ | ∃ y : ↥Y, (n : ℕ∞) ≤ orderAt (N.comap h) y} ≤ maxOrderNat N
  refine csSup_le' ?_
  intro n hn
  obtain ⟨y, hy⟩ := hn
  rw [orderAt_comap k p h N y] at hy
  exact le_csSup (bddAbove_orderSet N hB) ⟨h.base y, hy⟩

theorem maxOrderOnNat_comap_le (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (N I : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) (m : ℕ) :
    maxOrderOnNat (N.comap h) (coSupport (I.comap h) m)
      ≤ maxOrderOnNat N (coSupport I m) := by
  show sSup {n : ℕ | ∃ y ∈ coSupport (I.comap h) m, (n : ℕ∞) ≤ orderAt (N.comap h) y}
      ≤ maxOrderOnNat N (coSupport I m)
  refine csSup_le' ?_
  intro n hn
  obtain ⟨y, hy, hny⟩ := hn
  have hcs : coSupport (I.comap h) m = ⇑h.base ⁻¹' coSupport I m := coSupport_comap k p h I m
  have hx : h.base y ∈ coSupport I m := by
    rw [hcs] at hy
    exact hy
  have hord : orderAt (N.comap h) y = orderAt N (h.base y) := orderAt_comap k p h N y
  rw [hord] at hny
  have hmem : n ∈ {n : ℕ | ∃ x ∈ coSupport I m, (n : ℕ∞) ≤ orderAt N x} :=
    ⟨h.base y, hx, hny⟩
  exact le_csSup (bddAbove_orderSetOn N hB (coSupport I m)) hmem

theorem image_coSupport_comap_subset (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (N : X.IdealSheafData) (c : ℕ) :
    ⇑h.base '' coSupport (N.comap h) c ⊆ coSupport N c := by
  rw [coSupport_comap k p h N c]
  exact Set.image_preimage_subset _ _

theorem not_mem_coSupport_of_maxOrderNat_comap_lt (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, orderAt N x ≤ (B : ℕ∞)) {c : ℕ}
    (hc : maxOrderNat (N.comap h) < c) (y : ↥Y) :
    h.base y ∉ coSupport N c := by
  intro hmem
  have hB' : ∀ z : ↥Y, orderAt (N.comap h) z ≤ (B : ℕ∞) := fun z =>
    orderAt_comap_le_of_bound k p h N hB z
  have h1 : (c : ℕ∞) ≤ orderAt N (h.base y) := (mem_coSupport_iff N c (h.base y)).mp hmem
  have h2 : (c : ℕ∞) ≤ orderAt (N.comap h) y := by
    rw [orderAt_comap k p h N y]
    exact h1
  have h3 : c ≤ maxOrderNat (N.comap h) := by
    show c ≤ sSup {n : ℕ | ∃ z : ↥Y, (n : ℕ∞) ≤ orderAt (N.comap h) z}
    exact le_csSup (bddAbove_orderSet (N.comap h) hB') ⟨y, h2⟩
  exact absurd hc (not_lt.mpr h3)

end SmoothPullback

end Hironaka

end
