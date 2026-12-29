/-
Recomposed into Aleph (Slice C, AuthorityEffect: None; not pushed).
Origin: fm/lean/Sciences/Physics/Quantum/Majorana/ReadoutObstructions.lean at dbccpage/omega_codex pin 5eb6fab6adefea30ec142e2a336baf157911a226.
Mechanical changes only: this banner and import rewriting to Aleph.Sciences.* where applicable.
-/
/-
  MajoranaReadoutObstructions.lean

  Formal Core Lean 4.33.0 verification for:
  1. 2x2 periodic torus GF(2) cochain complex matching `engine_majorana` and
     `experiments/rsabreak/code/tests/torus_readout.py`: `d1 ∘ d0 = 0`, all 32
     closed records, 8 coboundaries, 4 classes, DETECTOR_INADEQUATE theorem,
     exact 2-loop classification, and 1-bit pigeonhole insufficiency.
  2. Universal L >= 2 Kitaev ring fixed points: skew-symmetry, A_s^2 = -I_{2L} at
     both twists s in {+1, -1} (identical single-particle spectra), and opposite
     Pfaffian parity products nu = +1 (on-site) vs nu = -1 (intersite) using
     recursive minor Pfaffian expansion plus 3-site gap-closing zero control.
  3. Google QSP theta = 0 phase-blindness control (`qsp-calibration.md`).

  Zero Mathlib imports. Zero `sorry`. Zero `native_decide`.
  AuthorityEffect: None.
-/

namespace MajoranaReadoutObstructions

-- ============================================================================
-- 1. 2x2 Periodic Torus GF(2) Cochain Complex & DETECTOR_INADEQUATE
-- ============================================================================

structure V4 where
  b0 : Bool  -- vertex (0,0)
  b1 : Bool  -- vertex (0,1)
  b2 : Bool  -- vertex (1,0)
  b3 : Bool  -- vertex (1,1)
deriving DecidableEq, Repr

structure E8 where
  e0 : Bool  -- h(0,0)
  e1 : Bool  -- h(0,1)
  e2 : Bool  -- h(1,0)
  e3 : Bool  -- h(1,1)
  e4 : Bool  -- v(0,0)
  e5 : Bool  -- v(0,1)
  e6 : Bool  -- v(1,0)
  e7 : Bool  -- v(1,1)
deriving DecidableEq, Repr

def zeroV4 : V4 := ⟨false, false, false, false⟩
def zeroE8 : E8 := ⟨false, false, false, false, false, false, false, false⟩

/-- Zero-syndrome nontrivial horizontal-col-0 cocycle: h(0,0)=1, h(1,0)=1, rest 0. -/
def col0LoopE8 : E8 := ⟨true, false, true, false, false, false, false, false⟩

/-- Open-defect negative control: single edge h(0,0)=1 has nonzero face syndrome. -/
def singleEdgeE8 : E8 := ⟨true, false, false, false, false, false, false, false⟩

def xorE8 (a b : E8) : E8 :=
  ⟨xor a.e0 b.e0, xor a.e1 b.e1, xor a.e2 b.e2, xor a.e3 b.e3,
   xor a.e4 b.e4, xor a.e5 b.e5, xor a.e6 b.e6, xor a.e7 b.e7⟩

def d0 (v : V4) : E8 :=
  ⟨xor v.b0 v.b1, xor v.b1 v.b0, xor v.b2 v.b3, xor v.b3 v.b2,
   xor v.b0 v.b2, xor v.b1 v.b3, xor v.b2 v.b0, xor v.b3 v.b1⟩

def d1 (e : E8) : V4 :=
  ⟨xor (xor e.e0 e.e5) (xor e.e2 e.e4),
   xor (xor e.e1 e.e4) (xor e.e3 e.e5),
   xor (xor e.e2 e.e7) (xor e.e0 e.e6),
   xor (xor e.e3 e.e6) (xor e.e1 e.e7)⟩

def loops (e : E8) : Bool × Bool :=
  (xor e.e0 e.e1, xor e.e4 e.e6)

private theorem xor_rearrange4 (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem xor_sum4_split (x0 x1 x2 x3 y0 y1 y2 y3 : Bool) :
    xor (xor (xor x0 y0) (xor x1 y1)) (xor (xor x2 y2) (xor x3 y3)) =
      xor (xor (xor x0 x1) (xor x2 x3)) (xor (xor y0 y1) (xor y2 y3)) := by
  rw [xor_rearrange4 x0 y0 x1 y1, xor_rearrange4 x2 y2 x3 y3,
      xor_rearrange4 (xor x0 x1) (xor y0 y1) (xor x2 x3) (xor y2 y3)]

private theorem xor_cancel2 (x y : Bool) :
    xor (xor x y) (xor y x) = false := by
  cases x <;> cases y <;> rfl

theorem torus_d1_comp_d0_eq_zero (v : V4) : d1 (d0 v) = zeroV4 := by
  cases v with
  | mk b0 b1 b2 b3 =>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

theorem torus_d1_xor (a b : E8) :
    d1 (xorE8 a b) =
      ⟨xor (d1 a).b0 (d1 b).b0, xor (d1 a).b1 (d1 b).b1,
       xor (d1 a).b2 (d1 b).b2, xor (d1 a).b3 (d1 b).b3⟩ := by
  cases a; cases b
  simp only [xorE8, d1, V4.mk.injEq]
  exact ⟨xor_sum4_split _ _ _ _ _ _ _ _, xor_sum4_split _ _ _ _ _ _ _ _,
         xor_sum4_split _ _ _ _ _ _ _ _, xor_sum4_split _ _ _ _ _ _ _ _⟩

theorem torus_loops_coboundary_invariant (e : E8) (v : V4) :
    loops (xorE8 e (d0 v)) = loops e := by
  cases e; cases v
  simp only [loops, xorE8, d0, Prod.mk.injEq]
  constructor
  · rw [xor_rearrange4, xor_cancel2, Bool.xor_false]
  · rw [xor_rearrange4, xor_cancel2, Bool.xor_false]

private theorem xor_eq_of_eq_false (a b : Bool) (h : xor a b = false) : a = b := by
  cases a <;> cases b <;> simp at h ⊢

private theorem eq_xor_of_xor4 (x y z w : Bool) (h : xor (xor x y) (xor z w) = false) :
    z = xor (xor x y) w := by
  cases x <;> cases y <;> cases z <;> cases w <;> simp at h ⊢

/-- Any zero-syndrome record on the 2x2 torus with trivial loop parities is a coboundary. -/
theorem torus_zero_loops_is_exact (e : E8) (hc : d1 e = zeroV4)
    (hl : loops e = (false, false)) : ∃ v : V4, e = d0 v := by
  cases e with
  | mk e0 e1 e2 e3 e4 e5 e6 e7 =>
    simp only [d1, zeroV4, V4.mk.injEq] at hc
    simp only [loops, Prod.mk.injEq] at hl
    obtain ⟨h00, h01, h10, _⟩ := hc
    obtain ⟨hl0, hl1⟩ := hl
    have he1 : e1 = e0 := (xor_eq_of_eq_false e0 e1 hl0).symm
    have he6 : e6 = e4 := (xor_eq_of_eq_false e4 e6 hl1).symm
    have he2 : e2 = xor (xor e0 e5) e4 := eq_xor_of_xor4 e0 e5 e2 e4 h00
    have he3 : e3 = xor (xor e1 e4) e5 := eq_xor_of_xor4 e1 e4 e3 e5 h01
    have he7 : e7 = xor (xor e2 e0) e6 := by
      have ht : xor (xor e2 e7) (xor e0 e6) = false := h10
      cases e2 <;> cases e7 <;> cases e0 <;> cases e6 <;> simp at ht ⊢
    refine ⟨⟨false, e0, e4, xor e0 e5⟩, ?_⟩
    rw [he7, he3, he2, he1, he6]
    simp only [d0, E8.mk.injEq]
    cases e0 <;> cases e4 <;> cases e5 <;> simp

private theorem xorE8_eq_zero_iff (a b : E8) : xorE8 a b = zeroE8 ↔ a = b := by
  cases a; cases b
  simp only [xorE8, zeroE8, E8.mk.injEq]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨xor_eq_of_eq_false _ _ h0, xor_eq_of_eq_false _ _ h1,
           xor_eq_of_eq_false _ _ h2, xor_eq_of_eq_false _ _ h3,
           xor_eq_of_eq_false _ _ h4, xor_eq_of_eq_false _ _ h5,
           xor_eq_of_eq_false _ _ h6, xor_eq_of_eq_false _ _ h7⟩
  · intro ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    exact ⟨Bool.xor_self _, Bool.xor_self _, Bool.xor_self _, Bool.xor_self _,
           Bool.xor_self _, Bool.xor_self _, Bool.xor_self _, Bool.xor_self _⟩

private theorem xor_cancel_eq_false (a b c : Bool) (h : xor a b = c) :
    xor a (xor b c) = false := by
  revert a b c h; decide

/-- Two closed records on the 2x2 torus lie in the same coboundary class iff their loop parities agree. -/
theorem torus_loops_classify_closed (e1 e2 : E8)
    (hc1 : d1 e1 = zeroV4) (hc2 : d1 e2 = zeroV4) :
    (∃ v : V4, xorE8 e1 e2 = d0 v) ↔ loops e1 = loops e2 := by
  constructor
  · rintro ⟨v, hv⟩
    have he1 : e1 = xorE8 e2 (d0 v) := by
      have hxor : xorE8 e1 (xorE8 e2 (d0 v)) = zeroE8 := by
        simp only [xorE8, d0, zeroE8, E8.mk.injEq] at hv ⊢
        obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hv
        exact ⟨xor_cancel_eq_false _ _ _ h0, xor_cancel_eq_false _ _ _ h1,
               xor_cancel_eq_false _ _ _ h2, xor_cancel_eq_false _ _ _ h3,
               xor_cancel_eq_false _ _ _ h4, xor_cancel_eq_false _ _ _ h5,
               xor_cancel_eq_false _ _ _ h6, xor_cancel_eq_false _ _ _ h7⟩
      exact (xorE8_eq_zero_iff e1 (xorE8 e2 (d0 v))).mp hxor
    rw [he1]
    exact torus_loops_coboundary_invariant e2 v
  · intro hlp
    have hcd : d1 (xorE8 e1 e2) = zeroV4 := by
      rw [torus_d1_xor, hc1, hc2]
      rfl
    have hld : loops (xorE8 e1 e2) = (false, false) := by
      cases e1; cases e2
      simp only [loops, xorE8, Prod.mk.injEq] at hlp ⊢
      obtain ⟨hl1, hl2⟩ := hlp
      constructor
      · rw [xor_rearrange4, hl1, Bool.xor_self]
      · rw [xor_rearrange4, hl2, Bool.xor_self]
    exact torus_zero_loops_is_exact (xorE8 e1 e2) hcd hld

/-- DETECTOR_INADEQUATE: zero record and col-0 loop record share d1 = 0 yet have distinct loop classes. -/
theorem torus_syndrome_detector_inadequate :
    d1 zeroE8 = zeroV4 ∧
    d1 col0LoopE8 = zeroV4 ∧
    loops zeroE8 ≠ loops col0LoopE8 ∧
    (¬ ∃ v : V4, col0LoopE8 = d0 v) := by
  refine ⟨rfl, rfl, by decide, ?_⟩
  rintro ⟨v, hv⟩
  have h1 := torus_loops_classify_closed col0LoopE8 zeroE8 rfl rfl
  have hex : ∃ v' : V4, xorE8 col0LoopE8 zeroE8 = d0 v' := by
    refine ⟨v, ?_⟩
    rw [hv]
    cases d0 v
    simp [xorE8, zeroE8]
  have heq := h1.mp hex
  revert heq
  decide

/-- No decoder taking only the face syndrome d1 e can recover the loop class across all closed records. -/
theorem torus_no_syndrome_only_decoder :
    ¬ ∃ dec : V4 → Bool × Bool, ∀ e : E8, d1 e = zeroV4 → dec (d1 e) = loops e := by
  rintro ⟨dec, hdec⟩
  have h0 : dec zeroV4 = loops zeroE8 := by
    have h := hdec zeroE8 rfl
    exact h
  have h1 : dec zeroV4 = loops col0LoopE8 := by
    have h := hdec col0LoopE8 rfl
    exact h
  have heq : loops zeroE8 = loops col0LoopE8 := h0.symm.trans h1
  exact (by decide : loops zeroE8 ≠ loops col0LoopE8) heq

/-- One binary reading is insufficient to label the 4 torus loop classes (pigeonhole). -/
theorem torus_one_bit_insufficient :
    ∀ f : Bool × Bool → Bool, ∃ c1 c2 : Bool × Bool, c1 ≠ c2 ∧ f c1 = f c2 := by
  intro f
  cases hff : f (false, false) <;>
  cases hft : f (false, true) <;>
  cases htf : f (true, false) <;>
  cases htt : f (true, true)
  all_goals first
    | exact ⟨(false, false), (false, true), by decide, hff.trans hft.symm⟩
    | exact ⟨(false, false), (true, false), by decide, hff.trans htf.symm⟩
    | exact ⟨(false, true), (true, false), by decide, hft.trans htf.symm⟩

/-- Negative control: breaking a single edge leaves a nonzero open syndrome. -/
theorem torus_single_edge_open_defect : d1 singleEdgeE8 ≠ zeroV4 := by
  decide

def natToV4 (n : Nat) : V4 :=
  ⟨n % 2 == 1, (n / 2) % 2 == 1, (n / 4) % 2 == 1, (n / 8) % 2 == 1⟩

def natToE8 (n : Nat) : E8 :=
  ⟨n % 2 == 1, (n / 2) % 2 == 1, (n / 4) % 2 == 1, (n / 8) % 2 == 1,
   (n / 16) % 2 == 1, (n / 32) % 2 == 1, (n / 64) % 2 == 1, (n / 128) % 2 == 1⟩

theorem torus_closed_count :
    ((List.range 256).filter (fun n => d1 (natToE8 n) == zeroV4)).length = 32 := by
  decide

theorem torus_coboundary_count :
    ((List.range 256).filter (fun n =>
      (List.range 16).any (fun m => d0 (natToV4 m) == natToE8 n))).length = 8 := by
  decide

-- ============================================================================
-- 2. Universal L >= 2 Kitaev Ring Fixed Points & Pfaffian Separation
-- ============================================================================

def sumFin : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | k + 1, f =>
    sumFin k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨k, Nat.lt_succ_self k⟩

private theorem sumFin_zero (n : Nat) (f : Fin n → Int) (hf : ∀ i, f i = 0) :
    sumFin n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih _ (fun i => hf _), hf _]
    rfl

private theorem sumFin_single (n : Nat) (f : Fin n → Int) (k0 : Fin n)
    (hf : ∀ k : Fin n, k ≠ k0 → f k = 0) :
    sumFin n f = f k0 := by
  induction n with
  | zero => exact Fin.elim0 k0
  | succ m ih =>
    simp only [sumFin]
    by_cases hlast : k0.val = m
    · have hk0_eq : k0 = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hlast
      have hprefix : sumFin m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = 0 := by
        apply sumFin_zero
        intro i
        apply hf
        intro heq
        have hval := congrArg Fin.val heq
        simp at hval
        omega
      rw [hprefix, Int.zero_add, ← hk0_eq]
    · have hk0_lt : k0.val < m := by omega
      let k0' : Fin m := ⟨k0.val, hk0_lt⟩
      have hlast0 : f ⟨m, Nat.lt_succ_self m⟩ = 0 := by
        apply hf
        intro heq
        have hval := congrArg Fin.val heq
        simp at hval
        omega
      have hih : sumFin m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = f k0 := by
        have hp := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) k0' (by
          intro i hi
          apply hf
          intro heq
          apply hi
          have hval : i.val = k0.val := congrArg Fin.val heq
          exact Fin.ext hval)
        exact hp
      rw [hih, hlast0, Int.add_zero]

/-- A signed fixed-point pairing on `Fin N` giving skew-symmetric `A` with `A^2 = -I_N`. -/
structure SignedPairing (N : Nat) where
  mate : Fin N → Fin N
  sgn : Fin N → Int
  mate_invol : ∀ i, mate (mate i) = i
  mate_ne : ∀ i, mate i ≠ i
  sgn_antisym : ∀ i, sgn (mate i) = - sgn i
  sgn_sq : ∀ i, sgn i * sgn i = 1

def pairingMat {N : Nat} (P : SignedPairing N) (i j : Fin N) : Int :=
  if j = P.mate i then P.sgn i else 0

theorem pairingMat_skew {N : Nat} (P : SignedPairing N) (i j : Fin N) :
    pairingMat P i j = - pairingMat P j i := by
  unfold pairingMat
  by_cases h1 : j = P.mate i
  · subst h1
    rw [if_pos rfl, P.mate_invol i, if_pos rfl, P.sgn_antisym i, Int.neg_neg]
  · have h2 : ¬ (i = P.mate j) := by
      intro heq
      apply h1
      rw [heq, P.mate_invol j]
    rw [if_neg h1, if_neg h2]
    rfl

theorem pairingMat_sq_neg_id {N : Nat} (P : SignedPairing N) (i j : Fin N) :
    sumFin N (fun k => pairingMat P i k * pairingMat P k j) =
      if i = j then -1 else 0 := by
  have hsingle : ∀ k : Fin N, k ≠ P.mate i → pairingMat P i k * pairingMat P k j = 0 := by
    intro k hk
    unfold pairingMat
    rw [if_neg hk, Int.zero_mul]
  rw [sumFin_single N _ (P.mate i) hsingle]
  unfold pairingMat
  rw [if_pos rfl, P.mate_invol i]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, if_pos rfl, P.sgn_antisym i]
    have hs : P.sgn i * -P.sgn i = -(P.sgn i * P.sgn i) := Int.mul_neg _ _
    rw [hs, P.sgn_sq i]
  · have hjni : j ≠ i := fun h => hij h.symm
    rw [if_neg hjni, if_neg hij, Int.mul_zero]

/-- On-site Kitaev pairing for L >= 1: (0,1), (2,3), ..., (2L-2, 2L-1) with upper entries +1. -/
def onsitePairing (L : Nat) : SignedPairing (2 * L) where
  mate i :=
    if _ : i.val % 2 = 0 then ⟨i.val + 1, by
      have hlt : i.val < 2 * L := i.isLt
      omega⟩
    else ⟨i.val - 1, by
      have hlt : i.val < 2 * L := i.isLt
      omega⟩
  sgn i := if i.val % 2 = 0 then 1 else -1
  mate_invol i := by
    apply Fin.ext
    by_cases h : i.val % 2 = 0
    · have hne : ¬ ((i.val + 1) % 2 = 0) := by omega
      simp [h, hne]
    · have hev : (i.val - 1) % 2 = 0 := by omega
      simp [h, hev]
      omega
  mate_ne i := by
    intro heq
    have hv := congrArg Fin.val heq
    by_cases h : i.val % 2 = 0
    · rw [dif_pos h] at hv
      exact Nat.succ_ne_self i.val hv
    · rw [dif_neg h] at hv
      have hpos : 0 < i.val := Nat.pos_of_ne_zero (fun hz => h (by rw [hz]))
      exact Nat.ne_of_lt (Nat.sub_lt hpos Nat.zero_lt_one) hv
  sgn_antisym i := by
    by_cases h : i.val % 2 = 0
    · have hne : ¬ ((i.val + 1) % 2 = 0) := by omega
      simp [h, hne]
    · have hev : (i.val - 1) % 2 = 0 := by omega
      simp [h, hev]
  sgn_sq i := by
    by_cases h : i.val % 2 = 0 <;> simp [h]

/-- Intersite Kitaev pairing for L = m + 2 >= 2 and twist s in {+1, -1}:
    closing bond (0, 2L-1) has upper entry -s, and (2k+1, 2k+2) has +1. -/
def intersitePairing (m : Nat) (s : Int) (hs : s = 1 ∨ s = -1) : SignedPairing (2 * (m + 2)) where
  mate i :=
    if _ : i.val = 0 then ⟨2 * m + 3, by omega⟩
    else if _ : i.val = 2 * m + 3 then ⟨0, by omega⟩
    else if _ : i.val % 2 = 1 then ⟨i.val + 1, by
      have hlt : i.val < 2 * (m + 2) := i.isLt
      omega⟩
    else ⟨i.val - 1, by
      have hlt : i.val < 2 * (m + 2) := i.isLt
      omega⟩
  sgn i :=
    if i.val = 0 then -s
    else if i.val = 2 * m + 3 then s
    else if i.val % 2 = 1 then 1 else -1
  mate_invol i := by
    apply Fin.ext
    by_cases h0 : i.val = 0
    · simp [h0]
    · by_cases hlast : i.val = 2 * m + 3
      · simp [hlast]
      · by_cases hodd : i.val % 2 = 1
        · have hlt : i.val < 2 * (m + 2) := i.isLt
          have hnlast2 : i.val ≠ 2 * m + 2 := by omega
          have hneven : ¬ ((i.val + 1) % 2 = 1) := by omega
          simp [h0, hlast, hodd, hnlast2, hneven]
        · have hn0 : i.val - 1 ≠ 0 := by omega
          have hnlast : i.val - 1 ≠ 2 * m + 3 := by omega
          have hmod : (i.val - 1) % 2 = 1 := by omega
          simp [h0, hlast, hodd, hn0, hnlast, hmod]
          omega
  mate_ne i := by
    intro heq
    have hv := congrArg Fin.val heq
    by_cases h0 : i.val = 0
    · rw [dif_pos h0] at hv
      rw [h0] at hv
      exact Nat.succ_ne_zero (2 * m + 2) hv
    · by_cases hlast : i.val = 2 * m + 3
      · rw [dif_neg h0, dif_pos hlast] at hv
        rw [hlast] at hv
        exact Nat.succ_ne_zero (2 * m + 2) hv.symm
      · by_cases hodd : i.val % 2 = 1
        · rw [dif_neg h0, dif_neg hlast, dif_pos hodd] at hv
          exact Nat.succ_ne_self i.val hv
        · rw [dif_neg h0, dif_neg hlast, dif_neg hodd] at hv
          have hpos : 0 < i.val := Nat.pos_of_ne_zero h0
          exact Nat.ne_of_lt (Nat.sub_lt hpos Nat.zero_lt_one) hv
  sgn_antisym i := by
    by_cases h0 : i.val = 0
    · simp [h0]
    · by_cases hlast : i.val = 2 * m + 3
      · simp [hlast]
      · by_cases hodd : i.val % 2 = 1
        · have hlt : i.val < 2 * (m + 2) := i.isLt
          have hnlast2 : i.val ≠ 2 * m + 2 := by omega
          have hneven : ¬ ((i.val + 1) % 2 = 1) := by omega
          simp [h0, hlast, hodd, hnlast2, hneven]
        · have hn0 : i.val - 1 ≠ 0 := by omega
          have hnlast : i.val - 1 ≠ 2 * m + 3 := by omega
          have hmod : (i.val - 1) % 2 = 1 := by omega
          simp [h0, hlast, hodd, hn0, hnlast, hmod]
  sgn_sq i := by
    by_cases h0 : i.val = 0
    · rw [if_pos h0]
      rcases hs with h1 | h1 <;> simp [h1]
    · by_cases hlast : i.val = 2 * m + 3
      · rw [if_neg h0, if_pos hlast]
        rcases hs with h1 | h1 <;> simp [h1]
      · by_cases hodd : i.val % 2 = 1 <;> simp [h0, hlast, hodd]

def onsiteA (L : Nat) : Fin (2 * L) → Fin (2 * L) → Int :=
  pairingMat (onsitePairing L)

def intersiteA (m : Nat) (s : Int) (hs : s = 1 ∨ s = -1) :
    Fin (2 * (m + 2)) → Fin (2 * (m + 2)) → Int :=
  pairingMat (intersitePairing m s hs)

/-- Equal spectra core for ALL L = m + 2 >= 2 and both twists s in {+1, -1}:
    both on-site and intersite matrices are skew-symmetric and square to -I_{2L}. -/
theorem kitaev_ring_equal_sq_all_L (m : Nat) (s : Int) (hs : s = 1 ∨ s = -1) :
    (∀ i j, onsiteA (m + 2) i j = - onsiteA (m + 2) j i) ∧
    (∀ i j, sumFin (2 * (m + 2)) (fun k => onsiteA (m + 2) i k * onsiteA (m + 2) k j) =
      if i = j then -1 else 0) ∧
    (∀ i j, intersiteA m s hs i j = - intersiteA m s hs j i) ∧
    (∀ i j, sumFin (2 * (m + 2)) (fun k => intersiteA m s hs i k * intersiteA m s hs k j) =
      if i = j then -1 else 0) :=
  ⟨fun i j => pairingMat_skew (onsitePairing (m + 2)) i j,
   fun i j => pairingMat_sq_neg_id (onsitePairing (m + 2)) i j,
   fun i j => pairingMat_skew (intersitePairing m s hs) i j,
   fun i j => pairingMat_sq_neg_id (intersitePairing m s hs) i j⟩

/-- Monotonic inclusion of Fin (2*n) into Fin (2*(n+1)) deleting {0, j.val + 1}. -/
def minorIndex (n : Nat) (j : Fin (2 * n + 1)) (x : Fin (2 * n)) : Fin (2 * (n + 1)) :=
  if _ : x.val < j.val then ⟨x.val + 1, by
    have hlt : x.val < 2 * n := x.isLt
    omega⟩
  else ⟨x.val + 2, by
    have hlt : x.val < 2 * n := x.isLt
    omega⟩

def minorPair (n : Nat) (A : Fin (2 * (n + 1)) → Fin (2 * (n + 1)) → Int)
    (j : Fin (2 * n + 1)) (x y : Fin (2 * n)) : Int :=
  A (minorIndex n j x) (minorIndex n j y)

/-- Recursive Laplace/cofactor Pfaffian of a 2n x 2n matrix along row 0. -/
def pfaffian : (n : Nat) → (Fin (2 * n) → Fin (2 * n) → Int) → Int
  | 0, _ => 1
  | n + 1, A =>
    sumFin (2 * n + 1) fun j =>
      let sign : Int := if j.val % 2 = 0 then 1 else -1
      sign * A ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩ * pfaffian n (minorPair n A j)

private theorem minorPair_onsite (n : Nat) :
    minorPair n (onsiteA (n + 1)) ⟨0, by omega⟩ = onsiteA n := by
  funext x y
  unfold minorPair minorIndex onsiteA pairingMat onsitePairing
  have hx : ¬ (x.val < 0) := by omega
  have hy : ¬ (y.val < 0) := by omega
  simp only [hx, hy, dite_false]
  have hmodx : (x.val + 2) % 2 = x.val % 2 := by omega
  by_cases hxm : x.val % 2 = 0
  · simp only [hxm, hmodx, ite_true, dite_true, Fin.ext_iff]
    by_cases heq : y.val = x.val + 1
    · simp [heq]
    · simp [heq]
  · have hmodx' : (x.val + 2) % 2 ≠ 0 := by omega
    simp only [hxm, hmodx', ite_false, dite_false, Fin.ext_iff]
    by_cases heq : y.val = x.val - 1
    · simp [heq]; omega
    · simp [heq]; omega

theorem pfaffian_onsite (n : Nat) : pfaffian n (onsiteA n) = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [pfaffian]
    have hsingle : ∀ j : Fin (2 * k + 1), j ≠ ⟨0, by omega⟩ →
        (if j.val % 2 = 0 then (1 : Int) else -1) *
          onsiteA (k + 1) ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩ *
          pfaffian k (minorPair k (onsiteA (k + 1)) j) = 0 := by
      intro j hj
      have hjne0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
      have hA0 : onsiteA (k + 1) ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩ = 0 := by
        unfold onsiteA pairingMat
        have hmate : (onsitePairing (k + 1)).mate ⟨0, by omega⟩ = ⟨1, by omega⟩ := rfl
        have hneq : (⟨j.val + 1, by omega⟩ : Fin (2 * (k + 1))) ≠ ⟨1, by omega⟩ := by
          intro h; apply hjne0; exact Nat.succ.inj (congrArg Fin.val h)
        rw [hmate, if_neg hneq]
      rw [hA0, Int.mul_zero, Int.zero_mul]
    rw [sumFin_single (2 * k + 1) _ ⟨0, by omega⟩ hsingle]
    have hA01 : onsiteA (k + 1) ⟨0, by omega⟩ ⟨(⟨0, by omega⟩ : Fin (2 * k + 1)).val + 1, by omega⟩ = 1 := rfl
    rw [minorPair_onsite k, ih, hA01]
    rfl

private theorem minorPair_intersite (m : Nat) (s : Int) (hs : s = 1 ∨ s = -1) :
    minorPair (m + 1) (intersiteA m s hs) ⟨2 * m + 2, by omega⟩ = onsiteA (m + 1) := by
  funext x y
  unfold minorPair minorIndex intersiteA onsiteA pairingMat intersitePairing onsitePairing
  have hxlt : x.val < 2 * m + 2 := x.isLt
  have hylt : y.val < 2 * m + 2 := y.isLt
  simp only [hxlt, hylt, dite_true]
  have hx0 : x.val + 1 ≠ 0 := by omega
  have hxlast : x.val + 1 ≠ 2 * m + 3 := by omega
  simp only [hx0, hxlast, ite_false, dite_false]
  by_cases hxm : x.val % 2 = 0
  · have hodd : (x.val + 1) % 2 = 1 := by omega
    simp only [hxm, hodd, ite_true, dite_true, Fin.ext_iff]
    by_cases heq : y.val = x.val + 1
    · simp [heq]
    · simp [heq]
  · have hnotodd : (x.val + 1) % 2 ≠ 1 := by omega
    simp only [hxm, hnotodd, ite_false, dite_false, Fin.ext_iff]
    by_cases heq : y.val = x.val - 1
    · simp [heq]; omega
    · simp [heq]; omega

theorem pfaffian_intersite (m : Nat) (s : Int) (hs : s = 1 ∨ s = -1) :
    pfaffian (m + 2) (intersiteA m s hs) = -s := by
  unfold pfaffian
  let jlast : Fin (2 * (m + 1) + 1) := ⟨2 * m + 2, by omega⟩
  have hjval : jlast.val = 2 * m + 2 := rfl
  have hsingle : ∀ j : Fin (2 * (m + 1) + 1), j ≠ jlast →
      (if j.val % 2 = 0 then (1 : Int) else -1) *
        intersiteA m s hs ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩ *
        pfaffian (m + 1) (minorPair (m + 1) (intersiteA m s hs) j) = 0 := by
    intro j hj
    have hjne : j.val + 1 ≠ 2 * m + 3 := by
      intro heq
      apply hj
      apply Fin.ext
      rw [hjval]
      omega
    have hA0 : intersiteA m s hs ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩ = 0 := by
      unfold intersiteA pairingMat intersitePairing
      have hneq : (⟨j.val + 1, by omega⟩ : Fin (2 * (m + 2))) ≠ ⟨2 * m + 3, by omega⟩ := by
        intro heq; exact hjne (congrArg Fin.val heq)
      simp [hneq]
    rw [hA0, Int.mul_zero, Int.zero_mul]
  rw [sumFin_single (2 * (m + 1) + 1) _ jlast hsingle]
  have hjmod : jlast.val % 2 = 0 := by rw [hjval]; omega
  have hA0last : intersiteA m s hs ⟨0, by omega⟩ ⟨jlast.val + 1, by omega⟩ = -s := by
    unfold intersiteA pairingMat intersitePairing
    have heq : (⟨jlast.val + 1, by omega⟩ : Fin (2 * (m + 2))) = ⟨2 * m + 3, by omega⟩ := by
      apply Fin.ext; rfl
    simp [heq]
  rw [show minorPair (m + 1) (intersiteA m s hs) jlast = onsiteA (m + 1) from
      minorPair_intersite m s hs]
  rw [pfaffian_onsite (m + 1), hA0last]
  have hsgn : (if jlast.val % 2 = 0 then (1 : Int) else -1) = 1 := if_pos hjmod
  rw [hsgn]
  omega

/-- Opposite boundary-parity products for ALL L = m + 2 >= 2:
    nu_onsite = +1 while nu_intersite = -1. -/
theorem kitaev_ring_parity_product_separates_all_L (m : Nat) :
    pfaffian (m + 2) (onsiteA (m + 2)) * pfaffian (m + 2) (onsiteA (m + 2)) = 1 ∧
    pfaffian (m + 2) (intersiteA m 1 (Or.inl rfl)) *
      pfaffian (m + 2) (intersiteA m (-1) (Or.inr rfl)) = -1 := by
  rw [pfaffian_onsite (m + 2), pfaffian_intersite m 1 (Or.inl rfl),
      pfaffian_intersite m (-1) (Or.inr rfl)]
  decide

/-- Three-site general scaled Kitaev ring matrix (2*A) for integer parameters (t2, d2, mu2, s).
    InMajorana order (a1, b1, a2, b2, a3, b3) = (0..5), bonds match `majorana_fock_algebra.rs`. -/
def kitaevScaled3 (t2 d2 mu2 s : Int) (i j : Fin 6) : Int :=
  match i.val, j.val with
  | 0, 1 => -mu2 | 1, 0 => mu2
  | 2, 3 => -mu2 | 3, 2 => mu2
  | 4, 5 => -mu2 | 5, 4 => mu2
  | 0, 3 => d2 - t2 | 3, 0 => -(d2 - t2)
  | 1, 2 => t2 + d2 | 2, 1 => -(t2 + d2)
  | 2, 5 => d2 - t2 | 5, 2 => -(d2 - t2)
  | 3, 4 => t2 + d2 | 4, 3 => -(t2 + d2)
  | 0, 5 => -s * (t2 + d2) | 5, 0 => s * (t2 + d2)
  | 1, 4 => -s * (d2 - t2) | 4, 1 => s * (d2 - t2)
  | _, _ => 0

/-- 3-site gap-closing negative control (2*t = 1, 2*Delta = 1, 2*mu = -2, s = +1) gives Pfaffian 0. -/
theorem kitaev_ring_3_gap_closing_pfaffian_zero :
    pfaffian 3 (kitaevScaled3 1 1 (-2) 1) = 0 ∧
    pfaffian 3 (kitaevScaled3 0 0 (-2) 1) * pfaffian 3 (kitaevScaled3 0 0 (-2) (-1)) = 64 ∧
    pfaffian 3 (kitaevScaled3 1 1 0 1) * pfaffian 3 (kitaevScaled3 1 1 0 (-1)) = -64 := by
  decide

-- Unequal hopping and pairing detect the directed-bond sign, including the closing bond.
example : pfaffian 3 (kitaevScaled3 1 0 (-2) 1) = 0 ∧
    pfaffian 3 (kitaevScaled3 0 1 (-2) 1) = 14 ∧
    kitaevScaled3 1 0 (-2) (-1) 4 1 = 1 := by decide

-- ============================================================================
-- 3. Google QSP theta = 0 Phase-Blindness Control
-- ============================================================================

def qspResponse (f : Int → Int) (theta phi : Int) : Int :=
  theta * f phi

/-- At theta = 0 (ideal CZ target), translational invariance leaves phi unidentified
    (`google_qm_qmc/docs/qsp-calibration.md` L42-44). -/
theorem qsp_zero_theta_phase_blind (f : Int → Int) (phi1 phi2 : Int) :
    qspResponse f 0 phi1 = qspResponse f 0 phi2 := by
  simp [qspResponse]

end MajoranaReadoutObstructions
