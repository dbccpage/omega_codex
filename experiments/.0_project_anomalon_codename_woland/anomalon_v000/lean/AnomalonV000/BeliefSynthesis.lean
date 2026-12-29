import AnomalonV000.Core

set_option autoImplicit false

/-!
# AnomalonV000.BeliefSynthesis

AuthorityEffect: None.
Terms: `AnomalonV000.Core` (`Init` only). Zero Mathlib, zero `sorry`, zero `admit`,
zero custom axioms, zero `native_decide`, zero `unsafe`.
Closes `GAP-03` (partial-observation belief-MDP/game synthesis beyond the 2-state
blind-move countermodel `F358`):
1. Exact parametric bijection `encodeBitSet : BitSet n → Fin (2^n)` and
   `decodeBitSet : Fin (2^n) → BitSet n` with `decode_encode` and `encode_decode`.
2. `POGame n a o`, belief-subset dynamics (`beliefSafe`, `beliefGoal`, `beliefEnabled`,
   `beliefNext`, `beliefCpre`), and executable least fixed point `beliefWinSure`.
3. Inductive `BeliefStrategy` and exact soundness/completeness theorem
   `beliefWinSure_iff_strategy`, plus executable action extractor
   `extractBeliefAction` and `belief_winning_step_has_action`.
4. Concrete executable separation witnesses:
   - `f358_blind_belief_loses` (`n=2, a=2, o=1`),
   - `f358_probe_then_act_beats_memoryless` (`n=4, a=3, o=3`, `2^4 = 16`):
     belief-space strategy wins via probe-then-act, while no memoryless
     observation-only policy wins from initial belief `{0, 1}`.
-/

namespace AnomalonV000.BeliefSynthesis

open AnomalonV000.Core
open AnomalonV000.Core.BitSet

/-! ## 1. Parametric bijection `BitSet n ≃ Fin (2^n)` -/

def encodeNat : (n : Nat) → BitSet n → Nat
  | 0, _ => 0
  | n + 1, bs =>
    (if bs ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) +
    2 * encodeNat n (fun i => bs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem encodeNat_lt : ∀ (n : Nat) (bs : BitSet n), encodeNat n bs < 2 ^ n
  | 0, _ => Nat.zero_lt_one
  | n + 1, bs => by
    have ih := encodeNat_lt n (fun i => bs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    have hbit : (if bs ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) ≤ 1 := by
      cases bs ⟨0, Nat.zero_lt_succ n⟩ <;> decide
    unfold encodeNat
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by
      rw [Nat.pow_succ, Nat.mul_comm]
    omega

def encodeBitSet {n : Nat} (bs : BitSet n) : Fin (2 ^ n) :=
  ⟨encodeNat n bs, encodeNat_lt n bs⟩

def decodeNat : (n : Nat) → Nat → BitSet n
  | 0, _ => fun i => Fin.elim0 i
  | n + 1, k => fun i =>
    if h : i.val = 0 then k % 2 == 1
    else decodeNat n (k / 2) ⟨i.val - 1, by omega⟩

def decodeBitSet {n : Nat} (idx : Fin (2 ^ n)) : BitSet n :=
  decodeNat n idx.val

theorem decodeNat_encodeNat : ∀ (n : Nat) (bs : BitSet n),
    decodeNat n (encodeNat n bs) = bs
  | 0, bs => funext fun i => Fin.elim0 i
  | n + 1, bs => by
    funext i
    unfold decodeNat encodeNat
    by_cases h0 : i.val = 0
    · have hi : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext h0
      subst hi
      cases hval : bs ⟨0, Nat.zero_lt_succ n⟩ <;> simp
    · have hdiv : ((if bs ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) +
          2 * encodeNat n (fun j => bs ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) / 2 =
          encodeNat n (fun j => bs ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := by
        cases bs ⟨0, Nat.zero_lt_succ n⟩ <;> simp <;> omega
      simp only [h0, ↓reduceDIte, hdiv]
      have ih := congrFun (decodeNat_encodeNat n (fun j => bs ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))
        ⟨i.val - 1, by omega⟩
      rw [ih]
      have hidx : (⟨i.val - 1 + 1, Nat.succ_lt_succ (by omega)⟩ : Fin (n + 1)) = i := by
        apply Fin.ext; dsimp; omega
      rw [hidx]

theorem decode_encode {n : Nat} (bs : BitSet n) :
    decodeBitSet (encodeBitSet bs) = bs :=
  decodeNat_encodeNat n bs

theorem encodeNat_decodeNat : ∀ (n : Nat) (k : Nat), k < 2 ^ n →
    encodeNat n (decodeNat n k) = k
  | 0, k, hk => by
    have hk0 : k = 0 := by
      have : 2 ^ 0 = 1 := rfl
      omega
    subst hk0
    rfl
  | n + 1, k, hk => by
    unfold encodeNat
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdivLt : k / 2 < 2 ^ n := by omega
    have htail : (fun i : Fin n => decodeNat (n + 1) k ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
        decodeNat n (k / 2) := by
      funext i
      rw [decodeNat]
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
    rw [htail, encodeNat_decodeNat n (k / 2) hdivLt]
    have hHead : decodeNat (n + 1) k ⟨0, Nat.zero_lt_succ n⟩ = (k % 2 == 1) := by
      unfold decodeNat; simp
    rw [hHead]
    have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · rw [h0]; simp; omega
    · rw [h1]; simp; omega

theorem encode_decode {n : Nat} (idx : Fin (2 ^ n)) :
    encodeBitSet (decodeBitSet idx) = idx :=
  Fin.ext (encodeNat_decodeNat n idx.val idx.isLt)

/-! ## 2. Partial-observation two-player game (`POGame`) & belief-subset operator -/

structure POGame (n a o : Nat) where
  P : BitSet n
  T : BitSet n
  obs : Fin n → Fin o
  enabled : Fin n → Fin a → Bool
  outcomes : Fin n → Fin a → BitSet n
  nonempty_out : ∀ x act, enabled x act = true → ∃ y, outcomes x act y = true

def beliefSafe {n a o : Nat} (G : POGame n a o) (B : BitSet n) : Bool :=
  subsetb B G.P

def beliefGoal {n a o : Nat} (G : POGame n a o) (B : BitSet n) : Bool :=
  subsetb B (inter G.T G.P)

def beliefEnabled {n a o : Nat} (G : POGame n a o) (B : BitSet n) (act : Fin a) : Bool :=
  (List.finRange n).all (fun x => !B x || G.enabled x act)

def beliefNext {n a o : Nat} (G : POGame n a o) (B : BitSet n) (act : Fin a) (ov : Fin o) :
    BitSet n :=
  fun y => decide (G.obs y = ov ∧ ∃ x : Fin n, B x = true ∧ G.outcomes x act y = true)

def beliefNonEmpty {n : Nat} (B : BitSet n) : Bool :=
  (List.finRange n).any B

theorem beliefNonEmpty_iff {n : Nat} (B : BitSet n) :
    beliefNonEmpty B = true ↔ ∃ x : Fin n, B x = true := by
  simp [beliefNonEmpty, List.any_eq_true, List.mem_finRange]

theorem beliefEnabled_iff {n a o : Nat} (G : POGame n a o) (B : BitSet n) (act : Fin a) :
    beliefEnabled G B act = true ↔ ∀ x : Fin n, B x = true → G.enabled x act = true := by
  unfold beliefEnabled
  simp only [List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h x hx
    have := h x
    simp [hx] at this
    exact this
  · intro h x
    cases hx : B x with
    | false => rfl
    | true => simp [h x hx]

def beliefGoals {n a o : Nat} (G : POGame n a o) : BitSet (2 ^ n) :=
  fun idx => beliefGoal G (decodeBitSet idx)

def beliefCpre {n a o : Nat} (G : POGame n a o) (W : BitSet (2 ^ n)) : BitSet (2 ^ n) :=
  fun idx =>
    let B := decodeBitSet idx
    beliefSafe G B &&
    (List.finRange a).any (fun act =>
      beliefEnabled G B act &&
      (List.finRange o).all (fun ov =>
        let B' := beliefNext G B act ov
        !beliefNonEmpty B' || W (encodeBitSet B')))

theorem beliefCpre_mono {n a o : Nat} (G : POGame n a o) : OpMono (beliefCpre G) := by
  intro W₁ W₂ hW idx hidx
  unfold beliefCpre at hidx ⊢
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, List.mem_finRange,
    true_implies, Bool.or_eq_true, Bool.not_eq_true'] at hidx ⊢
  refine ⟨hidx.1, ?_⟩
  rcases hidx.2 with ⟨act, _, hen, hObs⟩
  refine ⟨act, trivial, hen, fun ov => ?_⟩
  rcases hObs ov with hE | hIn
  · exact Or.inl hE
  · exact Or.inr (hW _ hIn)

/-- Executable sure-winning belief-set solver via `lfpFin`. -/
def beliefWinSure {n a o : Nat} (G : POGame n a o) : BitSet (2 ^ n) :=
  lfpFin (closeOp (beliefGoals G) (beliefCpre G))

/-! ## 3. Exact soundness and completeness of belief-space synthesis -/

inductive BeliefStrategy {n a o : Nat} (G : POGame n a o) : BitSet n → Prop
  | goal {B : BitSet n} (hG : subset B (inter G.T G.P)) : BeliefStrategy G B
  | step {B : BitSet n} (hSafe : subset B G.P) (act : Fin a)
      (hEn : ∀ x, B x = true → G.enabled x act = true)
      (hNext : ∀ ov : Fin o,
        (∃ y, beliefNext G B act ov y = true) → BeliefStrategy G (beliefNext G B act ov)) :
      BeliefStrategy G B

theorem beliefWinSure_iff_strategy {n a o : Nat} (G : POGame n a o) (B : BitSet n) :
    beliefWinSure G (encodeBitSet B) = true ↔ BeliefStrategy G B := by
  constructor
  · intro hWin
    have hGen : ∀ idx : Fin (2 ^ n), beliefWinSure G idx = true →
        BeliefStrategy G (decodeBitSet idx) := by
      have hLift : ∀ k (idx : Fin (2 ^ n)),
          iterF (closeOp (beliefGoals G) (beliefCpre G)) k empty idx = true →
          BeliefStrategy G (decodeBitSet idx) := by
        intro k
        induction k with
        | zero => intro _ h; cases h
        | succ k ih =>
          intro idx h
          have hUnfold : iterF (closeOp (beliefGoals G) (beliefCpre G)) (k + 1) empty idx =
              closeOp (beliefGoals G) (beliefCpre G)
                (iterF (closeOp (beliefGoals G) (beliefCpre G)) k empty) idx :=
            congrFun (iterF_comm (closeOp (beliefGoals G) (beliefCpre G)) k empty) idx
          rw [hUnfold] at h
          simp only [closeOp, union, Bool.or_eq_true] at h
          rcases h with hG | hOld | hPre
          · exact BeliefStrategy.goal (by simpa [beliefGoals, beliefGoal, subsetb] using hG)
          · exact ih idx hOld
          · unfold beliefCpre at hPre
            simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, List.mem_finRange,
              true_implies, Bool.or_eq_true, Bool.not_eq_true'] at hPre
            have hSafe : subset (decodeBitSet idx) G.P := by
              simpa [beliefSafe, subsetb] using hPre.1
            obtain ⟨act, _, hEnB, hObs⟩ := hPre.2
            refine BeliefStrategy.step hSafe act ((beliefEnabled_iff G _ act).mp hEnB) ?_
            intro ov hNE
            rcases hObs ov with hEmpty | hIn
            · have := (beliefNonEmpty_iff _).mpr hNE
              rw [hEmpty] at this; cases this
            · have hS := ih (encodeBitSet (beliefNext G (decodeBitSet idx) act ov)) hIn
              rwa [decode_encode] at hS
      exact hLift (2 ^ n)
    have hS := hGen (encodeBitSet B) hWin
    rwa [decode_encode] at hS
  · intro hStrat
    induction hStrat with
    | @goal B hG =>
      have hcl := lfpFin_closed (closeOp (beliefGoals G) (beliefCpre G)) (closeOp_ext _ _)
      have hGoalB : beliefGoals G (encodeBitSet B) = true := by
        unfold beliefGoals beliefGoal subsetb
        rw [decode_encode]
        exact decide_eq_true hG
      exact ((closeOp_closed_iff _ _ _).mp hcl).1 (encodeBitSet B) hGoalB
    | @step B hSafe act hEn _ ih =>
      have hcl := lfpFin_closed (closeOp (beliefGoals G) (beliefCpre G)) (closeOp_ext _ _)
      apply ((closeOp_closed_iff _ _ _).mp hcl).2
      unfold beliefCpre
      simp only [decode_encode, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
        List.mem_finRange, true_implies, Bool.or_eq_true, Bool.not_eq_true']
      refine ⟨by simpa [beliefSafe, subsetb] using hSafe,
              act, trivial, (beliefEnabled_iff G B act).mpr hEn, fun ov => ?_⟩
      cases hne : beliefNonEmpty (beliefNext G B act ov) with
      | false => exact Or.inl rfl
      | true => exact Or.inr (ih ov ((beliefNonEmpty_iff _).mp hne))

/-- Executable action extraction from a winning belief step. -/
def extractBeliefAction {n a o : Nat} (G : POGame n a o) (B : BitSet n)
    (W : BitSet (2 ^ n)) : Option (Fin a) :=
  (List.finRange a).find? (fun act =>
    beliefEnabled G B act &&
    (List.finRange o).all (fun ov =>
      let B' := beliefNext G B act ov
      !beliefNonEmpty B' || W (encodeBitSet B')))

theorem belief_winning_step_has_action {n a o : Nat} (G : POGame n a o) (B : BitSet n)
    (k : Nat)
    (hNew : iterF (closeOp (beliefGoals G) (beliefCpre G)) (k + 1) empty (encodeBitSet B) = true)
    (hNotOld : iterF (closeOp (beliefGoals G) (beliefCpre G)) k empty (encodeBitSet B) = false)
    (hNotGoal : beliefGoal G B = false) :
    ∃ act, extractBeliefAction G B (iterF (closeOp (beliefGoals G) (beliefCpre G)) k empty) = some act := by
  have hUnfold : iterF (closeOp (beliefGoals G) (beliefCpre G)) (k + 1) empty (encodeBitSet B) =
      closeOp (beliefGoals G) (beliefCpre G)
        (iterF (closeOp (beliefGoals G) (beliefCpre G)) k empty) (encodeBitSet B) :=
    congrFun (iterF_comm (closeOp (beliefGoals G) (beliefCpre G)) k empty) (encodeBitSet B)
  rw [hUnfold] at hNew
  have hG : beliefGoals G (encodeBitSet B) = false := by
    unfold beliefGoals
    rwa [decode_encode]
  have hPre : beliefCpre G (iterF (closeOp (beliefGoals G) (beliefCpre G)) k empty) (encodeBitSet B) = true := by
    change (beliefGoals G (encodeBitSet B) ||
      (iterF (closeOp (beliefGoals G) (beliefCpre G)) k empty (encodeBitSet B) ||
        beliefCpre G (iterF (closeOp (beliefGoals G) (beliefCpre G)) k empty) (encodeBitSet B))) = true at hNew
    rw [hG, hNotOld] at hNew
    simpa only [Bool.false_or] using hNew
  have hPre' : beliefSafe G B = true ∧
      ∃ act ∈ List.finRange a,
        (beliefEnabled G B act &&
          (List.finRange o).all (fun ov =>
            let B' := beliefNext G B act ov
            !beliefNonEmpty B' ||
              iterF (closeOp (beliefGoals G) (beliefCpre G)) k empty (encodeBitSet B'))) = true := by
    unfold beliefCpre at hPre
    rw [decode_encode] at hPre
    simp only [Bool.and_eq_true, List.any_eq_true] at hPre
    refine ⟨hPre.1, ?_⟩
    obtain ⟨act, hMem, hEn, hAll⟩ := hPre.2
    exact ⟨act, hMem, Bool.and_eq_true _ _ |>.mpr ⟨hEn, hAll⟩⟩
  obtain ⟨act, hMem, hPred⟩ := hPre'.2
  cases hf : extractBeliefAction G B (iterF (closeOp (beliefGoals G) (beliefCpre G)) k empty) with
  | some a' => exact ⟨a', rfl⟩
  | none =>
    have hno := List.find?_eq_none.mp hf act hMem
    exact absurd hPred hno

/-! ## 4. Executable separation witnesses (`F358` & probe-then-act vs memoryless) -/

/-- (`F358` in belief space) 2-state blind game (`n=2, a=2, o=1`): initial belief `univ`
    cannot be won by any belief-space strategy. -/
theorem f358_blind_belief_loses :
    let G : POGame 2 2 1 := {
      P := univ
      T := singleton ⟨1, by omega⟩
      obs := fun _ => ⟨0, by omega⟩
      enabled := fun _ _ => true
      outcomes := fun x act =>
        if x.val = act.val then singleton ⟨1, by omega⟩ else singleton ⟨0, by omega⟩
      nonempty_out := fun x act _ => by
        by_cases h : x.val = act.val
        · exact ⟨⟨1, by omega⟩, by simp [h, BitSet.singleton]⟩
        · exact ⟨⟨0, by omega⟩, by simp [h, BitSet.singleton]⟩
    }
    beliefWinSure G (encodeBitSet univ) = false := by
  decide

/-- 4-state `POGame` (`n=4, a=3, o=3`, `2^4 = 16`):
    - States `0, 1` share observation `0`; state `2` has obs `1`; target `T = {3}` has obs `2`.
    - Action `0` sends `0 → 3, 1 → 1, 2 → 3, 3 → 3`.
    - Action `1` sends `0 → 0, 1 → 3, 2 → 2, 3 → 3`.
    - Action `2` (probe) sends `0 → 2, 1 → 1, 2 → 2, 3 → 3`. -/
def probeGame : POGame 4 3 3 where
  P := univ
  T := singleton ⟨3, by omega⟩
  obs := fun x =>
    match x.val with
    | 2 => ⟨1, by omega⟩
    | 3 => ⟨2, by omega⟩
    | _ => ⟨0, by omega⟩
  enabled := fun _ _ => true
  outcomes := fun x act =>
    match act.val, x.val with
    | 0, 0 => singleton ⟨3, by omega⟩
    | 0, 1 => singleton ⟨1, by omega⟩
    | 0, _ => singleton ⟨3, by omega⟩
    | 1, 0 => singleton ⟨0, by omega⟩
    | 1, 1 => singleton ⟨3, by omega⟩
    | 1, 2 => singleton ⟨2, by omega⟩
    | 1, _ => singleton ⟨3, by omega⟩
    | _, 0 => singleton ⟨2, by omega⟩
    | _, 1 => singleton ⟨1, by omega⟩
    | _, 2 => singleton ⟨2, by omega⟩
    | _, _ => singleton ⟨3, by omega⟩
  nonempty_out := fun x act _ => by
    have hAll : ∀ (a : Fin 3) (s : Fin 4), ∃ y : Fin 4,
        (match a.val, s.val with
          | 0, 0 => singleton (⟨3, by omega⟩ : Fin 4)
          | 0, 1 => singleton ⟨1, by omega⟩
          | 0, _ => singleton ⟨3, by omega⟩
          | 1, 0 => singleton ⟨0, by omega⟩
          | 1, 1 => singleton ⟨3, by omega⟩
          | 1, 2 => singleton ⟨2, by omega⟩
          | 1, _ => singleton ⟨3, by omega⟩
          | _, 0 => singleton ⟨2, by omega⟩
          | _, 1 => singleton ⟨1, by omega⟩
          | _, 2 => singleton ⟨2, by omega⟩
          | _, _ => singleton ⟨3, by omega⟩) y = true := by
      intro a s
      rcases a with ⟨av, ha⟩
      rcases s with ⟨sv, hs⟩
      match av, sv with
      | 0, 0 | 0, 2 | 0, 3 | 1, 1 | 1, 3 | 2, 3 => exact ⟨⟨3, by omega⟩, by simp [BitSet.singleton]⟩
      | 0, 1 | 2, 1 => exact ⟨⟨1, by omega⟩, by simp [BitSet.singleton]⟩
      | 1, 0 => exact ⟨⟨0, by omega⟩, by simp [BitSet.singleton]⟩
      | 1, 2 | 2, 0 | 2, 2 => exact ⟨⟨2, by omega⟩, by simp [BitSet.singleton]⟩
      | _ + 3, _ => omega
      | _, _ + 4 => omega
    exact hAll act x

private theorem probe_next_2_0 :
    beliefNext probeGame (fun i : Fin 4 => decide (i.val = 0 ∨ i.val = 1))
      ⟨2, by omega⟩ ⟨0, by omega⟩ = singleton ⟨1, by omega⟩ := by
  funext i
  have h : ∀ j : Fin 4,
      beliefNext probeGame (fun k : Fin 4 => decide (k.val = 0 ∨ k.val = 1))
        ⟨2, by omega⟩ ⟨0, by omega⟩ j = singleton ⟨1, by omega⟩ j := by
    decide
  exact h i

private theorem probe_next_2_1 :
    beliefNext probeGame (fun i : Fin 4 => decide (i.val = 0 ∨ i.val = 1))
      ⟨2, by omega⟩ ⟨1, by omega⟩ = singleton ⟨2, by omega⟩ := by
  funext i
  have h : ∀ j : Fin 4,
      beliefNext probeGame (fun k : Fin 4 => decide (k.val = 0 ∨ k.val = 1))
        ⟨2, by omega⟩ ⟨1, by omega⟩ j = singleton ⟨2, by omega⟩ j := by
    decide
  exact h i

private theorem probe_act1_from_1_goal :
    ∀ (o2 : Fin 3) (y : Fin 4),
      beliefNext probeGame (singleton ⟨1, by omega⟩) ⟨1, by omega⟩ o2 y = true →
      inter probeGame.T probeGame.P y = true := by
  decide

private theorem probe_act0_from_2_goal :
    ∀ (o2 : Fin 3) (y : Fin 4),
      beliefNext probeGame (singleton ⟨2, by omega⟩) ⟨0, by omega⟩ o2 y = true →
      inter probeGame.T probeGame.P y = true := by
  decide

private theorem probe_next_2_ge2_empty :
    ∀ (ov' : Fin 3), ov'.val ≥ 2 → ∀ (y' : Fin 4),
      beliefNext probeGame (fun i : Fin 4 => decide (i.val = 0 ∨ i.val = 1))
        ⟨2, by omega⟩ ov' y' = false := by
  decide

/-- Memoryless deterministic observation-only execution step for `probeGame`. -/
def probeStepDet (x : Fin 4) (act : Fin 3) : Fin 4 :=
  match act.val, x.val with
  | 0, 0 => ⟨3, by omega⟩
  | 0, 1 => ⟨1, by omega⟩
  | 0, _ => ⟨3, by omega⟩
  | 1, 0 => ⟨0, by omega⟩
  | 1, 1 => ⟨3, by omega⟩
  | 1, 2 => ⟨2, by omega⟩
  | 1, _ => ⟨3, by omega⟩
  | _, 0 => ⟨2, by omega⟩
  | _, 1 => ⟨1, by omega⟩
  | _, 2 => ⟨2, by omega⟩
  | _, _ => ⟨3, by omega⟩

def runMemoryless (π : Fin 3 → Fin 3) : Nat → Fin 4 → Fin 4
  | 0, x => x
  | k + 1, x => runMemoryless π k (probeStepDet x (π (probeGame.obs x)))

/-- (`GAP-03` separation) In `probeGame`, belief-space synthesis WINS from initial belief
    `{0, 1}` (probe action `2`, then `0` on obs `1` or `1` on obs `0`), whereas NO memoryless
    observation-only policy `π : Fin 3 → Fin 3` reaches target `3` from both `0` and `1`. -/
theorem f358_probe_then_act_beats_memoryless :
    let initB : BitSet 4 := fun i => decide (i.val = 0 ∨ i.val = 1)
    BeliefStrategy probeGame initB ∧
    ¬ ∃ π : Fin 3 → Fin 3,
      (∃ k, runMemoryless π k ⟨0, by omega⟩ = ⟨3, by omega⟩) ∧
      (∃ k, runMemoryless π k ⟨1, by omega⟩ = ⟨3, by omega⟩) := by
  constructor
  · have hInit : subset (fun i : Fin 4 => decide (i.val = 0 ∨ i.val = 1)) probeGame.P :=
      fun _ _ => rfl
    refine BeliefStrategy.step hInit ⟨2, by omega⟩ (fun _ _ => rfl) ?_
    intro ov hNE
    match hov : ov.val with
    | 0 =>
      -- On obs 0 after probing, belief is exactly `{1}` -> act `1` reaches `{3}`.
      have hov0 : ov = ⟨0, by omega⟩ := Fin.ext hov
      rw [hov0, probe_next_2_0]
      refine BeliefStrategy.step (fun _ _ => rfl) ⟨1, by omega⟩ (fun _ _ => rfl) ?_
      intro ov2 _
      exact BeliefStrategy.goal (probe_act1_from_1_goal ov2)
    | 1 =>
      -- On obs 1 after probing, belief is exactly `{2}` -> act `0` reaches `{3}`.
      have hov1 : ov = ⟨1, by omega⟩ := Fin.ext hov
      rw [hov1, probe_next_2_1]
      refine BeliefStrategy.step (fun _ _ => rfl) ⟨0, by omega⟩ (fun _ _ => rfl) ?_
      intro ov2 _
      exact BeliefStrategy.goal (probe_act0_from_2_goal ov2)
    | _ + 2 =>
      -- Observation 2 is impossible after probe action 2 from `{0, 1}`.
      obtain ⟨y, hy⟩ := hNE
      have := probe_next_2_ge2_empty ov (by omega) y
      rw [this] at hy; cases hy
  · rintro ⟨π, ⟨k0, hk0⟩, ⟨k1, hk1⟩⟩
    have hStay0 : π ⟨0, by omega⟩ = ⟨1, by omega⟩ →
        ∀ k, runMemoryless π k ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      intro hπ k; induction k with
      | zero => rfl
      | succ k ih =>
        simp only [runMemoryless]
        have hobs : probeGame.obs ⟨0, by omega⟩ = ⟨0, by omega⟩ := rfl
        rw [hobs, hπ]
        exact ih
    have hStay1 : (π ⟨0, by omega⟩ = ⟨0, by omega⟩ ∨ π ⟨0, by omega⟩ = ⟨2, by omega⟩) →
        ∀ k, runMemoryless π k ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
      intro hπ k; induction k with
      | zero => rfl
      | succ k ih =>
        simp only [runMemoryless]
        have hobs : probeGame.obs ⟨1, by omega⟩ = ⟨0, by omega⟩ := rfl
        rw [hobs]
        rcases hπ with h0 | h2
        · rw [h0]; exact ih
        · rw [h2]; exact ih
    have hCases : π ⟨0, by omega⟩ = ⟨0, by omega⟩ ∨
                  π ⟨0, by omega⟩ = ⟨1, by omega⟩ ∨
                  π ⟨0, by omega⟩ = ⟨2, by omega⟩ := by
      have := (π ⟨0, by omega⟩).isLt
      rcases hv : (π ⟨0, by omega⟩).val with _ | _ | _ | k
      · exact Or.inl (Fin.ext hv)
      · exact Or.inr (Or.inl (Fin.ext hv))
      · exact Or.inr (Or.inr (Fin.ext hv))
      · omega
    rcases hCases with h0 | h1 | h2
    · have hEq := hStay1 (Or.inl h0) k1
      rw [hEq] at hk1
      have : (1 : Nat) = 3 := congrArg Fin.val hk1
      omega
    · have hEq := hStay0 h1 k0
      rw [hEq] at hk0
      have : (0 : Nat) = 3 := congrArg Fin.val hk0
      omega
    · have hEq := hStay1 (Or.inr h2) k1
      rw [hEq] at hk1
      have : (1 : Nat) = 3 := congrArg Fin.val hk1
      omega

/-- Search downwards for the first winning layer. Extracting from the
entire fixed point could choose a self-loop and never reach the goal. -/
def layer {n a o : Nat} (G : POGame n a o) (k : Nat) : BitSet (2 ^ n) :=
  iterF (closeOp (beliefGoals G) (beliefCpre G)) k empty

def rankedAction {n a o : Nat} (G : POGame n a o) (B : BitSet n) :
    Nat → Option (Fin a × Nat)
  | 0 => none
  | k + 1 =>
    if layer G k (encodeBitSet B) then rankedAction G B k
    else if beliefGoal G B then none
    else (extractBeliefAction G B (layer G k)).map (fun u => (u,k))

/-- Start with fuel 2^n for beliefWinSure. Each possible observation
selects a successor winning with strictly less fuel. -/
theorem rankedAction_progress {n a o : Nat} (G : POGame n a o) (B : BitSet n)
    (fuel : Nat) (hw : layer G fuel (encodeBitSet B) = true) (hnt : beliefGoal G B = false) :
    ∃ u k, rankedAction G B fuel = some (u,k) ∧ k < fuel ∧
      beliefEnabled G B u = true ∧ ∀ obs, beliefNonEmpty (beliefNext G B u obs) = true →
        layer G k (encodeBitSet (beliefNext G B u obs)) = true := by
  induction fuel with
  | zero => contradiction
  | succ j ih =>
    rw [rankedAction]
    cases old : layer G j (encodeBitSet B) with
    | true =>
      obtain ⟨u,k,he,hlt,hs⟩ := ih old
      exact ⟨u,k,he,by omega,hs⟩
    | false =>
      obtain ⟨u,he⟩ := belief_winning_step_has_action G B j hw old hnt
      have ht := List.find?_some he
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
        Bool.or_eq_true, Bool.not_eq_true'] at ht
      refine ⟨u,j,by simp [hnt,layer,he],Nat.lt_succ_self _,ht.1,?_⟩
      intro obs hn
      exact (ht.2 obs).resolve_left (by simp [hn])

/-- Execute the ranked belief policy along an observation stream, stopping once
`beliefGoal G B = true`. Returns `(stepsUsed, finalBelief)`. -/
def execBeliefRun {n a o : Nat} (G : POGame n a o) (obsSeq : Nat → Fin o)
    (fuel t : Nat) (B : BitSet n) : Option (Nat × BitSet n) :=
  if beliefGoal G B then some (0, B)
  else
    match fuel with
    | 0 => none
    | j + 1 =>
      match rankedAction G B (j + 1) with
      | none => none
      | some (u, k) =>
        if hk : k ≤ j then
          let B' := beliefNext G B u (obsSeq t)
          if beliefNonEmpty B' then
            (execBeliefRun G obsSeq k (t + 1) B').map fun (steps, Bf) => (steps + 1, Bf)
          else
            none
        else
          none
termination_by fuel
decreasing_by omega

/-- Helper: strong-induction rollout bound for `execBeliefRun`. -/
private theorem rankedAction_reaches_goal_aux {n a o : Nat} (G : POGame n a o)
    (obsSeq : Nat → Fin o) :
    ∀ (fuel t : Nat) (B : BitSet n),
      layer G fuel (encodeBitSet B) = true →
      (∀ (B' : BitSet n) (u : Fin a) (s : Nat),
        beliefGoal G B' = false →
        beliefEnabled G B' u = true →
        beliefNonEmpty (beliefNext G B' u (obsSeq s)) = true) →
      ∃ steps Bf, execBeliefRun G obsSeq fuel t B = some (steps, Bf) ∧
        steps ≤ fuel ∧ beliefGoal G Bf = true := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro t B hw hcons
    cases hg : beliefGoal G B with
    | true =>
      exact ⟨0, B, by rw [execBeliefRun.eq_def]; simp [hg], Nat.zero_le _, hg⟩
    | false =>
      cases fuel with
      | zero =>
        unfold layer iterF at hw
        simp [BitSet.empty] at hw
      | succ j =>
        obtain ⟨u, k, hact, hlt, hen, hnext⟩ := rankedAction_progress G B (j + 1) hw hg
        have hne := hcons B u t hg hen
        have hlay := hnext (obsSeq t) hne
        have hk : k ≤ j := Nat.lt_succ_iff.mp hlt
        obtain ⟨steps, Bf, hrun, hle, hgoal⟩ := ih k hlt (t + 1) (beliefNext G B u (obsSeq t)) hlay hcons
        refine ⟨steps + 1, Bf, ?_, by omega, hgoal⟩
        rw [execBeliefRun.eq_def]
        simp [hg, hact, hk, hne, hrun]

/-- Any belief in `layer G fuel` reaches a goal belief within at most `fuel` steps
under every consistent adversarial observation stream. -/
theorem rankedAction_reaches_goal {n a o : Nat} (G : POGame n a o)
    (fuel : Nat) (obsSeq : Nat → Fin o) (t : Nat) (B : BitSet n)
    (hw : layer G fuel (encodeBitSet B) = true)
    (hcons : ∀ (B' : BitSet n) (u : Fin a) (s : Nat),
      beliefGoal G B' = false →
      beliefEnabled G B' u = true →
      beliefNonEmpty (beliefNext G B' u (obsSeq s)) = true) :
    ∃ steps Bf, execBeliefRun G obsSeq fuel t B = some (steps, Bf) ∧
      steps ≤ fuel ∧ beliefGoal G Bf = true :=
  rankedAction_reaches_goal_aux G obsSeq fuel t B hw hcons

/-- Any belief in `beliefWinSure G` reaches a goal belief within at most `2^n` steps
under every consistent adversarial observation stream. -/
theorem beliefWinSure_ranked_reaches_goal {n a o : Nat} (G : POGame n a o)
    (obsSeq : Nat → Fin o) (B : BitSet n)
    (hw : beliefWinSure G (encodeBitSet B) = true)
    (hcons : ∀ (B' : BitSet n) (u : Fin a) (s : Nat),
      beliefGoal G B' = false →
      beliefEnabled G B' u = true →
      beliefNonEmpty (beliefNext G B' u (obsSeq s)) = true) :
    ∃ steps Bf, execBeliefRun G obsSeq (2 ^ n) 0 B = some (steps, Bf) ∧
      steps ≤ 2 ^ n ∧ beliefGoal G Bf = true :=
  rankedAction_reaches_goal G (2 ^ n) obsSeq 0 B hw hcons

/-- Concrete executable rollout witness on `probeGame`: from initial belief `{0, 1}`,
`rankedAction` picks action `0` (rank `2`), which reaches goal belief `{3}` in `1` step on
observation `2` (`obsDirect`) and in `2` steps on observation `0` followed by `2` (`obsTwoStep`). -/
theorem probeGame_ranked_rollout :
    let initB : BitSet 4 := fun i => decide (i.val = 0 ∨ i.val = 1)
    let obsDirect : Nat → Fin 3 := fun _ => ⟨2, by omega⟩
    let obsTwoStep : Nat → Fin 3 := fun t => if t = 0 then ⟨0, by omega⟩ else ⟨2, by omega⟩
    rankedAction probeGame initB 16 = some (⟨0, by omega⟩, 2) ∧
    execBeliefRun probeGame obsDirect 16 0 initB = some (1, singleton ⟨3, by omega⟩) ∧
    execBeliefRun probeGame obsTwoStep 16 0 initB = some (2, singleton ⟨3, by omega⟩) := by
  dsimp only
  let initB : BitSet 4 := fun i => decide (i.val = 0 ∨ i.val = 1)
  have hact0 : rankedAction probeGame initB 16 = some (⟨0, by omega⟩, 2) := by decide
  have hact1 : rankedAction probeGame (singleton ⟨1, by omega⟩) 2 = some (⟨1, by omega⟩, 1) := by
    decide
  have hgoal0 : beliefGoal probeGame initB = false := by decide
  have hgoal1 : beliefGoal probeGame (singleton ⟨1, by omega⟩) = false := by decide
  have hgoal3 : beliefGoal probeGame (singleton ⟨3, by omega⟩) = true := by decide
  have hnext_0_2 : beliefNext probeGame initB ⟨0, by omega⟩ ⟨2, by omega⟩ =
      singleton ⟨3, by omega⟩ := by
    funext i
    have h : ∀ j : Fin 4, beliefNext probeGame initB ⟨0, by omega⟩ ⟨2, by omega⟩ j =
        singleton ⟨3, by omega⟩ j := by decide
    exact h i
  have hnext_0_0 : beliefNext probeGame initB ⟨0, by omega⟩ ⟨0, by omega⟩ =
      singleton ⟨1, by omega⟩ := by
    funext i
    have h : ∀ j : Fin 4, beliefNext probeGame initB ⟨0, by omega⟩ ⟨0, by omega⟩ j =
        singleton ⟨1, by omega⟩ j := by decide
    exact h i
  have hnext_1_2 : beliefNext probeGame (singleton ⟨1, by omega⟩) ⟨1, by omega⟩ ⟨2, by omega⟩ =
      singleton ⟨3, by omega⟩ := by
    funext i
    have h : ∀ j : Fin 4,
        beliefNext probeGame (singleton ⟨1, by omega⟩) ⟨1, by omega⟩ ⟨2, by omega⟩ j =
          singleton ⟨3, by omega⟩ j := by decide
    exact h i
  have hne1 : beliefNonEmpty (singleton (⟨1, by omega⟩ : Fin 4)) = true := by decide
  have hne3 : beliefNonEmpty (singleton (⟨3, by omega⟩ : Fin 4)) = true := by decide
  refine ⟨hact0, ?_, ?_⟩
  · rw [execBeliefRun.eq_def]
    simp only [show (fun i : Fin 4 => decide (i.val = 0 ∨ i.val = 1)) = initB from rfl,
      show (15 + 1 : Nat) = 16 from rfl,
      hgoal0, Bool.false_eq_true, ↓reduceIte, hact0, hnext_0_2, hne3]
    have hk : (2 : Nat) ≤ 15 := by omega
    simp only [hk, ↓reduceDIte]
    rw [execBeliefRun.eq_def]
    simp only [hgoal3, ↓reduceIte, Option.map_some]
  · rw [execBeliefRun.eq_def]
    simp only [show (fun i : Fin 4 => decide (i.val = 0 ∨ i.val = 1)) = initB from rfl,
      show (15 + 1 : Nat) = 16 from rfl,
      hgoal0, Bool.false_eq_true, ↓reduceIte, hact0, hnext_0_0, hne1]
    have hk : (2 : Nat) ≤ 15 := by omega
    simp only [hk, ↓reduceDIte]
    rw [execBeliefRun.eq_def]
    simp only [show (1 + 1 : Nat) = 2 from rfl,
      show (0 + 1 : Nat) = 1 from rfl,
      hgoal1, Bool.false_eq_true, ↓reduceIte, hact1]
    simp only [show ¬((1 : Nat) = 0) by omega, ↓reduceIte, hnext_1_2, hne3]
    have hk1 : (1 : Nat) ≤ 1 := by omega
    simp only [hk1, ↓reduceDIte]
    rw [execBeliefRun.eq_def]
    simp only [hgoal3, ↓reduceIte, Option.map_some]

end AnomalonV000.BeliefSynthesis
