import Mathlib

/-!
# Success with probability one when the state is hidden (target 038)

A strategy is a deterministic function of the history of actions and observations. The probability of
reaching `T` is the limit of finite sums over state sequences.

Where each target is settled:
1. `almostSureWin_congr`: almost sure success depends only on which probabilities are zero. A fixed
   strategy with finite memory has the same property (`SameZeros.machine_wins_iff`), a fixed strategy
   with infinite memory does not (`fixed_strategy_depends_on_probabilities`).
2. `almostSureWin_iff`, `almostSureWin_iff_fixedPoint`, `mem_winSets_iff`.
3. False: `possible_set_not_enough`. Enough: `memory_enough`, `trackMachine_memory`,
   `leastMemory_spec`. True when observations tell all states apart:
   `distinct_observations_possibleSetBased`.
4. `memory_lower_bound`, `memoryFamily_leastMemory`.
5. `latch_reachProb`, `latch_limitSure_not_almostSure`, `latch_smallest`.
Converse: no, `limitSure_depends_on_probabilities`, with the threshold `sig_limitSure_iff`.
Countermodels: `retry_almostSure_not_sure`, `latch_limitSure_not_almostSure`, `each_wins_no_common`.
Degenerate cases: section 11.
Generalization: `safeAlmostSureWin_iff`, `safeAlmostSureWin_congr`, `avoids_until_target_iff`.
Computation: `decideSafeAlmostSure_some`, `decideSafeAlmostSure_none`, `decideAlmostSure_isSome_iff`.
-/

open Finset Filter Topology

namespace UnseenState

universe u v w x

variable {St : Type u} {Act : Type v} {Obs : Type w}

/-! ## 1. Definitions -/

/-- Finite states, rational transition probabilities, one observation for each state, and a set `T`
of target states that is never left. -/
structure POMDP (St : Type u) (Act : Type v) (Obs : Type w) [Fintype St] where
  obs : St → Obs
  δ : St → Act → St → ℚ
  δ_nonneg : ∀ s a t, 0 ≤ δ s a t
  δ_sum : ∀ s a, ∑ t, δ s a t = 1
  T : Finset St
  T_stays : ∀ s ∈ T, ∀ a t, 0 < δ s a t → t ∈ T

/-- A history: the first observation, then the list of (action, next observation), newest first. -/
abbrev Hist (Act : Type v) (Obs : Type w) := Obs × List (Act × Obs)

/-- The history after one more action and observation. -/
def Hist.snoc (h : Hist Act Obs) (a : Act) (o : Obs) : Hist Act Obs := (h.1, (a, o) :: h.2)

/-- A strategy reads the history. It has no access to the state. -/
abbrev Strategy (Act : Type v) (Obs : Type w) := Hist Act Obs → Act

section Defs
variable [Fintype St]

/-- The history before the first action. -/
def POMDP.start (M : POMDP St Act Obs) (s₀ : St) : Hist Act Obs := (M.obs s₀, [])

/-- Probability that the next states are exactly the list, from state `s` with history `h`. -/
def pathProb (M : POMDP St Act Obs) (σ : Strategy Act Obs) : Hist Act Obs → St → List St → ℚ
  | _, _, [] => 1
  | h, s, t :: l => M.δ s (σ h) t * pathProb M σ (h.snoc (σ h) (M.obs t)) t l

/-- Probability of visiting `T` within `n` steps: the sum over all state sequences of length `n`
that visit `T`. -/
def reachFrom [DecidableEq St] (M : POMDP St Act Obs) (σ : Strategy Act Obs)
    (h : Hist Act Obs) (s : St) (n : ℕ) : ℚ :=
  ∑ w : Fin n → St, if s ∈ M.T ∨ ∃ i, w i ∈ M.T then pathProb M σ h s (List.ofFn w) else 0

/-- Probability of visiting `T` within `n` steps from the initial state. -/
def reachWithin [DecidableEq St] (M : POMDP St Act Obs) (σ : Strategy Act Obs) (s₀ : St) (n : ℕ) :
    ℚ := reachFrom M σ (M.start s₀) s₀ n

/-- Probability of ever visiting `T`: the supremum, which is also the limit, of the finite sums. -/
noncomputable def reachProb [DecidableEq St] (M : POMDP St Act Obs) (σ : Strategy Act Obs)
    (h : Hist Act Obs) (s : St) : ℝ := ⨆ n, (reachFrom M σ h s n : ℝ)

/-- The history after `n` steps of the state sequence `ω`. -/
def histAlong (M : POMDP St Act Obs) (σ : Strategy Act Obs) (h : Hist Act Obs) (ω : ℕ → St) :
    ℕ → Hist Act Obs
  | 0 => h
  | n + 1 => (histAlong M σ h ω n).snoc (σ (histAlong M σ h ω n)) (M.obs (ω (n + 1)))

/-- An infinite play from `s` with history `h`: every step has positive probability. -/
def IsPlay (M : POMDP St Act Obs) (σ : Strategy Act Obs) (h : Hist Act Obs) (s : St)
    (ω : ℕ → St) : Prop :=
  ω 0 = s ∧ ∀ n, 0 < M.δ (ω n) (σ (histAlong M σ h ω n)) (ω (n + 1))

/-- `σ` wins surely from `s₀`: every play visits `T`. -/
def WinsSurely (M : POMDP St Act Obs) (σ : Strategy Act Obs) (s₀ : St) : Prop :=
  ∀ ω, IsPlay M σ (M.start s₀) s₀ ω → ∃ n, ω n ∈ M.T

/-- `σ` wins almost surely from `s₀`: `T` is visited with probability one. -/
def WinsAlmostSurely [DecidableEq St] (M : POMDP St Act Obs) (σ : Strategy Act Obs) (s₀ : St) :
    Prop := reachProb M σ (M.start s₀) s₀ = 1

/-- No play from `s₀` ever visits a state in `Bad`. -/
def AvoidsSurely (M : POMDP St Act Obs) (σ : Strategy Act Obs) (Bad : Finset St) (s₀ : St) :
    Prop := ∀ ω, IsPlay M σ (M.start s₀) s₀ ω → ∀ n, ω n ∉ Bad

def SureWin (M : POMDP St Act Obs) (s₀ : St) : Prop := ∃ σ, WinsSurely M σ s₀

def AlmostSureWin [DecidableEq St] (M : POMDP St Act Obs) (s₀ : St) : Prop :=
  ∃ σ, WinsAlmostSurely M σ s₀

def LimitSureWin [DecidableEq St] (M : POMDP St Act Obs) (s₀ : St) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ σ, 1 - ε ≤ reachProb M σ (M.start s₀) s₀

/-- One strategy that avoids `Bad` on every play and visits `T` with probability one. -/
def SafeAlmostSureWin [DecidableEq St] (M : POMDP St Act Obs) (Bad : Finset St) (s₀ : St) : Prop :=
  ∃ σ, AvoidsSurely M σ Bad s₀ ∧ WinsAlmostSurely M σ s₀

end Defs

/-! ## 2. Probabilities of finite plays -/

section Basic
variable [Fintype St]

theorem pathProb_nonneg (M : POMDP St Act Obs) (σ : Strategy Act Obs) (l : List St) :
    ∀ h s, 0 ≤ pathProb M σ h s l := by
  induction l with
  | nil => intro h s; simp [pathProb]
  | cons t l ih => intro h s; exact mul_nonneg (M.δ_nonneg _ _ _) (ih _ _)

theorem sum_cons (n : ℕ) (f : (Fin (n + 1) → St) → ℚ) :
    ∑ w, f w = ∑ t, ∑ w : Fin n → St, f (Fin.cons t w) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => St)).sum_comp, Fintype.sum_prod_type]
  rfl

/-- The finite plays of each length carry total probability one. -/
theorem sum_pathProb (M : POMDP St Act Obs) (σ : Strategy Act Obs) (n : ℕ) :
    ∀ h s, ∑ w : Fin n → St, pathProb M σ h s (List.ofFn w) = 1 := by
  induction n with
  | zero => intro h s; simp [pathProb]
  | succ n ih =>
    intro h s
    rw [sum_cons]
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, pathProb, ← mul_sum, ih, mul_one]
    exact M.δ_sum _ _

theorem exists_succ (M : POMDP St Act Obs) (s : St) (a : Act) : ∃ t, 0 < M.δ s a t := by
  by_contra hc
  push Not at hc
  have := M.δ_sum s a
  rw [sum_eq_zero fun t _ => le_antisymm (hc t) (M.δ_nonneg s a t)] at this
  exact zero_ne_one this

variable [DecidableEq St]

theorem reachFrom_of_mem (M : POMDP St Act Obs) (σ : Strategy Act Obs) (h : Hist Act Obs)
    {s : St} (hs : s ∈ M.T) (n : ℕ) : reachFrom M σ h s n = 1 := by
  simp only [reachFrom, hs, true_or, ite_true, sum_pathProb]

theorem reachFrom_zero (M : POMDP St Act Obs) (σ : Strategy Act Obs) (h : Hist Act Obs)
    {s : St} (hs : s ∉ M.T) : reachFrom M σ h s 0 = 0 := by
  simp [reachFrom, hs]

/-- One step of the recursion for the finite sums. -/
theorem reachFrom_succ (M : POMDP St Act Obs) (σ : Strategy Act Obs) (h : Hist Act Obs)
    {s : St} (hs : s ∉ M.T) (n : ℕ) :
    reachFrom M σ h s (n + 1) =
      ∑ t, M.δ s (σ h) t * reachFrom M σ (h.snoc (σ h) (M.obs t)) t n := by
  unfold reachFrom
  rw [sum_cons]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  simp only [hs, false_or, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, pathProb, Fin.exists_fin_succ,
    mul_ite, mul_zero]

theorem reachFrom_nonneg (M : POMDP St Act Obs) (σ : Strategy Act Obs) (h : Hist Act Obs)
    (s : St) (n : ℕ) : 0 ≤ reachFrom M σ h s n :=
  sum_nonneg fun w _ => by split_ifs; exacts [pathProb_nonneg _ _ _ _ _, le_rfl]

theorem reachFrom_le_one (M : POMDP St Act Obs) (σ : Strategy Act Obs) (h : Hist Act Obs)
    (s : St) (n : ℕ) : reachFrom M σ h s n ≤ 1 := by
  rw [← sum_pathProb M σ n h s]
  exact sum_le_sum fun w _ => by split_ifs; exacts [le_rfl, pathProb_nonneg _ _ _ _ _]

theorem reachFrom_le_succ (M : POMDP St Act Obs) (σ : Strategy Act Obs) (n : ℕ) :
    ∀ h s, reachFrom M σ h s n ≤ reachFrom M σ h s (n + 1) := by
  induction n with
  | zero =>
    intro h s
    by_cases hs : s ∈ M.T
    · simp [reachFrom_of_mem, hs]
    · rw [reachFrom_zero M σ h hs]; exact reachFrom_nonneg _ _ _ _ _
  | succ n ih =>
    intro h s
    by_cases hs : s ∈ M.T
    · simp [reachFrom_of_mem, hs]
    · rw [reachFrom_succ M σ h hs, reachFrom_succ M σ h hs]
      exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (ih _ _) (M.δ_nonneg _ _ _)

theorem reachFrom_mono (M : POMDP St Act Obs) (σ : Strategy Act Obs) (h : Hist Act Obs) (s : St) :
    Monotone (reachFrom M σ h s) := monotone_nat_of_le_succ fun n => reachFrom_le_succ M σ n h s

theorem reachWithin_mono (M : POMDP St Act Obs) (σ : Strategy Act Obs) (s₀ : St) :
    Monotone (reachWithin M σ s₀) := reachFrom_mono _ _ _ _

theorem reachWithin_le_one (M : POMDP St Act Obs) (σ : Strategy Act Obs) (s₀ : St) (n : ℕ) :
    reachWithin M σ s₀ n ≤ 1 := reachFrom_le_one _ _ _ _ _

theorem reachFrom_bdd (M : POMDP St Act Obs) (σ : Strategy Act Obs) (h : Hist Act Obs) (s : St) :
    BddAbove (Set.range fun n => (reachFrom M σ h s n : ℝ)) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; show (reachFrom M σ h s n : ℝ) ≤ 1; exact_mod_cast reachFrom_le_one M σ h s n⟩

theorem reachFrom_le_reachProb (M : POMDP St Act Obs) (σ : Strategy Act Obs) (h : Hist Act Obs)
    (s : St) (n : ℕ) : (reachFrom M σ h s n : ℝ) ≤ reachProb M σ h s :=
  le_ciSup (reachFrom_bdd M σ h s) n

theorem reachProb_le (M : POMDP St Act Obs) (σ : Strategy Act Obs) (h : Hist Act Obs)
    (s : St) {c : ℝ} (hc : ∀ n, (reachFrom M σ h s n : ℝ) ≤ c) : reachProb M σ h s ≤ c :=
  ciSup_le hc

theorem reachProb_le_one (M : POMDP St Act Obs) (σ : Strategy Act Obs) (h : Hist Act Obs)
    (s : St) : reachProb M σ h s ≤ 1 :=
  reachProb_le M σ h s fun n => by exact_mod_cast reachFrom_le_one M σ h s n

/-- The supremum is the limit of the finite sums. -/
theorem tendsto_reachProb (M : POMDP St Act Obs) (σ : Strategy Act Obs) (h : Hist Act Obs)
    (s : St) : Tendsto (fun n => (reachFrom M σ h s n : ℝ)) atTop (𝓝 (reachProb M σ h s)) :=
  tendsto_atTop_ciSup (fun _ _ hab => by exact_mod_cast reachFrom_mono M σ h s hab)
    (reachFrom_bdd M σ h s)

/-- Probability one, stated with finite sums and rational numbers only. -/
theorem reachProb_eq_one_iff (M : POMDP St Act Obs) (σ : Strategy Act Obs) (h : Hist Act Obs)
    (s : St) : reachProb M σ h s = 1 ↔ ∀ ε : ℚ, 0 < ε → ∃ n, 1 - ε < reachFrom M σ h s n := by
  constructor
  · intro h1 ε hε
    have hlt : ((1 - ε : ℚ) : ℝ) < reachProb M σ h s := by
      rw [h1]; push_cast; have : (0 : ℝ) < ε := by exact_mod_cast hε
      linarith
    obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup hlt
    exact ⟨n, by exact_mod_cast hn⟩
  · intro H
    refine le_antisymm (reachProb_le_one _ _ _ _) (le_of_forall_lt fun c hc => ?_)
    obtain ⟨q, hcq, hq⟩ := exists_rat_btwn hc
    obtain ⟨n, hn⟩ := H (1 - q) (by have : q < 1 := by exact_mod_cast hq
                                    linarith)
    refine hcq.trans (lt_of_lt_of_le ?_ (reachFrom_le_reachProb M σ h s n))
    exact_mod_cast (by linarith : q < reachFrom M σ h s n)

/-- Success up to every error, stated with finite sums and rational numbers only. -/
theorem limitSureWin_iff (M : POMDP St Act Obs) (s₀ : St) :
    LimitSureWin M s₀ ↔ ∀ ε : ℚ, 0 < ε → ∃ σ n, 1 - ε < reachWithin M σ s₀ n := by
  constructor
  · intro H ε hε
    have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
    obtain ⟨σ, hσ⟩ := H (ε / 2) (by linarith)
    have hlt : ((1 - ε : ℚ) : ℝ) < reachProb M σ (M.start s₀) s₀ := by push_cast; linarith
    obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup hlt
    exact ⟨σ, n, by exact_mod_cast hn⟩
  · intro H ε hε
    obtain ⟨q, hq0, hq⟩ := exists_rat_btwn hε
    obtain ⟨σ, n, hn⟩ := H q (by exact_mod_cast hq0)
    refine ⟨σ, le_trans ?_ (reachFrom_le_reachProb M σ _ s₀ n)⟩
    have : ((1 - q : ℚ) : ℝ) < reachFrom M σ (M.start s₀) s₀ n := by exact_mod_cast hn
    push_cast at this; linarith

/-- Probability one passes to every state that can come next. -/
theorem reachProb_step (M : POMDP St Act Obs) (σ : Strategy Act Obs) (h : Hist Act Obs)
    {s t : St} (h1 : reachProb M σ h s = 1) (ht : 0 < M.δ s (σ h) t) :
    reachProb M σ (h.snoc (σ h) (M.obs t)) t = 1 := by
  by_cases hs : s ∈ M.T
  · refine le_antisymm (reachProb_le_one _ _ _ _) ?_
    have := reachFrom_le_reachProb M σ (h.snoc (σ h) (M.obs t)) t 0
    rwa [reachFrom_of_mem M σ _ (M.T_stays s hs _ t ht), Rat.cast_one] at this
  rw [reachProb_eq_one_iff] at h1 ⊢
  intro ε hε
  obtain ⟨n, hn⟩ := h1 (M.δ s (σ h) t * ε) (mul_pos ht hε)
  refine ⟨n, ?_⟩
  have hn' := hn.trans_le (reachFrom_le_succ M σ n h s)
  rw [reachFrom_succ M σ h hs, ← M.δ_sum s (σ h)] at hn'
  have key : ∑ x, M.δ s (σ h) x * (1 - reachFrom M σ (h.snoc (σ h) (M.obs x)) x n)
      < M.δ s (σ h) t * ε := by
    simp only [mul_sub, mul_one, sum_sub_distrib]; linarith
  have hle := single_le_sum (f := fun x => M.δ s (σ h) x *
      (1 - reachFrom M σ (h.snoc (σ h) (M.obs x)) x n))
      (fun x _ => mul_nonneg (M.δ_nonneg _ _ _) (by linarith [reachFrom_le_one M σ (h.snoc (σ h) (M.obs x)) x n]))
      (mem_univ t)
  have := lt_of_mul_lt_mul_left (hle.trans_lt key) ht.le
  linarith

/-- If a set of configurations outside `T` is never left, `T` is not visited from it. -/
theorem reachFrom_eq_zero (M : POMDP St Act Obs) (σ : Strategy Act Obs)
    (Z : Hist Act Obs → St → Prop) (hT : ∀ h s, Z h s → s ∉ M.T)
    (hZ : ∀ h s, Z h s → ∀ t, 0 < M.δ s (σ h) t → Z (h.snoc (σ h) (M.obs t)) t) (n : ℕ) :
    ∀ h s, Z h s → reachFrom M σ h s n = 0 := by
  induction n with
  | zero => intro h s hz; exact reachFrom_zero _ _ _ (hT h s hz)
  | succ n ih =>
    intro h s hz
    rw [reachFrom_succ M σ h (hT h s hz)]
    refine sum_eq_zero fun t _ => ?_
    rcases (M.δ_nonneg s (σ h) t).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
    · rw [ih _ _ (hZ h s hz t h0), mul_zero]

theorem reachProb_eq_zero (M : POMDP St Act Obs) (σ : Strategy Act Obs)
    (Z : Hist Act Obs → St → Prop) (hT : ∀ h s, Z h s → s ∉ M.T)
    (hZ : ∀ h s, Z h s → ∀ t, 0 < M.δ s (σ h) t → Z (h.snoc (σ h) (M.obs t)) t)
    {h : Hist Act Obs} {s : St} (hz : Z h s) : reachProb M σ h s = 0 := by
  simp [reachProb, reachFrom_eq_zero M σ Z hT hZ _ h s hz]

/-- A bound that no action raises on average bounds every strategy, even one that reads the state. -/
theorem reachFrom_le_of_superharmonic (M : POMDP St Act Obs) (σ : Strategy Act Obs) (f : St → ℚ)
    (h0 : ∀ s, 0 ≤ f s) (h1 : ∀ s ∈ M.T, 1 ≤ f s)
    (hf : ∀ s ∉ M.T, ∀ a, ∑ t, M.δ s a t * f t ≤ f s) (n : ℕ) :
    ∀ h s, reachFrom M σ h s n ≤ f s := by
  induction n with
  | zero =>
    intro h s
    by_cases hs : s ∈ M.T
    · rw [reachFrom_of_mem M σ h hs]; exact h1 s hs
    · rw [reachFrom_zero M σ h hs]; exact h0 s
  | succ n ih =>
    intro h s
    by_cases hs : s ∈ M.T
    · rw [reachFrom_of_mem M σ h hs]; exact h1 s hs
    · rw [reachFrom_succ M σ h hs]
      exact (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (ih _ _) (M.δ_nonneg _ _ _)).trans
        (hf s hs _)

end Basic

/-! ## 3. Plays, and what sure success means for probabilities -/

section Plays
variable [Fintype St]

theorem histAlong_shift (M : POMDP St Act Obs) (σ : Strategy Act Obs) (h : Hist Act Obs)
    (ω : ℕ → St) (n : ℕ) :
    histAlong M σ (h.snoc (σ h) (M.obs (ω 1))) (fun k => ω (k + 1)) n = histAlong M σ h ω (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [histAlong, ih]; rfl

theorem IsPlay.tail {M : POMDP St Act Obs} {σ : Strategy Act Obs} {h : Hist Act Obs} {s : St}
    {ω : ℕ → St} (hω : IsPlay M σ h s ω) :
    0 < M.δ s (σ h) (ω 1) ∧
      IsPlay M σ (h.snoc (σ h) (M.obs (ω 1))) (ω 1) (fun k => ω (k + 1)) := by
  refine ⟨by simpa [histAlong, hω.1] using hω.2 0, rfl, fun n => ?_⟩
  rw [histAlong_shift]; exact hω.2 (n + 1)

theorem IsPlay.cons {M : POMDP St Act Obs} {σ : Strategy Act Obs} {h : Hist Act Obs} {s t : St}
    {ω : ℕ → St} (ht : 0 < M.δ s (σ h) t) (hω : IsPlay M σ (h.snoc (σ h) (M.obs t)) t ω) :
    IsPlay M σ h s (fun k => Nat.casesOn k s ω) := by
  refine ⟨rfl, fun n => ?_⟩
  cases n with
  | zero => simpa [histAlong, hω.1] using ht
  | succ n =>
    have := histAlong_shift M σ h (fun k => Nat.casesOn k s ω : ℕ → St) n
    change histAlong M σ (h.snoc (σ h) (M.obs (ω 0))) ω n = _ at this
    rw [hω.1] at this
    rw [← this]; exact hω.2 n

/-- Classical dependent choice: if a property of configurations always passes to some next state,
a play keeps it forever. -/
theorem exists_play_of_invariant (M : POMDP St Act Obs) (σ : Strategy Act Obs)
    (Z : Hist Act Obs → St → Prop)
    (hZ : ∀ h s, Z h s → ∃ t, 0 < M.δ s (σ h) t ∧ Z (h.snoc (σ h) (M.obs t)) t)
    {h : Hist Act Obs} {s : St} (hz : Z h s) :
    ∃ ω, IsPlay M σ h s ω ∧ ∀ n, Z (histAlong M σ h ω n) (ω n) := by
  classical
  choose f hf using hZ
  let step : {p : Hist Act Obs × St // Z p.1 p.2} → {p : Hist Act Obs × St // Z p.1 p.2} :=
    fun p => ⟨(p.1.1.snoc (σ p.1.1) (M.obs (f _ _ p.2)), f _ _ p.2), (hf _ _ p.2).2⟩
  let run : ℕ → {p : Hist Act Obs × St // Z p.1 p.2} := fun n => step^[n] ⟨(h, s), hz⟩
  have hrun : ∀ n, run (n + 1) = step (run n) := fun n => Function.iterate_succ_apply' _ _ _
  have hist : ∀ n, histAlong M σ h (fun k => (run k).1.2) n = (run n).1.1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [histAlong, ih, hrun]
  refine ⟨fun n => (run n).1.2, ⟨rfl, fun n => ?_⟩, fun n => ?_⟩
  · rw [hist]
    change 0 < M.δ (run n).1.2 _ (run (n + 1)).1.2
    rw [hrun]; exact (hf _ _ (run n).2).1
  · rw [hist]; exact (run n).2

theorem exists_play (M : POMDP St Act Obs) (σ : Strategy Act Obs) (h : Hist Act Obs) (s : St) :
    ∃ ω, IsPlay M σ h s ω := by
  obtain ⟨ω, hω, -⟩ := exists_play_of_invariant M σ (fun _ _ => True)
    (fun h s _ => (exists_succ M s (σ h)).imp fun _ ht => ⟨ht, trivial⟩) (h := h) (s := s) trivial
  exact ⟨ω, hω⟩

variable [DecidableEq St]

theorem hits_of_reachFrom_eq_one (M : POMDP St Act Obs) (σ : Strategy Act Obs) (n : ℕ) :
    ∀ h s, reachFrom M σ h s n = 1 → ∀ ω, IsPlay M σ h s ω → ∃ k ≤ n, ω k ∈ M.T := by
  induction n with
  | zero =>
    intro h s h1 ω hω
    refine ⟨0, le_rfl, ?_⟩
    rw [hω.1]
    by_contra hs
    rw [reachFrom_zero M σ h hs] at h1; exact zero_ne_one h1
  | succ n ih =>
    intro h s h1 ω hω
    by_cases hs : s ∈ M.T
    · exact ⟨0, Nat.zero_le _, by rwa [hω.1]⟩
    obtain ⟨hpos, htail⟩ := hω.tail
    rw [reachFrom_succ M σ h hs] at h1
    have key : ∑ x, M.δ s (σ h) x * (1 - reachFrom M σ (h.snoc (σ h) (M.obs x)) x n) = 0 := by
      simp only [mul_sub, mul_one, sum_sub_distrib, h1, M.δ_sum, sub_self]
    have h0 := (sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (M.δ_nonneg _ _ _)
      (by linarith [reachFrom_le_one M σ (h.snoc (σ h) (M.obs x)) x n])).1 key (ω 1) (mem_univ _)
    have h2 := (mul_eq_zero.1 h0).resolve_left hpos.ne'
    obtain ⟨k, hk, hkT⟩ := ih _ _ (by linarith) _ htail
    exact ⟨k + 1, by omega, hkT⟩

/-- Every play visits `T` exactly when `T` is visited with probability one within a fixed number of
steps. The forward direction uses finite branching and dependent choice. -/
theorem all_plays_hit_iff (M : POMDP St Act Obs) (σ : Strategy Act Obs) (h : Hist Act Obs)
    (s : St) : (∀ ω, IsPlay M σ h s ω → ∃ n, ω n ∈ M.T) ↔ ∃ n, reachFrom M σ h s n = 1 := by
  constructor
  · intro H
    by_contra hc
    obtain ⟨ω, hω, hZ⟩ := exists_play_of_invariant M σ (fun h s => ¬ ∃ n, reachFrom M σ h s n = 1)
      (by
        intro h s hz
        by_contra hno
        push Not at hno
        have hs : s ∉ M.T := fun hs => hz ⟨0, reachFrom_of_mem _ _ _ hs 0⟩
        have : ∀ t, ∃ n, 0 < M.δ s (σ h) t → reachFrom M σ (h.snoc (σ h) (M.obs t)) t n = 1 := by
          intro t
          by_cases ht : 0 < M.δ s (σ h) t
          · obtain ⟨n, hn⟩ := hno t ht; exact ⟨n, fun _ => hn⟩
          · exact ⟨0, fun h => absurd h ht⟩
        choose N hN using this
        refine hz ⟨univ.sup N + 1, ?_⟩
        rw [reachFrom_succ M σ h hs, ← M.δ_sum s (σ h)]
        refine sum_congr rfl fun t _ => ?_
        rcases (M.δ_nonneg s (σ h) t).eq_or_lt with h0 | h0
        · rw [← h0, zero_mul]
        · rw [le_antisymm (reachFrom_le_one _ _ _ _ _)
            ((hN t h0).symm.le.trans (reachFrom_mono M σ _ t (le_sup (mem_univ t)))), mul_one])
      hc
    obtain ⟨n, hn⟩ := H ω hω
    exact hZ n ⟨0, reachFrom_of_mem _ _ _ hn 0⟩
  · rintro ⟨n, hn⟩ ω hω
    obtain ⟨k, -, hk⟩ := hits_of_reachFrom_eq_one M σ n h s hn ω hω
    exact ⟨k, hk⟩

theorem sureWin_iff_bounded (M : POMDP St Act Obs) (s₀ : St) :
    SureWin M s₀ ↔ ∃ σ n, reachWithin M σ s₀ n = 1 :=
  exists_congr fun σ => all_plays_hit_iff M σ _ s₀

theorem WinsSurely.almostSurely {M : POMDP St Act Obs} {σ : Strategy Act Obs} {s₀ : St}
    (H : WinsSurely M σ s₀) : WinsAlmostSurely M σ s₀ := by
  obtain ⟨n, hn⟩ := (all_plays_hit_iff M σ _ s₀).1 H
  refine le_antisymm (reachProb_le_one _ _ _ _) ?_
  have := reachFrom_le_reachProb M σ (M.start s₀) s₀ n
  rwa [hn, Rat.cast_one] at this

theorem SureWin.almostSure {M : POMDP St Act Obs} {s₀ : St} (H : SureWin M s₀) :
    AlmostSureWin M s₀ := H.imp fun _ => WinsSurely.almostSurely

theorem AlmostSureWin.limitSure {M : POMDP St Act Obs} {s₀ : St} (H : AlmostSureWin M s₀) :
    LimitSureWin M s₀ := fun ε hε => H.imp fun σ hσ => by rw [hσ]; linarith

end Plays

/-! ## 4. Strategies with finite memory -/

/-- A memory machine: its state is set by the first observation and updated by each later one. -/
structure Machine (Q : Type x) (Act : Type v) (Obs : Type w) where
  init : Obs → Q
  act : Q → Act
  upd : Q → Obs → Q

section Machines
variable {Q : Type x}

/-- Memory state after a history. -/
def Machine.run (m : Machine Q Act Obs) (h : Hist Act Obs) : Q :=
  h.2.foldr (fun p q => m.upd q p.2) (m.init h.1)

/-- The strategy that a memory machine plays. -/
def Machine.strategy (m : Machine Q Act Obs) : Strategy Act Obs := fun h => m.act (m.run h)

theorem Machine.run_snoc (m : Machine Q Act Obs) (h : Hist Act Obs) (a : Act) (o : Obs) :
    m.run (h.snoc a o) = m.upd (m.run h) o := rfl

variable [Fintype St]

/-- Pairs of memory state and state that positive-probability steps reach from `(q₀, s₀)`. -/
inductive Machine.Reaches (m : Machine Q Act Obs) (M : POMDP St Act Obs) (q₀ : Q) (s₀ : St) :
    Q → St → Prop
  | refl : m.Reaches M q₀ s₀ q₀ s₀
  | step {q s t} : m.Reaches M q₀ s₀ q s → 0 < M.δ s (m.act q) t →
      m.Reaches M q₀ s₀ (m.upd q (M.obs t)) t

/-- Some positive-probability path of the machine leads from `(q, s)` into `T`. -/
inductive Machine.CanHit (m : Machine Q Act Obs) (M : POMDP St Act Obs) : Q → St → Prop
  | target {q s} : s ∈ M.T → m.CanHit M q s
  | step {q s t} : 0 < M.δ s (m.act q) t → m.CanHit M (m.upd q (M.obs t)) t → m.CanHit M q s

variable [DecidableEq St]

/-- If every configuration of an invariant set visits `T` within `N` steps with probability at
least `p > 0`, then `T` is visited with probability one. -/
theorem reachProb_eq_one_of_uniform (M : POMDP St Act Obs) (σ : Strategy Act Obs)
    (Inv : Hist Act Obs → St → Prop)
    (hInv : ∀ h s, Inv h s → s ∉ M.T → ∀ t, 0 < M.δ s (σ h) t → Inv (h.snoc (σ h) (M.obs t)) t)
    (N : ℕ) (p : ℚ) (hp : 0 < p) (hN : ∀ h s, Inv h s → p ≤ reachFrom M σ h s N)
    {h : Hist Act Obs} {s : St} (hs : Inv h s) : reachProb M σ h s = 1 := by
  have hp1 : p ≤ 1 := (hN h s hs).trans (reachFrom_le_one _ _ _ _ _)
  have comp : ∀ (m : ℕ) (c : ℚ), 0 ≤ c → (∀ h s, Inv h s → 1 - reachFrom M σ h s m ≤ c) →
      ∀ n h s, Inv h s → 1 - reachFrom M σ h s (n + m) ≤ c * (1 - reachFrom M σ h s n) := by
    intro m c hc H n
    induction n with
    | zero =>
      intro h s hs
      by_cases hT : s ∈ M.T
      · simp [reachFrom_of_mem, hT]
      · rw [reachFrom_zero M σ h hT, Nat.zero_add, sub_zero, mul_one]; exact H h s hs
    | succ n ih =>
      intro h s hs
      by_cases hT : s ∈ M.T
      · simp [reachFrom_of_mem, hT]
      · rw [Nat.succ_add, reachFrom_succ M σ h hT, reachFrom_succ M σ h hT, ← M.δ_sum s (σ h),
          ← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
        refine sum_le_sum fun t _ => ?_
        rcases (M.δ_nonneg s (σ h) t).eq_or_lt with h0 | h0
        · simp [← h0]
        · have := mul_le_mul_of_nonneg_left (ih _ _ (hInv h s hs hT t h0)) h0.le
          linarith
  have pow : ∀ k h s, Inv h s → 1 - reachFrom M σ h s (k * N) ≤ (1 - p) ^ k := by
    intro k
    induction k with
    | zero => intro h s _; simp [reachFrom_nonneg]
    | succ k ih =>
      intro h s hs
      rw [Nat.succ_mul, Nat.add_comm, pow_succ]
      refine (comp (k * N) ((1 - p) ^ k) (pow_nonneg (by linarith) _) ih N h s hs).trans ?_
      exact mul_le_mul_of_nonneg_left (by linarith [hN h s hs]) (pow_nonneg (by linarith) _)
  rw [reachProb_eq_one_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by linarith : 1 - p < 1)
  exact ⟨k * N, by linarith [pow k h s hs]⟩

theorem Machine.canHit_bound {m : Machine Q Act Obs} {M : POMDP St Act Obs} {q : Q} {s : St}
    (H : m.CanHit M q s) :
    ∃ (n : ℕ) (p : ℚ), 0 < p ∧ ∀ h, m.run h = q → p ≤ reachFrom M m.strategy h s n := by
  induction H with
  | target hs => exact ⟨0, 1, one_pos, fun h _ => (reachFrom_of_mem _ _ _ hs 0).ge⟩
  | @step q s t ht _ ih =>
    by_cases hs : s ∈ M.T
    · exact ⟨0, 1, one_pos, fun h _ => (reachFrom_of_mem _ _ _ hs 0).ge⟩
    obtain ⟨n, p, hp, H⟩ := ih
    refine ⟨n + 1, M.δ s (m.act q) t * p, mul_pos ht hp, fun h hq => ?_⟩
    have ha : m.strategy h = m.act q := by rw [Machine.strategy, hq]
    rw [reachFrom_succ M _ h hs, ha]
    refine (mul_le_mul_of_nonneg_left (H (h.snoc (m.act q) (M.obs t)) (by rw [Machine.run_snoc, hq])) ht.le).trans ?_
    exact single_le_sum (f := fun x => M.δ s (m.act q) x *
      reachFrom M m.strategy (h.snoc (m.act q) (M.obs x)) x n)
      (fun x _ => mul_nonneg (M.δ_nonneg _ _ _) (reachFrom_nonneg _ _ _ _ _)) (mem_univ t)

theorem Machine.canHit_of_reachProb {m : Machine Q Act Obs} {M : POMDP St Act Obs}
    {h : Hist Act Obs} {s : St} (H : reachProb M m.strategy h s = 1) : m.CanHit M (m.run h) s := by
  by_contra hc
  have := reachProb_eq_zero M m.strategy (fun h s => ¬ m.CanHit M (m.run h) s)
    (fun h s hz hT => hz (.target hT)) (fun h s hz t ht hz' => hz (.step ht hz')) hc
  rw [H] at this; exact one_ne_zero this

/-- Finite memory version: an invariant set of configurations, each of which can hit `T`. -/
theorem Machine.reachProb_eq_one [Finite Q] (m : Machine Q Act Obs) (M : POMDP St Act Obs)
    (Inv : Q → St → Prop)
    (hInv : ∀ q s, Inv q s → s ∉ M.T → ∀ t, 0 < M.δ s (m.act q) t → Inv (m.upd q (M.obs t)) t)
    (hHit : ∀ q s, Inv q s → m.CanHit M q s)
    {h : Hist Act Obs} {s : St} (hs : Inv (m.run h) s) : reachProb M m.strategy h s = 1 := by
  classical
  have := Fintype.ofFinite Q
  have : ∀ c : Q × St, ∃ np : ℕ × ℚ, 0 < np.2 ∧
      (Inv c.1 c.2 → ∀ h, m.run h = c.1 → np.2 ≤ reachFrom M m.strategy h c.2 np.1) := by
    intro c
    by_cases hc : Inv c.1 c.2
    · obtain ⟨n, p, hp, H⟩ := Machine.canHit_bound (hHit _ _ hc); exact ⟨(n, p), hp, fun _ => H⟩
    · exact ⟨(0, 1), one_pos, fun h => absurd h hc⟩
  choose np hnp using this
  obtain ⟨c, -, hc⟩ := exists_min_image univ (fun c => (np c).2) ⟨(m.run h, s), mem_univ _⟩
  refine reachProb_eq_one_of_uniform M m.strategy (fun h s => Inv (m.run h) s)
    (fun h s hi hT t ht => hInv _ _ hi hT t ht) (univ.sup fun c => (np c).1) (np c).2 (hnp c).1
    (fun h s hi => ?_) hs
  exact (hc (m.run h, s) (mem_univ _)).trans (((hnp (m.run h, s)).2 hi h rfl).trans
    (reachFrom_mono _ _ _ _ (le_sup (f := fun c => (np c).1) (mem_univ (m.run h, s)))))

/-- With finite memory, probability one is a statement about paths: every configuration that can be
reached can reach `T`. -/
theorem Machine.winsAlmostSurely_iff [Finite Q] (m : Machine Q Act Obs) (M : POMDP St Act Obs)
    (s₀ : St) : WinsAlmostSurely M m.strategy s₀ ↔
      ∀ q s, m.Reaches M (m.init (M.obs s₀)) s₀ q s → m.CanHit M q s := by
  constructor
  · intro H q s hr
    have : ∃ h, m.run h = q ∧ reachProb M m.strategy h s = 1 := by
      induction hr with
      | refl => exact ⟨M.start s₀, rfl, H⟩
      | step _ ht ih =>
        obtain ⟨h, rfl, h1⟩ := ih
        exact ⟨h.snoc _ (M.obs _), rfl, reachProb_step M m.strategy h h1 ht⟩
    obtain ⟨h, rfl, h1⟩ := this
    exact Machine.canHit_of_reachProb h1
  · intro H
    exact Machine.reachProb_eq_one m M (m.Reaches M (m.init (M.obs s₀)) s₀)
      (fun q s hr _ t ht => .step hr ht) H (h := M.start s₀) .refl

/-- `A` and `B` have the same observations, the same target set and the same zero probabilities. -/
def SameZeros (M M' : POMDP St Act Obs) : Prop :=
  M.obs = M'.obs ∧ M.T = M'.T ∧ ∀ s a t, M.δ s a t = 0 ↔ M'.δ s a t = 0

omit [DecidableEq St] in
theorem SameZeros.pos_iff {M M' : POMDP St Act Obs} (H : SameZeros M M') (s : St) (a : Act)
    (t : St) : 0 < M.δ s a t ↔ 0 < M'.δ s a t := by
  rw [(M.δ_nonneg s a t).lt_iff_ne', (M'.δ_nonneg s a t).lt_iff_ne']
  exact not_congr (H.2.2 s a t)

omit [DecidableEq St] in
theorem SameZeros.symm {M M' : POMDP St Act Obs} (H : SameZeros M M') : SameZeros M' M :=
  ⟨H.1.symm, H.2.1.symm, fun s a t => (H.2.2 s a t).symm⟩

theorem SameZeros.machine_wins {M M' : POMDP St Act Obs} (H : SameZeros M M') [Finite Q]
    (m : Machine Q Act Obs) (s₀ : St) (hw : WinsAlmostSurely M m.strategy s₀) :
    WinsAlmostSurely M' m.strategy s₀ := by
  rw [Machine.winsAlmostSurely_iff] at hw ⊢
  have hr : ∀ q s, m.Reaches M' (m.init (M'.obs s₀)) s₀ q s →
      m.Reaches M (m.init (M.obs s₀)) s₀ q s := by
    intro q s h
    induction h with
    | refl => rw [← H.1]; exact .refl
    | step _ ht ih => rw [← H.1]; exact .step ih ((H.pos_iff _ _ _).2 ht)
  intro q s h
  have := hw q s (hr q s h)
  clear h
  induction this with
  | target hs => exact .target (H.2.1 ▸ hs)
  | step ht _ ih => exact .step ((H.pos_iff _ _ _).1 ht) (by rw [← H.1]; exact ih)

/-- For a fixed strategy with finite memory, probability one depends only on which probabilities are
zero. `fixed_strategy_depends_on_probabilities` shows that this fails with infinite memory. -/
theorem SameZeros.machine_wins_iff {M M' : POMDP St Act Obs} (H : SameZeros M M') [Finite Q]
    (m : Machine Q Act Obs) (s₀ : St) :
    WinsAlmostSurely M m.strategy s₀ ↔ WinsAlmostSurely M' m.strategy s₀ :=
  ⟨H.machine_wins m s₀, H.symm.machine_wins m s₀⟩

end Machines

/-! ## 5. The finite system on sets of possible states -/

/-- What is left of a model when the probabilities are forgotten: only which ones are positive. -/
structure Arena (St : Type u) (Act : Type v) (Obs : Type w) where
  obs : St → Obs
  succ : St → Act → Finset St
  T : Finset St

/-- The states with positive probability after action `a` in state `s`. -/
def support [Fintype St] (M : POMDP St Act Obs) (s : St) (a : Act) : Finset St :=
  univ.filter fun t => 0 < M.δ s a t

def POMDP.arena [Fintype St] (M : POMDP St Act Obs) : Arena St Act Obs := ⟨M.obs, support M, M.T⟩

theorem mem_support [Fintype St] {M : POMDP St Act Obs} {s : St} {a : Act} {t : St} :
    t ∈ M.arena.succ s a ↔ 0 < M.δ s a t := by simp [POMDP.arena, support]

theorem SameZeros.arena_eq [Fintype St] {M M' : POMDP St Act Obs} (H : SameZeros M M') :
    M.arena = M'.arena := by
  have : support M = support M' := by
    funext s a; ext t; simpa [support] using H.pos_iff s a t
  simp only [POMDP.arena, H.1, H.2.1, this]

/-- Apply `f` at most `k` times, and stop as soon as nothing changes. -/
def iter {α : Type*} [DecidableEq α] (f : α → α) : ℕ → α → α
  | 0, x => x
  | k + 1, x => if f x = x then x else iter f k (f x)

theorem iter_eq_iterate {α : Type*} [DecidableEq α] (f : α → α) (k : ℕ) :
    ∀ x, iter f k x = f^[k] x := by
  induction k with
  | zero => intro x; rfl
  | succ k ih =>
    intro x
    rw [iter]
    split_ifs with h
    · exact (Function.iterate_fixed h _).symm
    · rw [ih]; rfl

theorem iterate_grow_fixed {α : Type*} [Fintype α] [DecidableEq α] (f : Finset α → Finset α)
    (hf : ∀ x, x ⊆ f x) (x : Finset α) :
    f (f^[Fintype.card α] x) = f^[Fintype.card α] x := by
  have H : ∀ k, f (f^[k] x) = f^[k] x ∨ k ≤ (f^[k] x).card := by
    intro k
    induction k with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h
      · left; rw [h, h]
      · by_cases he : f (f^[k] x) = f^[k] x
        · left; rw [he, he]
        · right
          exact h.trans_lt (card_lt_card ((hf _).ssubset_of_ne (Ne.symm he)))
  rcases H (Fintype.card α) with h | h
  · exact h
  · have : f^[Fintype.card α] x = univ := eq_univ_of_card _ (le_antisymm (card_le_univ _) h)
    exact subset_antisymm (by rw [this]; exact subset_univ _) (hf _)

theorem iterate_shrink_fixed {α : Type*} [Fintype α] [DecidableEq α] (f : Finset α → Finset α)
    (hf : ∀ x, f x ⊆ x) (x : Finset α) :
    f (f^[Fintype.card α] x) = f^[Fintype.card α] x := by
  have H : ∀ k, f (f^[k] x) = f^[k] x ∨ (f^[k] x).card + k ≤ Fintype.card α := by
    intro k
    induction k with
    | zero => exact Or.inr (card_le_univ _)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h
      · left; rw [h, h]
      · by_cases he : f (f^[k] x) = f^[k] x
        · left; rw [he, he]
        · right
          have := card_lt_card ((hf (f^[k] x)).ssubset_of_ne he)
          omega
  rcases H (Fintype.card α) with h | h
  · exact h
  · have : f^[Fintype.card α] x = ∅ := card_eq_zero.1 (by omega)
    exact subset_antisymm (hf _) (by rw [this]; exact empty_subset _)

section System
variable [Fintype St] [DecidableEq St] [DecidableEq Obs] [Fintype Act]

/-- The set of possible states after action `a` and observation `o`, from the set `B`. -/
def post (A : Arena St Act Obs) (B : Finset St) (a : Act) (o : Obs) : Finset St :=
  (B.biUnion fun s => A.succ s a).filter fun t => A.obs t = o

omit [Fintype St] [Fintype Act] in
theorem mem_post {A : Arena St Act Obs} {B : Finset St} {a : Act} {o : Obs} {t : St} :
    t ∈ post A B a o ↔ (∃ s ∈ B, t ∈ A.succ s a) ∧ A.obs t = o := by simp [post]

/-- Action `a` keeps the set of possible states inside the family `X`, whatever is observed. -/
def Allowed (A : Arena St Act Obs) (X : Finset (Finset St)) (B : Finset St) (a : Act) : Prop :=
  ∀ s ∈ B, ∀ t ∈ A.succ s a, post A B a (A.obs t) ∈ X

instance (A : Arena St Act Obs) (X : Finset (Finset St)) (B : Finset St) (a : Act) :
    Decidable (Allowed A X B a) := by unfold Allowed; infer_instance

/-- One backward step: add the pairs `(B, s)` from which an allowed action can move the state to a
pair already present. -/
def growStep (A : Arena St Act Obs) (X : Finset (Finset St)) (R : Finset (Finset St × St)) :
    Finset (Finset St × St) :=
  R ∪ (X.biUnion fun B => (B.filter fun s => ∃ a, Allowed A X B a ∧
    ∃ t ∈ A.succ s a, (post A B a (A.obs t), t) ∈ R).image fun s => (B, s))

/-- The pairs `(B, s)` with `s` in `T`. -/
def base (A : Arena St Act Obs) (X : Finset (Finset St)) : Finset (Finset St × St) :=
  X.biUnion fun B => (B.filter fun s => s ∈ A.T).image fun s => (B, s)

/-- The pairs from which at most `n` allowed steps can lead into `T`. -/
def layer (A : Arena St Act Obs) (X : Finset (Finset St)) (n : ℕ) : Finset (Finset St × St) :=
  iter (growStep A X) n (base A X)

/-- A bound on the number of layers. -/
def depth (St : Type u) [Fintype St] : ℕ := Fintype.card (Finset St × St)

/-- The operator on families of sets of possible states: keep `B` if some action is allowed and
each state in `B` can be led into `T` by allowed actions. -/
def refineStep (A : Arena St Act Obs) (X : Finset (Finset St)) : Finset (Finset St) :=
  let R := layer A X (depth St)
  X.filter fun B => (∃ a, Allowed A X B a) ∧ ∀ s ∈ B, (B, s) ∈ R

/-- The families start from the sets without a forbidden state. -/
def safeSets (Bad : Finset St) : Finset (Finset St) := univ.filter fun B => Disjoint B Bad

/-- The winning family: iterate `refineStep` from all sets that avoid `Bad`. -/
def winSets (A : Arena St Act Obs) (Bad : Finset St) : Finset (Finset St) :=
  iter (refineStep A) (Fintype.card (Finset St)) (safeSets Bad)

omit [Fintype St] [Fintype Act] [DecidableEq Obs] in
theorem mem_base {A : Arena St Act Obs} {X : Finset (Finset St)} {B : Finset St} {s : St} :
    (B, s) ∈ base A X ↔ B ∈ X ∧ s ∈ B ∧ s ∈ A.T := by
  simp only [base, mem_biUnion, mem_image, mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨_, h, _, ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨h, h1, h2⟩
  · rintro ⟨h, h1, h2⟩; exact ⟨B, h, s, ⟨h1, h2⟩, rfl, rfl⟩

theorem mem_growStep {A : Arena St Act Obs} {X : Finset (Finset St)} {R : Finset (Finset St × St)}
    {B : Finset St} {s : St} :
    (B, s) ∈ growStep A X R ↔ (B, s) ∈ R ∨ (B ∈ X ∧ s ∈ B ∧ ∃ a, Allowed A X B a ∧
      ∃ t ∈ A.succ s a, (post A B a (A.obs t), t) ∈ R) := by
  simp only [growStep, mem_union, mem_biUnion, mem_image, mem_filter, Prod.mk.injEq]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨_, h, _, ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨h, h1, h2⟩
  · rintro ⟨h, h1, h2⟩; exact ⟨B, h, s, ⟨h1, h2⟩, rfl, rfl⟩

theorem layer_zero (A : Arena St Act Obs) (X : Finset (Finset St)) : layer A X 0 = base A X := rfl

theorem layer_succ (A : Arena St Act Obs) (X : Finset (Finset St)) (n : ℕ) :
    layer A X (n + 1) = growStep A X (layer A X n) := by
  simp only [layer, iter_eq_iterate, Function.iterate_succ_apply']

theorem layer_mono (A : Arena St Act Obs) (X : Finset (Finset St)) : Monotone (layer A X) :=
  monotone_nat_of_le_succ fun n => by rw [layer_succ]; exact subset_union_left

theorem layer_subset_depth (A : Arena St Act Obs) (X : Finset (Finset St)) (n : ℕ) :
    layer A X n ⊆ layer A X (depth St) := by
  rcases le_total n (depth St) with h | h
  · exact layer_mono A X h
  · have fixed : growStep A X (layer A X (depth St)) = layer A X (depth St) := by
      simp only [layer, iter_eq_iterate]
      exact iterate_grow_fixed _ (fun _ => subset_union_left) _
    induction n, h using Nat.le_induction with
    | base => exact subset_rfl
    | succ n _ ih =>
      rw [layer_succ]
      rintro ⟨B, s⟩ hp
      rw [← fixed]
      rw [mem_growStep] at hp ⊢
      refine hp.imp (fun h => ih h) ?_
      rintro ⟨h1, h2, a, ha, t, ht, hR⟩
      exact ⟨h1, h2, a, ha, t, ht, ih hR⟩

theorem mem_refineStep {A : Arena St Act Obs} {X : Finset (Finset St)} {B : Finset St} :
    B ∈ refineStep A X ↔
      B ∈ X ∧ (∃ a, Allowed A X B a) ∧ ∀ s ∈ B, ∃ n, (B, s) ∈ layer A X n := by
  simp only [refineStep, mem_filter]
  exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun s _ =>
    ⟨fun h => ⟨_, h⟩, fun ⟨n, h⟩ => layer_subset_depth A X n h⟩

theorem refineStep_subset (A : Arena St Act Obs) (X : Finset (Finset St)) :
    refineStep A X ⊆ X := filter_subset _ _

omit [Fintype St] [Fintype Act] in
theorem Allowed.mono {A : Arena St Act Obs} {X Y : Finset (Finset St)} (h : X ⊆ Y) {B : Finset St}
    {a : Act} (ha : Allowed A X B a) : Allowed A Y B a := fun s hs t ht => h (ha s hs t ht)

theorem layer_mono_family {A : Arena St Act Obs} {X Y : Finset (Finset St)} (h : X ⊆ Y) (n : ℕ) :
    layer A X n ⊆ layer A Y n := by
  induction n with
  | zero =>
    rintro ⟨B, s⟩ hp
    rw [layer_zero, mem_base] at hp ⊢; exact ⟨h hp.1, hp.2⟩
  | succ n ih =>
    rintro ⟨B, s⟩ hp
    rw [layer_succ, mem_growStep] at hp ⊢
    refine hp.imp (fun h => ih h) ?_
    rintro ⟨h1, h2, a, ha, t, ht, hR⟩
    exact ⟨h h1, h2, a, ha.mono h, t, ht, ih hR⟩

theorem refineStep_mono (A : Arena St Act Obs) : Monotone (refineStep A) := by
  intro X Y h B hB
  rw [mem_refineStep] at hB ⊢
  exact ⟨h hB.1, hB.2.1.imp fun _ => Allowed.mono h,
    fun s hs => (hB.2.2 s hs).imp fun n hn => layer_mono_family h n hn⟩

/-- `winSets` is a fixed point of the operator. -/
theorem winSets_fixed (A : Arena St Act Obs) (Bad : Finset St) :
    refineStep A (winSets A Bad) = winSets A Bad := by
  simp only [winSets, iter_eq_iterate]
  exact iterate_shrink_fixed _ (refineStep_subset A) _

theorem winSets_subset (A : Arena St Act Obs) (Bad : Finset St) : winSets A Bad ⊆ safeSets Bad := by
  simp only [winSets, iter_eq_iterate]
  generalize Fintype.card (Finset St) = k
  induction k with
  | zero => exact subset_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact (refineStep_subset A _).trans ih

/-- `winSets` contains every family of sets that avoid `Bad` and that the operator keeps. Hence it
is the greatest fixed point. -/
theorem winSets_greatest (A : Arena St Act Obs) (Bad : Finset St) {X : Finset (Finset St)}
    (h0 : X ⊆ safeSets Bad) (hX : X ⊆ refineStep A X) : X ⊆ winSets A Bad := by
  simp only [winSets, iter_eq_iterate]
  generalize Fintype.card (Finset St) = k
  induction k with
  | zero => exact h0
  | succ k ih => rw [Function.iterate_succ_apply']; exact hX.trans (refineStep_mono A ih)

/-! ## 6. Completeness: a winning strategy puts the set of possible states in the family -/

/-- A common strategy wins from every state of `B`, all with the same history `h`. -/
def CommonWin (M : POMDP St Act Obs) (Bad : Finset St) (σ : Strategy Act Obs) (h : Hist Act Obs)
    (B : Finset St) : Prop :=
  ∀ s ∈ B, (∀ ω, IsPlay M σ h s ω → ∀ n, ω n ∉ Bad) ∧ reachProb M σ h s = 1

omit [Fintype Act] in
theorem CommonWin.post {M : POMDP St Act Obs} {Bad : Finset St} {σ : Strategy Act Obs}
    {h : Hist Act Obs} {B : Finset St} (H : CommonWin M Bad σ h B) (o : Obs) :
    CommonWin M Bad σ (h.snoc (σ h) o) (post M.arena B (σ h) o) := by
  intro t ht
  obtain ⟨⟨s, hs, hst⟩, rfl⟩ := mem_post.1 ht
  rw [mem_support] at hst
  exact ⟨fun ω hω n => (H s hs).1 _ (IsPlay.cons hst hω) (n + 1),
    reachProb_step M σ h (H s hs).2 hst⟩

theorem layer_of_reachFrom {M : POMDP St Act Obs} {Bad : Finset St} {σ : Strategy Act Obs}
    {X : Finset (Finset St)} (hX : ∀ h B, CommonWin M Bad σ h B → B ∈ X) (n : ℕ) :
    ∀ h B s, CommonWin M Bad σ h B → s ∈ B → 0 < reachFrom M σ h s n →
      (B, s) ∈ layer M.arena X n := by
  induction n with
  | zero =>
    intro h B s H hs hpos
    rw [layer_zero, mem_base]
    refine ⟨hX h B H, hs, ?_⟩
    by_contra hT
    rw [reachFrom_zero M σ h hT] at hpos; exact lt_irrefl _ hpos
  | succ n ih =>
    intro h B s H hs hpos
    by_cases hT : s ∈ M.T
    · exact layer_mono _ _ (Nat.zero_le _) (by rw [layer_zero, mem_base]; exact ⟨hX h B H, hs, hT⟩)
    rw [reachFrom_succ M σ h hT] at hpos
    obtain ⟨t, -, ht⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ : St => (0 : ℚ)) (by simpa using hpos)
    have h1 : 0 < M.δ s (σ h) t := pos_of_mul_pos_left ht (reachFrom_nonneg _ _ _ _ _)
    have h2 := pos_of_mul_pos_right ht (M.δ_nonneg _ _ _)
    rw [layer_succ, mem_growStep]
    refine Or.inr ⟨hX h B H, hs, σ h, fun _ _ _ _ => hX _ _ (H.post _), t, mem_support.2 h1, ?_⟩
    exact ih _ _ t (H.post _) (mem_post.2 ⟨⟨s, hs, mem_support.2 h1⟩, rfl⟩) h2

/-- Completeness of the system. -/
theorem mem_winSets_of_commonWin {M : POMDP St Act Obs} {Bad : Finset St} {σ : Strategy Act Obs}
    {h : Hist Act Obs} {B : Finset St} (H : CommonWin M Bad σ h B) : B ∈ winSets M.arena Bad := by
  have key : ∀ k h B, CommonWin M Bad σ h B → B ∈ (refineStep M.arena)^[k] (safeSets Bad) := by
    intro k
    induction k with
    | zero =>
      intro h B H
      simp only [Function.iterate_zero, id, safeSets, mem_filter, mem_univ, true_and,
        disjoint_left]
      intro s hs
      obtain ⟨ω, hω⟩ := exists_play M σ h s
      have := (H s hs).1 ω hω 0
      rwa [hω.1] at this
    | succ k ih =>
      intro h B H
      rw [Function.iterate_succ_apply', mem_refineStep]
      refine ⟨ih h B H, ⟨σ h, fun _ _ _ _ => ih _ _ (H.post _)⟩, fun s hs => ?_⟩
      obtain ⟨n, hn⟩ := (reachProb_eq_one_iff M σ h s).1 (H s hs).2 1 one_pos
      exact ⟨n, layer_of_reachFrom ih n h B s H hs (by linarith)⟩
  simp only [winSets, iter_eq_iterate]
  exact key _ h B H

end System

/-! ## 7. Soundness: a strategy with finite memory

The memory is the set `B` of possible states together with a subset `C` of tracked states. Each
tracked state follows one path into `T`; the action serves the tracked state that is closest to
`T`. A tracked state is dropped when it arrives or when the observation contradicts its path, and
when no tracked state is left, all possible states outside `T` are tracked again. -/

/-- Memory: a set of possible states and a subset of it. -/
abbrev Mem (St : Type u) := {p : Finset St × Finset St // p.2 ⊆ p.1}

/-- There are `3 ^ n` memory states over `n` states. -/
theorem card_mem (St : Type u) [Fintype St] [DecidableEq St] :
    Fintype.card (Mem St) = 3 ^ Fintype.card St := by
  let e : Mem St ≃ Σ B : Finset St, {C // C ∈ B.powerset} :=
    { toFun := fun q => ⟨q.1.1, q.1.2, mem_powerset.2 q.2⟩
      invFun := fun p => ⟨(p.1, p.2.1), mem_powerset.1 p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have := Finset.sum_pow_mul_eq_add_pow 2 1 (univ : Finset St)
  simp only [one_pow, mul_one, powerset_univ] at this
  simp only [Fintype.card_coe, card_powerset]
  exact this

theorem find_spec {α : Type*} {p : α → Prop} [DecidablePred p] {l : List α} {a : α}
    (h : l.find? (fun x => decide (p x)) = some a) : p a := by simpa using List.find?_some h

section Synthesis
variable [Fintype St] [DecidableEq St] [DecidableEq Obs] [Fintype Act]

/-- Least number of allowed steps from the pair `p` into `T`. -/
def rank (A : Arena St Act Obs) (X : Finset (Finset St)) (p : Finset St × St) : ℕ :=
  ((List.range (depth St + 1)).find? fun n => p ∈ layer A X n).getD 0

variable (A : Arena St Act Obs) (X : Finset (Finset St)) (acts : List Act) (sts : List St) (d : Act)

/-- An allowed action and a next state of smaller rank. -/
def progress (B : Finset St) (s : St) : Act × St :=
  ((acts.product sts).find? fun p => Allowed A X B p.1 ∧ p.2 ∈ A.succ s p.1 ∧
    (post A B p.1 (A.obs p.2), p.2) ∈ layer A X (rank A X (B, s) - 1)).getD (d, s)

/-- The tracked state of least rank. -/
def active (B C : Finset St) : Option St :=
  sts.find? fun m => m ∈ C ∧ ∀ s ∈ C, rank A X (B, m) ≤ rank A X (B, s)

/-- The action for the memory state `(B, C)`. -/
def chooseAct (B C : Finset St) : Act :=
  match active A X sts B C with
  | some m => (progress A X acts sts d B m).1
  | none => (acts.find? fun a => Allowed A X B a).getD d

/-- The next state on the path of the tracked state `s`. -/
def move (B C : Finset St) (s : St) : St :=
  if active A X sts B C = some s then (progress A X acts sts d B s).2
  else (sts.find? fun t => t ∈ A.succ s (chooseAct A X acts sts d B C)).getD s

/-- The tracked states after the observation `o`, before a restart. -/
def nextTracked (B C : Finset St) (o : Obs) : Finset St :=
  (post A B (chooseAct A X acts sts d B C) o).filter fun t =>
    t ∉ A.T ∧ ∃ s ∈ C, move A X acts sts d B C s = t

/-- The machine that starts with the set `B₀` of possible states. -/
def trackMachine (B₀ : Finset St) : Machine (Mem St) Act Obs where
  init := fun _ => ⟨(B₀, B₀ \ A.T), sdiff_subset⟩
  act := fun q => chooseAct A X acts sts d q.1.1 q.1.2
  upd := fun q o =>
    let B' := post A q.1.1 (chooseAct A X acts sts d q.1.1 q.1.2) o
    if nextTracked A X acts sts d q.1.1 q.1.2 o = ∅ then ⟨(B', B' \ A.T), sdiff_subset⟩
    else ⟨(B', nextTracked A X acts sts d q.1.1 q.1.2 o), filter_subset _ _⟩

variable {A X acts sts d}

theorem rank_spec {p : Finset St × St} (h : ∃ n, p ∈ layer A X n) :
    p ∈ layer A X (rank A X p) ∧ rank A X p ≤ depth St ∧ ∀ m < rank A X p, p ∉ layer A X m := by
  obtain ⟨n, hn⟩ := h
  have hd := layer_subset_depth A X n hn
  have hs : ((List.range (depth St + 1)).find? fun n => p ∈ layer A X n).isSome := by
    rw [List.find?_isSome]
    exact ⟨depth St, List.mem_range.2 (Nat.lt_succ_self _), by simpa using hd⟩
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hs
  have hrank : rank A X p = r := by rw [rank, hr]; rfl
  rw [List.find?_range_eq_some] at hr
  obtain ⟨h1, h2, h3⟩ := hr
  rw [hrank]
  exact ⟨by simpa using h1, by have := List.mem_range.1 h2; omega,
    fun m hm => by simpa using h3 m hm⟩

theorem progress_spec (hacts : ∀ a, a ∈ acts) (hsts : ∀ s, s ∈ sts) {B : Finset St} {s : St}
    (h : ∃ n, (B, s) ∈ layer A X n) (hT : s ∉ A.T) :
    Allowed A X B (progress A X acts sts d B s).1 ∧
    (progress A X acts sts d B s).2 ∈ A.succ s (progress A X acts sts d B s).1 ∧
    rank A X (post A B (progress A X acts sts d B s).1 (A.obs (progress A X acts sts d B s).2),
      (progress A X acts sts d B s).2) < rank A X (B, s) := by
  obtain ⟨h1, -, h3⟩ := rank_spec h
  obtain ⟨r, hr⟩ : ∃ r, rank A X (B, s) = r + 1 := by
    rcases Nat.eq_zero_or_pos (rank A X (B, s)) with h0 | h0
    · rw [h0, layer_zero, mem_base] at h1; exact absurd h1.2.2 hT
    · exact ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
  have hex : ((acts.product sts).find? fun p => Allowed A X B p.1 ∧ p.2 ∈ A.succ s p.1 ∧
      (post A B p.1 (A.obs p.2), p.2) ∈ layer A X (rank A X (B, s) - 1)).isSome := by
    rw [hr, layer_succ, mem_growStep] at h1
    rcases h1 with h1 | ⟨-, -, a, ha, t, ht, hR⟩
    · exact absurd h1 (h3 r (by omega))
    rw [List.find?_isSome]
    refine ⟨(a, t), List.mem_product.2 ⟨hacts a, hsts t⟩, ?_⟩
    simp only [hr, Nat.add_sub_cancel]
    exact decide_eq_true ⟨ha, ht, hR⟩
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hex
  have hpr : progress A X acts sts d B s = p := by rw [progress, hp]; rfl
  have hq := find_spec hp
  rw [hpr]
  refine ⟨hq.1, hq.2.1, ?_⟩
  by_contra hlt
  have := (rank_spec ⟨_, hq.2.2⟩).2.2 (rank A X (B, s) - 1) (by omega)
  exact this hq.2.2

theorem active_spec {B C : Finset St} {m : St} (h : active A X sts B C = some m) :
    m ∈ C ∧ ∀ s ∈ C, rank A X (B, m) ≤ rank A X (B, s) :=
  find_spec (p := fun m => m ∈ C ∧ ∀ s ∈ C, rank A X (B, m) ≤ rank A X (B, s)) h

theorem active_exists (hsts : ∀ s, s ∈ sts) (B : Finset St) {C : Finset St} (hC : C.Nonempty) :
    ∃ m, active A X sts B C = some m := by
  obtain ⟨m, hm, hmin⟩ := exists_min_image C (fun s => rank A X (B, s)) hC
  exact Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨m, hsts m, decide_eq_true ⟨hm, hmin⟩⟩)

/-- The memory states and states that occur: `B` is in the family, it contains the state, no tracked
state is in `T`, and some state is tracked unless `B` lies in `T`. -/
def Good (A : Arena St Act Obs) (X : Finset (Finset St)) (q : Mem St) (t : St) : Prop :=
  q.1.1 ∈ X ∧ t ∈ q.1.1 ∧ (∀ s ∈ q.1.2, s ∉ A.T) ∧ (q.1.2 = ∅ → ∀ s ∈ q.1.1, s ∈ A.T)

theorem chooseAct_allowed (hX : refineStep A X = X) (hacts : ∀ a, a ∈ acts) (hsts : ∀ s, s ∈ sts)
    {q : Mem St} {t : St} (hq : Good A X q t) :
    Allowed A X q.1.1 (chooseAct A X acts sts d q.1.1 q.1.2) := by
  have hB := hq.1
  rw [← hX, mem_refineStep] at hB
  unfold chooseAct
  cases hm : active A X sts q.1.1 q.1.2 with
  | some m =>
    have hmC := (active_spec hm).1
    exact (progress_spec hacts hsts (hB.2.2 m (q.2 hmC)) (hq.2.2.1 m hmC)).1
  | none =>
    obtain ⟨a, ha⟩ := hB.2.1
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1
      (List.find?_isSome.2 ⟨a, hacts a, decide_eq_true ha⟩ :
        (acts.find? fun a => Allowed A X q.1.1 a).isSome)
    simp only [hb, Option.getD_some]
    exact find_spec hb

theorem move_mem (hX : refineStep A X = X) (hacts : ∀ a, a ∈ acts) (hsts : ∀ s, s ∈ sts)
    (hne : ∀ s a, (A.succ s a).Nonempty) {q : Mem St} {t : St} (hq : Good A X q t) {s : St}
    (hs : s ∈ q.1.2) :
    move A X acts sts d q.1.1 q.1.2 s ∈ A.succ s (chooseAct A X acts sts d q.1.1 q.1.2) := by
  have hB := hq.1
  rw [← hX, mem_refineStep] at hB
  unfold move
  split_ifs with h
  · have := (progress_spec (d := d) hacts hsts (hB.2.2 s (q.2 hs)) (hq.2.2.1 s hs)).2.1
    simpa only [chooseAct, h] using this
  · obtain ⟨t, ht⟩ := hne s (chooseAct A X acts sts d q.1.1 q.1.2)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1
      (List.find?_isSome.2 ⟨t, hsts t, decide_eq_true ht⟩ :
        (sts.find? fun t => t ∈ A.succ s (chooseAct A X acts sts d q.1.1 q.1.2)).isSome)
    simp only [hb, Option.getD_some]
    exact find_spec hb

theorem upd_possible (B₀ : Finset St) (q : Mem St) (o : Obs) :
    ((trackMachine A X acts sts d B₀).upd q o).1.1 =
      post A q.1.1 ((trackMachine A X acts sts d B₀).act q) o := by
  simp only [trackMachine]; split_ifs <;> rfl

theorem upd_tracked (B₀ : Finset St) (q : Mem St) (o : Obs) :
    ((trackMachine A X acts sts d B₀).upd q o).1.2 =
      if nextTracked A X acts sts d q.1.1 q.1.2 o = ∅ then
        ((trackMachine A X acts sts d B₀).upd q o).1.1 \ A.T
      else nextTracked A X acts sts d q.1.1 q.1.2 o := by
  simp only [trackMachine]; split_ifs <;> rfl

theorem good_step (hX : refineStep A X = X) (hacts : ∀ a, a ∈ acts) (hsts : ∀ s, s ∈ sts)
    (B₀ : Finset St) {q : Mem St} {s t : St} (hq : Good A X q s)
    (ht : t ∈ A.succ s ((trackMachine A X acts sts d B₀).act q)) :
    Good A X ((trackMachine A X acts sts d B₀).upd q (A.obs t)) t := by
  have hmem : t ∈ post A q.1.1 ((trackMachine A X acts sts d B₀).act q) (A.obs t) :=
    mem_post.2 ⟨⟨s, hq.2.1, ht⟩, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [upd_possible]; exact chooseAct_allowed hX hacts hsts hq s hq.2.1 t ht
  · rw [upd_possible]; exact hmem
  · intro r hr
    rw [upd_tracked] at hr
    split_ifs at hr
    · exact (mem_sdiff.1 hr).2
    · exact (mem_filter.1 hr).2.1
  · intro h r hr
    rw [upd_tracked] at h
    split_ifs at h with h0
    · by_contra hT
      have : r ∈ (∅ : Finset St) := h ▸ mem_sdiff.2 ⟨hr, hT⟩
      simp at this
    · exact absurd h h0

/-- Number of tracked states first, then the least rank among them. -/
def measureOf (A : Arena St Act Obs) (X : Finset (Finset St)) (sts : List St) (q : Mem St) : ℕ :=
  q.1.2.card * (depth St + 1) +
    ((active A X sts q.1.1 q.1.2).map fun m => rank A X (q.1.1, m)).getD 0

theorem measure_lt (hX : refineStep A X = X) (hacts : ∀ a, a ∈ acts) (hsts : ∀ s, s ∈ sts)
    (B₀ : Finset St) {q : Mem St} {s t : St} (hq : Good A X q s)
    (ht : t ∈ A.succ s ((trackMachine A X acts sts d B₀).act q))
    (hne : nextTracked A X acts sts d q.1.1 q.1.2 (A.obs t) ≠ ∅) :
    measureOf A X sts ((trackMachine A X acts sts d B₀).upd q (A.obs t)) < measureOf A X sts q := by
  have hg := (good_step hX hacts hsts B₀ hq ht).1
  have hC' := upd_tracked (A := A) (X := X) (acts := acts) (sts := sts) (d := d) B₀ q (A.obs t)
  have hq1 : _ = post A q.1.1 (chooseAct A X acts sts d q.1.1 q.1.2) (A.obs t) :=
    upd_possible (A := A) (X := X) (acts := acts) (sts := sts) (d := d) B₀ q (A.obs t)
  rw [ite_eq_right hne] at hC'
  generalize (trackMachine A X acts sts d B₀).upd q (A.obs t) = q' at hg hC' hq1 ⊢
  have hB := hq.1
  rw [← hX, mem_refineStep] at hB
  have hB' := hg
  rw [← hX, mem_refineStep] at hB'
  obtain ⟨m', hm'⟩ := active_exists (A := A) (X := X) hsts q'.1.1
    (nonempty_iff_ne_empty.2 (hC' ▸ hne) : q'.1.2.Nonempty)
  have hr' := (rank_spec (hB'.2.2 m' (q'.2 (active_spec hm').1))).2.1
  have hsub : q'.1.2 ⊆ q.1.2.image (move A X acts sts d q.1.1 q.1.2) := by
    intro r hr
    rw [hC'] at hr
    obtain ⟨p, hp, rfl⟩ := (mem_filter.1 hr).2.2
    exact mem_image_of_mem _ hp
  have hle : q'.1.2.card ≤ q.1.2.card := (card_le_card hsub).trans card_image_le
  simp only [measureOf, hm', Option.map_some, Option.getD_some]
  rcases hle.lt_or_eq with hlt | heq
  · have : (q'.1.2.card + 1) * (depth St + 1) ≤ q.1.2.card * (depth St + 1) :=
      Nat.mul_le_mul_right _ hlt
    rw [Nat.succ_mul] at this
    omega
  · have himg := eq_of_subset_of_card_le hsub (heq ▸ card_image_le)
    have hCne : q.1.2.Nonempty := by
      rw [← card_pos, ← heq, card_pos]; exact nonempty_iff_ne_empty.2 (hC' ▸ hne)
    obtain ⟨m, hm⟩ := active_exists (A := A) (X := X) hsts q.1.1 hCne
    have hmC := (active_spec hm).1
    have hmv : move A X acts sts d q.1.1 q.1.2 m = (progress A X acts sts d q.1.1 m).2 := by
      rw [move, ite_eq_left hm]
    have hac : chooseAct A X acts sts d q.1.1 q.1.2 = (progress A X acts sts d q.1.1 m).1 := by
      simp only [chooseAct, hm]
    have hin : move A X acts sts d q.1.1 q.1.2 m ∈ q'.1.2 := himg ▸ mem_image_of_mem _ hmC
    have hobs : A.obs (move A X acts sts d q.1.1 q.1.2 m) = A.obs t := by
      rw [hC'] at hin; exact (mem_post.1 (mem_filter.1 hin).1).2
    have hlt := (progress_spec (d := d) hacts hsts (hB.2.2 m (q.2 hmC)) (hq.2.2.1 m hmC)).2.2
    rw [← hmv, ← hac, hobs] at hlt
    rw [← hq1] at hlt
    have := (active_spec hm').2 _ hin
    rw [heq, hm]
    simp only [Option.map_some, Option.getD_some]
    omega

end Synthesis

section Soundness
variable [Fintype St] [DecidableEq St] [DecidableEq Obs] [Fintype Act]
variable {M : POMDP St Act Obs} {X : Finset (Finset St)} {acts : List Act} {sts : List St} {d : Act}

omit [DecidableEq St] [DecidableEq Obs] [Fintype Act] in
theorem arena_succ_nonempty (M : POMDP St Act Obs) (s : St) (a : Act) :
    (M.arena.succ s a).Nonempty := (exists_succ M s a).imp fun _ => mem_support.2

theorem tracked_canHit (hX : refineStep M.arena X = X) (hacts : ∀ a, a ∈ acts)
    (hsts : ∀ s, s ∈ sts) (B₀ : Finset St) (n : ℕ) :
    ∀ q : Mem St, measureOf M.arena X sts q = n → ∀ s, Good M.arena X q s → s ∈ q.1.2 →
      (trackMachine M.arena X acts sts d B₀).CanHit M q s := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro q hn s hq hs
    have hmv := move_mem (d := d) hX hacts hsts (arena_succ_nonempty M) hq hs
    refine .step (mem_support.1 hmv) ?_
    by_cases hT : move M.arena X acts sts d q.1.1 q.1.2 s ∈ M.T
    · exact .target hT
    have hin : move M.arena X acts sts d q.1.1 q.1.2 s ∈ nextTracked M.arena X acts sts d q.1.1 q.1.2
        (M.arena.obs (move M.arena X acts sts d q.1.1 q.1.2 s)) :=
      mem_filter.2 ⟨mem_post.2 ⟨⟨s, hq.2.1, hmv⟩, rfl⟩, hT, s, hs, rfl⟩
    have hne := ne_empty_of_mem hin
    refine ih _ (hn ▸ measure_lt hX hacts hsts B₀ hq hmv hne) _ rfl _
      (good_step hX hacts hsts B₀ hq hmv) ?_
    have := upd_tracked (A := M.arena) (X := X) (acts := acts) (sts := sts) (d := d) B₀ q
      (M.arena.obs (move M.arena X acts sts d q.1.1 q.1.2 s))
    rw [ite_eq_right hne] at this
    exact this ▸ hin

theorem good_canHit (hX : refineStep M.arena X = X) (hacts : ∀ a, a ∈ acts)
    (hsts : ∀ s, s ∈ sts) (B₀ : Finset St) (n : ℕ) :
    ∀ q : Mem St, measureOf M.arena X sts q = n → ∀ s, Good M.arena X q s →
      (trackMachine M.arena X acts sts d B₀).CanHit M q s := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro q hn s hq
    by_cases hsT : s ∈ M.T
    · exact .target hsT
    obtain ⟨t, ht⟩ := arena_succ_nonempty M s ((trackMachine M.arena X acts sts d B₀).act q)
    have hg := good_step hX hacts hsts B₀ hq ht
    refine .step (mem_support.1 ht) ?_
    by_cases htT : t ∈ M.T
    · exact .target htT
    by_cases h0 : nextTracked M.arena X acts sts d q.1.1 q.1.2 (M.arena.obs t) = ∅
    · refine tracked_canHit hX hacts hsts B₀ _ _ rfl _ hg ?_
      have := upd_tracked (A := M.arena) (X := X) (acts := acts) (sts := sts) (d := d) B₀ q
        (M.arena.obs t)
      rw [ite_eq_left h0] at this
      exact this ▸ mem_sdiff.2 ⟨hg.2.1, htT⟩
    · exact ih _ (hn ▸ measure_lt hX hacts hsts B₀ hq ht h0) _ rfl _ hg

/-- Soundness of the system: from every set in a fixed family of sets that avoid `Bad`, the machine
wins from all states of the set at once. -/
theorem trackMachine_commonWin (hX : refineStep M.arena X = X) {Bad : Finset St}
    (hBad : X ⊆ safeSets Bad) (hacts : ∀ a, a ∈ acts) (hsts : ∀ s, s ∈ sts) {B : Finset St}
    (hB : B ∈ X) (o : Obs) :
    CommonWin M Bad (trackMachine M.arena X acts sts d B).strategy (o, []) B := by
  intro s hs
  have h0 : Good M.arena X ((trackMachine M.arena X acts sts d B).run (o, [])) s := by
    refine ⟨hB, hs, fun r hr => (mem_sdiff.1 hr).2, fun h r hr => ?_⟩
    by_contra hT
    have : r ∈ (∅ : Finset St) := h ▸ mem_sdiff.2 ⟨hr, hT⟩
    simp at this
  constructor
  · intro ω hω n
    have : ∀ n, Good M.arena X ((trackMachine M.arena X acts sts d B).run
        (histAlong M (trackMachine M.arena X acts sts d B).strategy (o, []) ω n)) (ω n) := by
      intro n
      induction n with
      | zero => rw [hω.1]; exact h0
      | succ n ih => exact good_step hX hacts hsts B ih (mem_support.2 (hω.2 n))
    have h1 := hBad (this n).1
    simp only [safeSets, mem_filter, mem_univ, true_and] at h1
    exact disjoint_left.1 h1 (this n).2.1
  · exact Machine.reachProb_eq_one _ M (Good M.arena X)
      (fun q s hq _ t ht => good_step hX hacts hsts B hq (mem_support.2 ht))
      (fun q s hq => good_canHit hX hacts hsts B _ q rfl s hq) h0

end Soundness

/-! ## 8. The finite system decides almost sure success -/

section Main
variable [Fintype St] [DecidableEq St]

theorem mem_safeSets {Bad B : Finset St} : B ∈ safeSets Bad ↔ Disjoint B Bad := by simp [safeSets]

theorem safeSets_empty : safeSets (∅ : Finset St) = univ := by simp [safeSets]

theorem commonWin_singleton_iff (M : POMDP St Act Obs) (Bad : Finset St) (σ : Strategy Act Obs)
    (s₀ : St) : CommonWin M Bad σ (M.start s₀) {s₀} ↔
      AvoidsSurely M σ Bad s₀ ∧ WinsAlmostSurely M σ s₀ := by
  simp only [CommonWin, mem_singleton, forall_eq]; rfl

variable [DecidableEq Obs] [Fintype Act]

/-- The action that `refineStep` asks for shows that there is an action. -/
theorem exists_action {A : Arena St Act Obs} {Bad B : Finset St} (h : B ∈ winSets A Bad) :
    Nonempty Act := by
  rw [← winSets_fixed, mem_refineStep] at h; exact h.2.1.nonempty

/-- Soundness and completeness for sets of possible states: `B` is in the family exactly when one
strategy, with one history, wins from every state of `B`. -/
theorem mem_winSets_iff [Nonempty Obs] (M : POMDP St Act Obs) (Bad B : Finset St) :
    B ∈ winSets M.arena Bad ↔ ∃ σ h, CommonWin M Bad σ h B := by
  constructor
  · intro hB
    obtain ⟨d⟩ := exists_action hB
    obtain ⟨o⟩ := ‹Nonempty Obs›
    exact ⟨_, _, trackMachine_commonWin (winSets_fixed _ _) (winSets_subset _ _)
      (fun a => mem_toList.2 (mem_univ a)) (fun s => mem_toList.2 (mem_univ s)) (d := d) hB o⟩
  · rintro ⟨σ, h, H⟩; exact mem_winSets_of_commonWin H

/-- One strategy avoids `Bad` surely and reaches `T` with probability one exactly when the singleton
of the initial state is in the winning family. -/
theorem safeAlmostSureWin_iff (M : POMDP St Act Obs) (Bad : Finset St) (s₀ : St) :
    SafeAlmostSureWin M Bad s₀ ↔ {s₀} ∈ winSets M.arena Bad := by
  constructor
  · rintro ⟨σ, H⟩
    exact mem_winSets_of_commonWin ((commonWin_singleton_iff M Bad σ s₀).2 H)
  · intro hB
    obtain ⟨d⟩ := exists_action hB
    exact ⟨_, (commonWin_singleton_iff M Bad _ s₀).1 (trackMachine_commonWin (winSets_fixed _ _)
      (winSets_subset _ _) (fun a => mem_toList.2 (mem_univ a))
      (fun s => mem_toList.2 (mem_univ s)) (d := d) hB (M.obs s₀))⟩

omit [DecidableEq Obs] [Fintype Act] in
theorem safeAlmostSureWin_empty_iff (M : POMDP St Act Obs) (s₀ : St) :
    SafeAlmostSureWin M ∅ s₀ ↔ AlmostSureWin M s₀ :=
  exists_congr fun _ => and_iff_right fun _ _ _ => notMem_empty _

/-- Almost sure success is membership in the winning family. -/
theorem almostSureWin_iff (M : POMDP St Act Obs) (s₀ : St) :
    AlmostSureWin M s₀ ↔ {s₀} ∈ winSets M.arena ∅ := by
  rw [← safeAlmostSureWin_empty_iff, safeAlmostSureWin_iff]

/-- Almost sure success is membership in some fixed point of the finite operator. -/
theorem almostSureWin_iff_fixedPoint (M : POMDP St Act Obs) (s₀ : St) :
    AlmostSureWin M s₀ ↔ ∃ X, refineStep M.arena X = X ∧ {s₀} ∈ X := by
  rw [almostSureWin_iff]
  exact ⟨fun h => ⟨_, winSets_fixed _ _, h⟩, fun ⟨X, hX, h⟩ =>
    winSets_greatest _ _ (by rw [safeSets_empty]; exact subset_univ _) hX.ge h⟩

/-! ### Computation -/

/-- Decide safe almost sure success and return a winning machine. `acts` and `sts` list the actions
and the states. -/
def decideSafeAlmostSure (M : POMDP St Act Obs) (Bad : Finset St) (acts : List Act) (sts : List St)
    (s₀ : St) : Option (Machine (Mem St) Act Obs) :=
  match acts with
  | [] => none
  | d :: _ =>
    let X := winSets M.arena Bad
    if {s₀} ∈ X then some (trackMachine M.arena X acts sts d {s₀}) else none

def decideAlmostSure (M : POMDP St Act Obs) (acts : List Act) (sts : List St) (s₀ : St) :
    Option (Machine (Mem St) Act Obs) := decideSafeAlmostSure M ∅ acts sts s₀

/-- The returned machine wins. -/
theorem decideSafeAlmostSure_some {M : POMDP St Act Obs} {Bad : Finset St} {acts : List Act}
    {sts : List St} {s₀ : St} (hacts : ∀ a, a ∈ acts) (hsts : ∀ s, s ∈ sts)
    {m : Machine (Mem St) Act Obs} (h : decideSafeAlmostSure M Bad acts sts s₀ = some m) :
    AvoidsSurely M m.strategy Bad s₀ ∧ WinsAlmostSurely M m.strategy s₀ := by
  unfold decideSafeAlmostSure at h
  split at h
  · cases h
  · simp only at h
    split_ifs at h with hB
    cases h
    exact (commonWin_singleton_iff M Bad _ s₀).1 (trackMachine_commonWin (winSets_fixed _ _)
      (winSets_subset _ _) hacts hsts hB (M.obs s₀))

/-- A negative answer is correct for every strategy, whatever memory it uses. -/
theorem decideSafeAlmostSure_none {M : POMDP St Act Obs} {Bad : Finset St} {acts : List Act}
    {sts : List St} {s₀ : St} (hacts : ∀ a, a ∈ acts)
    (h : decideSafeAlmostSure M Bad acts sts s₀ = none) : ¬ SafeAlmostSureWin M Bad s₀ := by
  intro H
  unfold decideSafeAlmostSure at h
  split at h
  · obtain ⟨σ, -⟩ := H
    exact absurd (hacts (σ (M.start s₀))) (by simp)
  · simp only at h
    rw [ite_eq_left ((safeAlmostSureWin_iff M Bad s₀).1 H)] at h; cases h

theorem decideAlmostSure_wins {M : POMDP St Act Obs} {acts : List Act} {sts : List St} {s₀ : St}
    (hacts : ∀ a, a ∈ acts) (hsts : ∀ s, s ∈ sts) {m : Machine (Mem St) Act Obs}
    (h : decideAlmostSure M acts sts s₀ = some m) : WinsAlmostSurely M m.strategy s₀ :=
  (decideSafeAlmostSure_some hacts hsts h).2

theorem decideAlmostSure_isSome_iff {M : POMDP St Act Obs} {acts : List Act} {sts : List St}
    {s₀ : St} (hacts : ∀ a, a ∈ acts) (hsts : ∀ s, s ∈ sts) :
    (decideAlmostSure M acts sts s₀).isSome ↔ AlmostSureWin M s₀ := by
  cases h : decideAlmostSure M acts sts s₀ with
  | none =>
    have := decideSafeAlmostSure_none hacts h
    rw [safeAlmostSureWin_empty_iff] at this; simpa using this
  | some m => simpa using ⟨_, decideAlmostSure_wins hacts hsts h⟩

instance decidableSafeAlmostSureWin (M : POMDP St Act Obs) (Bad : Finset St) (s₀ : St) :
    Decidable (SafeAlmostSureWin M Bad s₀) := decidable_of_iff _ (safeAlmostSureWin_iff M Bad s₀).symm

instance decidableAlmostSureWin (M : POMDP St Act Obs) (s₀ : St) : Decidable (AlmostSureWin M s₀) :=
  decidable_of_iff _ (almostSureWin_iff M s₀).symm

end Main

/-! ## 9. Which notions depend only on the zero probabilities -/

section Zeros
variable [Fintype St]

theorem SameZeros.isPlay {M M' : POMDP St Act Obs} (H : SameZeros M M') {σ : Strategy Act Obs}
    {s₀ : St} {ω : ℕ → St} (hω : IsPlay M σ (M.start s₀) s₀ ω) :
    IsPlay M' σ (M'.start s₀) s₀ ω := by
  have hh : ∀ n, histAlong M' σ (M'.start s₀) ω n = histAlong M σ (M.start s₀) ω n := by
    intro n
    induction n with
    | zero => simp [histAlong, POMDP.start, H.1]
    | succ n ih => rw [histAlong, histAlong, ih, H.1]
  exact ⟨hω.1, fun n => by rw [hh]; exact (H.pos_iff _ _ _).1 (hω.2 n)⟩

/-- Sure success depends only on which probabilities are zero, strategy by strategy. -/
theorem winsSurely_congr {M M' : POMDP St Act Obs} (H : SameZeros M M') (σ : Strategy Act Obs)
    (s₀ : St) : WinsSurely M σ s₀ ↔ WinsSurely M' σ s₀ :=
  ⟨fun h ω hω => H.2.1 ▸ h ω (H.symm.isPlay hω), fun h ω hω => H.2.1 ▸ h ω (H.isPlay hω)⟩

variable [DecidableEq St]

/-- Safe almost sure success depends only on which probabilities are zero. -/
theorem safeAlmostSureWin_congr [Finite Act] {M M' : POMDP St Act Obs} (H : SameZeros M M')
    (Bad : Finset St) (s₀ : St) : SafeAlmostSureWin M Bad s₀ ↔ SafeAlmostSureWin M' Bad s₀ := by
  classical
  have := Fintype.ofFinite Act
  rw [safeAlmostSureWin_iff, safeAlmostSureWin_iff, H.arena_eq]

/-- Target 1. Almost sure success depends only on which probabilities are zero. -/
theorem almostSureWin_congr [Finite Act] {M M' : POMDP St Act Obs} (H : SameZeros M M') (s₀ : St) :
    AlmostSureWin M s₀ ↔ AlmostSureWin M' s₀ := by
  rw [← safeAlmostSureWin_empty_iff, ← safeAlmostSureWin_empty_iff, safeAlmostSureWin_congr H]

/-- Avoiding `Bad` only until `T` is visited is the same as avoiding `Bad \ T` forever, so
`SafeAlmostSureWin` covers both readings. -/
theorem avoids_until_target_iff (M : POMDP St Act Obs) (σ : Strategy Act Obs) (Bad : Finset St)
    (s₀ : St) : AvoidsSurely M σ (Bad \ M.T) s₀ ↔
      ∀ ω, IsPlay M σ (M.start s₀) s₀ ω → ∀ n, (∀ k ≤ n, ω k ∉ M.T) → ω n ∉ Bad := by
  constructor
  · intro H ω hω n hn hB
    exact H ω hω n (mem_sdiff.2 ⟨hB, hn n le_rfl⟩)
  · intro H ω hω n hB
    obtain ⟨hB, hT⟩ := mem_sdiff.1 hB
    have stay : ∀ k j, ω k ∈ M.T → ω (k + j) ∈ M.T := by
      intro k j hk
      induction j with
      | zero => exact hk
      | succ j ih => exact M.T_stays _ ih _ _ (hω.2 (k + j))
    refine H ω hω n (fun k hk hkT => hT ?_) hB
    have := stay k (n - k) hkT
    rwa [Nat.add_sub_cancel' hk] at this

end Zeros

/-! ## 10. Memory: the current set of possible states, and how much more -/

section Memory
variable [Fintype St] [DecidableEq St]

/-- Two strategies that agree on the histories that occur have the same probabilities. -/
theorem reachFrom_congr_on (M : POMDP St Act Obs) (σ τ : Strategy Act Obs) (J : Hist Act Obs → Prop)
    (hJ : ∀ h, J h → σ h = τ h ∧ ∀ o, J (h.snoc (σ h) o)) (n : ℕ) :
    ∀ h s, J h → reachFrom M σ h s n = reachFrom M τ h s n := by
  induction n with
  | zero =>
    intro h s _
    by_cases hs : s ∈ M.T
    · simp [reachFrom_of_mem, hs]
    · rw [reachFrom_zero M σ h hs, reachFrom_zero M τ h hs]
  | succ n ih =>
    intro h s hh
    by_cases hs : s ∈ M.T
    · simp [reachFrom_of_mem, hs]
    · rw [reachFrom_succ M σ h hs, reachFrom_succ M τ h hs, ← (hJ h hh).1]
      exact sum_congr rfl fun t _ => by rw [ih _ _ ((hJ h hh).2 _)]

theorem reachProb_congr_on (M : POMDP St Act Obs) (σ τ : Strategy Act Obs) (J : Hist Act Obs → Prop)
    (hJ : ∀ h, J h → σ h = τ h ∧ ∀ o, J (h.snoc (σ h) o)) {h : Hist Act Obs} (hh : J h) (s : St) :
    reachProb M σ h s = reachProb M τ h s := by
  simp only [reachProb, reachFrom_congr_on M σ τ J hJ _ h s hh]

/-- The states that are compatible with a history, by positive-probability steps from `s₀`. -/
inductive Compatible (M : POMDP St Act Obs) (s₀ : St) : Hist Act Obs → St → Prop
  | start : Compatible M s₀ (M.start s₀) s₀
  | step {h s t} (a : Act) : Compatible M s₀ h s → 0 < M.δ s a t →
      Compatible M s₀ (h.snoc a (M.obs t)) t

variable [DecidableEq Obs]

/-- The current set of possible states, computed from the history. -/
def possible (M : POMDP St Act Obs) (s₀ : St) (h : Hist Act Obs) : Finset St :=
  h.2.foldr (fun p B => post M.arena B p.1 p.2) (if M.obs s₀ = h.1 then {s₀} else ∅)

theorem possible_snoc (M : POMDP St Act Obs) (s₀ : St) (h : Hist Act Obs) (a : Act) (o : Obs) :
    possible M s₀ (h.snoc a o) = post M.arena (possible M s₀ h) a o := rfl

theorem possible_start (M : POMDP St Act Obs) (s₀ : St) : possible M s₀ (M.start s₀) = {s₀} := by
  simp [possible, POMDP.start]

/-- `possible` is the set of states compatible with the history. -/
theorem mem_possible_iff (M : POMDP St Act Obs) (s₀ : St) (h : Hist Act Obs) (t : St) :
    t ∈ possible M s₀ h ↔ Compatible M s₀ h t := by
  constructor
  · obtain ⟨o, l⟩ := h
    induction l generalizing t with
    | nil =>
      intro ht
      simp only [possible, List.foldr_nil] at ht
      split_ifs at ht with h0
      · rw [mem_singleton] at ht; subst ht; rw [← h0]; exact .start
      · simp at ht
    | cons p l ih =>
      intro ht
      obtain ⟨⟨s, hs, hst⟩, h2⟩ := mem_post.1 (show t ∈ post M.arena (possible M s₀ (o, l)) p.1 p.2 from ht)
      have := Compatible.step p.1 (ih s hs) (mem_support.1 hst)
      have hp : p = (p.1, M.obs t) := Prod.ext rfl h2.symm
      rw [hp]; exact this
  · intro H
    induction H with
    | start => rw [possible_start]; exact mem_singleton_self _
    | step a _ hst ih =>
      rw [possible_snoc]; exact mem_post.2 ⟨⟨_, ih, mem_support.2 hst⟩, rfl⟩

/-- The action depends only on the current set of possible states. -/
def PossibleSetBased (M : POMDP St Act Obs) (s₀ : St) (σ : Strategy Act Obs) : Prop :=
  ∃ f : Finset St → Act, ∀ h, σ h = f (possible M s₀ h)

/-- Along its own plays, the first memory component of the winning machine is the current set of
possible states. So its memory is this set and one subset of it. -/
theorem trackMachine_memory [Fintype Act] (M : POMDP St Act Obs) (X : Finset (Finset St))
    (acts : List Act) (sts : List St) (d : Act) (s₀ : St) (ω : ℕ → St) (n : ℕ) :
    let m := trackMachine M.arena X acts sts d {s₀}
    (m.run (histAlong M m.strategy (M.start s₀) ω n)).1.1 =
      possible M s₀ (histAlong M m.strategy (M.start s₀) ω n) := by
  intro m
  induction n with
  | zero => exact (possible_start M s₀).symm
  | succ n ih => rw [histAlong, Machine.run_snoc, possible_snoc, ← ih]; exact upd_possible _ _ _

omit [DecidableEq Obs]

/-- Some machine with `k` memory states wins almost surely. -/
def MemoryEnough (M : POMDP St Act Obs) (s₀ : St) (k : ℕ) : Prop :=
  ∃ m : Machine (Fin k) Act Obs, WinsAlmostSurely M m.strategy s₀

theorem memoryEnough_of_machine {Q : Type x} [Fintype Q] {M : POMDP St Act Obs} {s₀ : St}
    (m : Machine Q Act Obs) (hm : WinsAlmostSurely M m.strategy s₀) :
    MemoryEnough M s₀ (Fintype.card Q) := by
  let e := Fintype.equivFin Q
  let m' : Machine (Fin (Fintype.card Q)) Act Obs :=
    ⟨fun o => e (m.init o), fun q => m.act (e.symm q), fun q o => e (m.upd (e.symm q) o)⟩
  have hrun : ∀ h, m'.run h = e (m.run h) := by
    rintro ⟨o, l⟩
    induction l with
    | nil => rfl
    | cons p l ih =>
      change m'.upd (m'.run (o, l)) p.2 = e (m.upd (m.run (o, l)) p.2)
      rw [ih]; simp [m']
  have : m'.strategy = m.strategy := by
    funext h; simp only [Machine.strategy, hrun]; simp [m']
  exact ⟨m', this ▸ hm⟩

/-- `3 ^ n` memory states are enough for `n` states: a set of possible states and a subset. -/
theorem memory_enough [Finite Act] {M : POMDP St Act Obs} {s₀ : St} (H : AlmostSureWin M s₀) :
    MemoryEnough M s₀ (3 ^ Fintype.card St) := by
  classical
  have := Fintype.ofFinite Act
  obtain ⟨d⟩ := exists_action ((almostSureWin_iff M s₀).1 H)
  have hw := trackMachine_commonWin (M := M) (winSets_fixed M.arena ∅) (winSets_subset _ _)
    (fun a => mem_toList.2 (mem_univ a)) (fun s => mem_toList.2 (mem_univ s)) (d := d)
    ((almostSureWin_iff M s₀).1 H) (M.obs s₀)
  rw [← card_mem]
  exact memoryEnough_of_machine _ (hw s₀ (mem_singleton_self _)).2

/-- The least number of memory states of a winning machine. -/
noncomputable def leastMemory (M : POMDP St Act Obs) (s₀ : St) : ℕ := sInf {k | MemoryEnough M s₀ k}

theorem leastMemory_spec [Finite Act] {M : POMDP St Act Obs} {s₀ : St} (H : AlmostSureWin M s₀) :
    MemoryEnough M s₀ (leastMemory M s₀) ∧ (∀ k, MemoryEnough M s₀ k → leastMemory M s₀ ≤ k) ∧
      leastMemory M s₀ ≤ 3 ^ Fintype.card St :=
  ⟨Nat.sInf_mem (s := {k | MemoryEnough M s₀ k}) ⟨_, memory_enough H⟩, fun _ hk => Nat.sInf_le hk, Nat.sInf_le (memory_enough H)⟩

end Memory

/-! ## 11. Degenerate and special cases -/

section Special
variable [Fintype St] [DecidableEq St]

/-- Initial state in `T`: all three notions hold as soon as there is an action, and none holds
without one, because then there is no strategy. -/
theorem start_in_target (M : POMDP St Act Obs) {s₀ : St} (hs : s₀ ∈ M.T) :
    (SureWin M s₀ ↔ Nonempty Act) ∧ (AlmostSureWin M s₀ ↔ Nonempty Act) ∧
      (LimitSureWin M s₀ ↔ Nonempty Act) := by
  have h1 : Nonempty Act → SureWin M s₀ := fun ⟨a⟩ => ⟨fun _ => a, fun ω hω => ⟨0, by rwa [hω.1]⟩⟩
  have h3 : LimitSureWin M s₀ → Nonempty Act := fun H =>
    let ⟨σ, _⟩ := H 1 one_pos
    ⟨σ (M.start s₀)⟩
  exact ⟨⟨fun h => h3 h.almostSure.limitSure, h1⟩, ⟨fun h => h3 h.limitSure, fun h => (h1 h).almostSure⟩,
    ⟨h3, fun h => (h1 h).almostSure.limitSure⟩⟩

/-- `T` empty: even limit sure success fails, and every probability is zero. -/
theorem target_empty (M : POMDP St Act Obs) (hT : M.T = ∅) (s₀ : St) :
    (∀ σ, reachProb M σ (M.start s₀) s₀ = 0) ∧ ¬ LimitSureWin M s₀ := by
  have h0 : ∀ σ, reachProb M σ (M.start s₀) s₀ = 0 := fun σ =>
    reachProb_eq_zero M σ (fun _ _ => True) (by simp [hT]) (fun _ _ _ _ _ => trivial) trivial
  refine ⟨h0, fun H => ?_⟩
  obtain ⟨σ, hσ⟩ := H (1 / 2) (by norm_num)
  rw [h0] at hσ; norm_num at hσ

/-- One observation for all states: a strategy is a sequence of actions. -/
theorem blind_iff_word [Subsingleton Obs] (M : POMDP St Act Obs) (s₀ : St) :
    AlmostSureWin M s₀ ↔ ∃ w : ℕ → Act, WinsAlmostSurely M (fun h => w h.2.length) s₀ := by
  refine ⟨fun ⟨σ, hσ⟩ => ?_, fun ⟨w, hw⟩ => ⟨_, hw⟩⟩
  let H : ℕ → Hist Act Obs := fun n =>
    n.rec (M.start s₀) fun _ h => h.snoc (σ h) (M.obs s₀)
  refine ⟨fun n => σ (H n), ?_⟩
  unfold WinsAlmostSurely at hσ ⊢
  rw [← hσ]
  refine (reachProb_congr_on M σ _ (fun h => h = H h.2.length) (fun h hh => ⟨?_, fun o => ?_⟩) rfl s₀).symm
  · exact congrArg σ hh
  · change h.snoc (σ h) o = (H h.2.length).snoc (σ (H h.2.length)) (M.obs s₀)
    rw [← hh, Subsingleton.elim o (M.obs s₀)]

/-- With one available action there is one strategy, and limit sure is almost sure. -/
theorem one_action_limit_iff [Subsingleton Act] (M : POMDP St Act Obs) (s₀ : St) :
    LimitSureWin M s₀ ↔ AlmostSureWin M s₀ := by
  refine ⟨fun H => ?_, AlmostSureWin.limitSure⟩
  obtain ⟨σ, -⟩ := H 1 one_pos
  refine ⟨σ, le_antisymm (reachProb_le_one _ _ _ _) (le_of_forall_pos_le_add fun ε hε => ?_)⟩
  obtain ⟨τ, hτ⟩ := H ε hε
  rw [Subsingleton.elim σ τ]; linarith

/-- An action with one outcome only moves the play one step on. -/
theorem reachFrom_one_outcome (M : POMDP St Act Obs) (σ : Strategy Act Obs) (h : Hist Act Obs)
    {s t : St} (hs : s ∉ M.T) (h1 : M.δ s (σ h) t = 1) (n : ℕ) :
    reachFrom M σ h s (n + 1) = reachFrom M σ (h.snoc (σ h) (M.obs t)) t n := by
  have h0 : ∀ r, r ≠ t → M.δ s (σ h) r = 0 := by
    intro r hr
    have hsum := M.δ_sum s (σ h)
    rw [← add_sum_erase univ _ (mem_univ t), h1] at hsum
    have := (sum_eq_zero_iff_of_nonneg fun x _ => M.δ_nonneg s (σ h) x).1
      (by linarith : ∑ x ∈ univ.erase t, M.δ s (σ h) x = 0) r (mem_erase.2 ⟨hr, mem_univ _⟩)
    exact this
  rw [reachFrom_succ M σ h hs, sum_eq_single t (fun r _ hr => by rw [h0 r hr, zero_mul]) (by simp),
    h1, one_mul]

/-- If every action has one outcome, the three notions agree. -/
theorem one_outcome_all_equal (M : POMDP St Act Obs) (h1 : ∀ s a, ∃ t, M.δ s a t = 1) (s₀ : St) :
    (LimitSureWin M s₀ ↔ SureWin M s₀) ∧ (AlmostSureWin M s₀ ↔ SureWin M s₀) := by
  have key : LimitSureWin M s₀ → SureWin M s₀ := by
    intro H
    obtain ⟨σ, n, hn⟩ := (limitSureWin_iff M s₀).1 H 1 one_pos
    refine (sureWin_iff_bounded M s₀).2 ⟨σ, n, ?_⟩
    have : ∀ n h s, reachFrom M σ h s n = 0 ∨ reachFrom M σ h s n = 1 := by
      intro n
      induction n with
      | zero =>
        intro h s
        by_cases hs : s ∈ M.T
        · exact Or.inr (reachFrom_of_mem _ _ _ hs _)
        · exact Or.inl (reachFrom_zero _ _ _ hs)
      | succ n ih =>
        intro h s
        by_cases hs : s ∈ M.T
        · exact Or.inr (reachFrom_of_mem _ _ _ hs _)
        · obtain ⟨t, ht⟩ := h1 s (σ h)
          rw [reachFrom_one_outcome M σ h hs ht]; exact ih _ _
    rcases this n (M.start s₀) s₀ with h | h
    · rw [reachWithin, h] at hn; norm_num at hn
    · exact h
  exact ⟨⟨key, fun h => h.almostSure.limitSure⟩, ⟨fun h => key h.limitSure, SureWin.almostSure⟩⟩

/-- A different observation for each state: here a strategy that depends only on the current set of
possible states is enough. -/
theorem distinct_observations_possibleSetBased [Finite Act] [DecidableEq Obs]
    (M : POMDP St Act Obs) (hobs : Function.Injective M.obs) {s₀ : St} (H : AlmostSureWin M s₀) :
    ∃ σ, PossibleSetBased M s₀ σ ∧ WinsAlmostSurely M σ s₀ := by
  classical
  have := Fintype.ofFinite Act
  have h0 := (almostSureWin_iff M s₀).1 H
  obtain ⟨d⟩ := exists_action h0
  have hacts : ∀ a : Act, a ∈ (univ : Finset Act).toList := fun a => mem_toList.2 (mem_univ a)
  have hsts : ∀ s : St, s ∈ (univ : Finset St).toList := fun s => mem_toList.2 (mem_univ s)
  let X := winSets M.arena ∅
  have hX : refineStep M.arena X = X := winSets_fixed _ _
  let pr := progress M.arena X univ.toList univ.toList d
  let f : Finset St → Act := fun B => if h : B.Nonempty then (pr B h.choose).1 else d
  have hf : ∀ s, f {s} = (pr {s} s).1 := by
    intro s
    have hne : ({s} : Finset St).Nonempty := singleton_nonempty s
    have : hne.choose = s := mem_singleton.1 hne.choose_spec
    simp only [f, dite_eq_left hne, this]
  let m : Machine (Finset St) Act Obs := ⟨fun _ => {s₀}, f, fun B o => post M.arena B (f B) o⟩
  have hpost : ∀ (s t : St) (a : Act), t ∈ M.arena.succ s a →
      post M.arena {s} a (M.arena.obs t) = {t} := by
    intro s t a ht
    ext r
    rw [mem_post, mem_singleton]
    constructor
    · rintro ⟨-, h⟩; exact hobs h
    · rintro rfl; exact ⟨⟨s, mem_singleton_self _, ht⟩, rfl⟩
  have spec : ∀ s, {s} ∈ X → s ∉ M.T → Allowed M.arena X {s} (f {s}) ∧
      (pr {s} s).2 ∈ M.arena.succ s (f {s}) ∧
      rank M.arena X ({(pr {s} s).2}, (pr {s} s).2) < rank M.arena X ({s}, s) := by
    intro s hs hT
    have hs' := hs
    rw [← hX, mem_refineStep] at hs'
    have := progress_spec (d := d) hacts hsts (hs'.2.2 s (mem_singleton_self _)) hT
    rw [hf]
    refine ⟨this.1, this.2.1, ?_⟩
    have h3 := this.2.2
    rwa [hpost s _ _ this.2.1] at h3
  have hwin : WinsAlmostSurely M m.strategy s₀ := by
    refine Machine.reachProb_eq_one m M (fun B s => B = {s} ∧ {s} ∈ X) ?_ ?_ (h := M.start s₀) ⟨rfl, h0⟩
    · rintro B s ⟨rfl, hs⟩ hT t ht
      have ht' := mem_support.2 ht
      have hp := hpost s t _ ht'
      exact ⟨hp, hp ▸ (spec s hs hT).1 s (mem_singleton_self _) t ht'⟩
    · have : ∀ n s, rank M.arena X ({s}, s) = n → {s} ∈ X → m.CanHit M {s} s := by
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ih =>
          intro s hn hs
          by_cases hT : s ∈ M.T
          · exact .target hT
          obtain ⟨ha, ht, hr⟩ := spec s hs hT
          have hp := hpost s _ _ ht
          refine .step (mem_support.1 ht) ?_
          change m.CanHit M (post M.arena {s} (f {s}) _) _
          have h2 := ha s (mem_singleton_self _) _ ht
          rw [hp] at h2
          have := ih _ (hn ▸ hr) _ rfl h2
          rwa [← hp] at this
      rintro B s ⟨rfl, hs⟩; exact this _ s rfl hs
  refine ⟨fun h => f (possible M s₀ h), ⟨f, fun _ => rfl⟩, ?_⟩
  unfold WinsAlmostSurely at hwin ⊢
  rw [← hwin]
  refine (reachProb_congr_on M m.strategy _ (fun h => m.run h = possible M s₀ h)
    (fun h hh => ⟨congrArg f hh, fun o => ?_⟩) (h := M.start s₀) (possible_start M s₀).symm s₀).symm
  rw [Machine.run_snoc, possible_snoc, ← hh]; rfl

/-- Some path leads from the state into `T`. -/
inductive Leads (M : POMDP St Act Obs) : St → Prop
  | target {s} : s ∈ M.T → Leads M s
  | step {s t} (a : Act) : 0 < M.δ s a t → Leads M t → Leads M s

/-- If from every state some path leads into `T`, success is almost sure whatever is observed. -/
theorem almostSureWin_of_all_lead [Finite Act] [Nonempty Act] (M : POMDP St Act Obs)
    (H : ∀ s, Leads M s) (s₀ : St) : AlmostSureWin M s₀ := by
  classical
  have := Fintype.ofFinite Act
  have hlay : ∀ s, Leads M s → ∀ B : Finset St, s ∈ B → ∃ n, (B, s) ∈ layer M.arena univ n := by
    intro s hs
    induction hs with
    | target hT => intro B hB; exact ⟨0, by rw [layer_zero, mem_base]; exact ⟨mem_univ _, hB, hT⟩⟩
    | @step s t a ht _ ih =>
      intro B hB
      obtain ⟨n, hn⟩ := ih (post M.arena B a (M.arena.obs t))
        (mem_post.2 ⟨⟨s, hB, mem_support.2 ht⟩, rfl⟩)
      exact ⟨n + 1, by
        rw [layer_succ, mem_growStep]
        exact Or.inr ⟨mem_univ _, hB, a, fun _ _ _ _ => mem_univ _, t, mem_support.2 ht, hn⟩⟩
  rw [almostSureWin_iff]
  refine winSets_greatest _ _ (X := univ) (by rw [safeSets_empty]) (fun B _ => ?_) (mem_univ _)
  rw [mem_refineStep]
  exact ⟨mem_univ _, ⟨Classical.arbitrary Act, fun _ _ _ _ => mem_univ _⟩, fun s hs => hlay s (H s) B hs⟩

end Special

/-! ## 12. Models whose outcomes are equally likely -/

/-- The model in which each of the listed next states is equally likely. -/
def uniformModel [Fintype St] [DecidableEq St] (obs : St → Obs) (succ : St → Act → Finset St)
    (hne : ∀ s a, (succ s a).Nonempty) (T : Finset St) (hT : ∀ s ∈ T, ∀ a, succ s a ⊆ T) :
    POMDP St Act Obs where
  obs := obs
  δ := fun s a t => if t ∈ succ s a then 1 / (succ s a).card else 0
  δ_nonneg := fun s a t => by split_ifs <;> positivity
  δ_sum := fun s a => by
    have : ((succ s a).card : ℚ) ≠ 0 := by exact_mod_cast (card_pos.2 (hne s a)).ne'
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one_div_cancel this]
  T := T
  T_stays := fun s hs a t ht => by
    by_contra h
    rw [ite_eq_right fun h' => h (hT s hs a h')] at ht; exact lt_irrefl _ ht

theorem uniformModel_pos [Fintype St] [DecidableEq St] {obs : St → Obs}
    {succ : St → Act → Finset St} {hne : ∀ s a, (succ s a).Nonempty} {T : Finset St}
    {hT : ∀ s ∈ T, ∀ a, succ s a ⊆ T} {s : St} {a : Act} {t : St} :
    0 < (uniformModel obs succ hne T hT).δ s a t ↔ t ∈ succ s a := by
  have : (0 : ℚ) < 1 / (succ s a).card := by
    have := card_pos.2 (hne s a); positivity
  by_cases h : t ∈ succ s a
  · simp only [uniformModel, h, ite_true, this]
  · simp [uniformModel, h]

/-! ## 13. Retrying: almost sure and not sure -/

inductive Retry | waiting | finished
  deriving DecidableEq, Repr

instance : Fintype Retry := ⟨{.waiting, .finished}, fun x => by cases x <;> decide⟩

/-- One action. It finishes with probability 1/2 and changes nothing otherwise. -/
def retryModel : POMDP Retry Unit Unit :=
  uniformModel (fun _ => ()) (fun s _ => match s with
    | .waiting => {.waiting, .finished}
    | .finished => {.finished})
    (by decide) {.finished} (by decide)

theorem retry_exact (σ : Strategy Unit Unit) (n : ℕ) :
    ∀ h, reachFrom retryModel σ h .waiting n = 1 - (1 / 2) ^ n := by
  have hT : Retry.waiting ∉ retryModel.T := by decide
  have hF : Retry.finished ∈ retryModel.T := by decide
  induction n with
  | zero => intro h; rw [reachFrom_zero _ _ _ hT]; norm_num
  | succ n ih =>
    intro h
    have h1 : ∀ a, retryModel.δ .waiting a .waiting = 1 / 2 := by decide +kernel
    have h2 : ∀ a, retryModel.δ .waiting a .finished = 1 / 2 := by decide +kernel
    rw [reachFrom_succ _ _ _ hT, show (univ : Finset Retry) = {.waiting, .finished} from rfl,
      sum_pair (by decide), h1, h2, ih, reachFrom_of_mem _ _ _ hF]
    ring

/-- Almost sure and not sure: after `n` tries the probability is `1 - (1/2)^n`. -/
theorem retry_almostSure_not_sure :
    AlmostSureWin retryModel .waiting ∧ ¬ SureWin retryModel .waiting ∧
      ∀ σ n, reachWithin retryModel σ .waiting n = 1 - (1 / 2) ^ n := by
  refine ⟨⟨fun _ => (), ?_⟩, ?_, fun σ n => retry_exact σ n _⟩
  · refine (reachProb_eq_one_iff _ _ _ _).2 fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℚ) < 1)
    exact ⟨n, by rw [retry_exact]; linarith⟩
  · rw [sureWin_iff_bounded]
    rintro ⟨σ, n, hn⟩
    rw [reachWithin, retry_exact] at hn
    have : (0 : ℚ) < (1 / 2) ^ n := by positivity
    linarith

/-! ## 14. The current set of possible states is not enough (target 3) -/

inductive Door | away | near | inside
  deriving DecidableEq, Repr

instance : Fintype Door := ⟨{.away, .near, .inside}, fun x => by cases x <;> decide⟩

inductive DoorAct | walk | press
  deriving DecidableEq, Repr

instance : Fintype DoorAct := ⟨{.walk, .press}, fun x => by cases x <;> decide⟩

/-- Nothing is observed. `walk` moves from `away` to `near` with probability 1/2. `press` moves from
`near` to `inside` with probability 1/2. Otherwise nothing changes. -/
def doorModel : POMDP Door DoorAct Unit :=
  uniformModel (fun _ => ()) (fun s a => match s, a with
    | .away, .walk => {.away, .near}
    | .away, .press => {.away}
    | .near, .walk => {.near}
    | .near, .press => {.near, .inside}
    | .inside, _ => {.inside})
    (by decide) {.inside} (by decide)

/-- Alternate the two actions. -/
def doorMachine : Machine Bool DoorAct Unit where
  init := fun _ => true
  act := fun b => if b then .walk else .press
  upd := fun b _ => !b

theorem doorMachine_wins : WinsAlmostSurely doorModel doorMachine.strategy .away := by
  refine Machine.reachProb_eq_one doorMachine doorModel (fun _ _ => True) (fun _ _ _ _ _ _ => trivial)
    (fun q s _ => ?_) trivial
  have i : ∀ q, doorMachine.CanHit doorModel q .inside := fun q => .target (by decide)
  have n0 : doorMachine.CanHit doorModel false .near :=
    .step (t := .inside) (uniformModel_pos.2 (by decide)) (i _)
  have n1 : doorMachine.CanHit doorModel true .near :=
    .step (t := .near) (uniformModel_pos.2 (by decide)) n0
  have a1 : doorMachine.CanHit doorModel true .away :=
    .step (t := .near) (uniformModel_pos.2 (by decide)) n0
  have a0 : doorMachine.CanHit doorModel false .away :=
    .step (t := .away) (uniformModel_pos.2 (by decide)) a1
  cases q <;> cases s <;> first | exact i _ | exact n0 | exact n1 | exact a0 | exact a1

/-- Playing one action for ever, from a history at which the set of possible states no longer
changes, loses from `away`. -/
theorem door_stuck (σ : Strategy DoorAct Unit) (f : Finset Door → DoorAct)
    (hf : ∀ h, σ h = f (possible doorModel .away h)) {B : Finset Door}
    (hB : post doorModel.arena B (f B) () = B) {s : Door} (hs : s = .away ∨ s = .near ∧ f B = .walk)
    {h : Hist DoorAct Unit} (hh : possible doorModel .away h = B) :
    reachProb doorModel σ h s = 0 := by
  refine reachProb_eq_zero doorModel σ (fun h s => possible doorModel .away h = B ∧
    ((s = .away ∧ f B = .press) ∨ (s ≠ .inside ∧ f B = .walk))) ?_ ?_ ⟨hh, ?_⟩
  · rintro h s ⟨-, ⟨rfl, -⟩ | ⟨hs, -⟩⟩
    · decide
    · cases s <;> first | decide | exact absurd rfl hs
  · rintro h s ⟨hh, hs⟩ t ht
    have ha : σ h = f B := by rw [hf, hh]
    rw [ha] at ht ⊢
    refine ⟨by rw [possible_snoc, hh]; exact hB, ?_⟩
    have ht' := uniformModel_pos.1 ht
    rcases hs with ⟨rfl, hp⟩ | ⟨hs, hw⟩
    · left; rw [hp] at ht'; exact ⟨by simpa using ht', hp⟩
    · right
      rw [hw] at ht'
      refine ⟨?_, hw⟩
      cases s
      · rintro rfl; revert ht'; decide
      · rintro rfl; revert ht'; decide
      · exact absurd rfl hs
  · rcases hs with rfl | ⟨rfl, hw⟩
    · cases h : f B
      · exact Or.inr ⟨by decide, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨by decide, hw⟩

/-- Target 3 is false: success is almost sure, two memory states are enough, and no strategy that
depends only on the current set of possible states wins. -/
theorem possible_set_not_enough :
    AlmostSureWin doorModel .away ∧ MemoryEnough doorModel .away 2 ∧
      ∀ σ, PossibleSetBased doorModel .away σ → ¬ WinsAlmostSurely doorModel σ .away := by
  refine ⟨⟨_, doorMachine_wins⟩, by simpa using memoryEnough_of_machine _ doorMachine_wins, ?_⟩
  rintro σ ⟨f, hf⟩ hw
  have go : ∀ {h : Hist DoorAct Unit} {B : Finset Door} {s : Door} (t : Door),
      possible doorModel .away h = B → reachProb doorModel σ h s = 1 →
      0 < doorModel.δ s (f B) t →
      possible doorModel .away (h.snoc (σ h) ()) = post doorModel.arena B (f B) () ∧
        reachProb doorModel σ (h.snoc (σ h) ()) t = 1 := by
    intro h B s t hB h1 ht
    have ha : σ h = f B := by rw [hf, hB]
    exact ⟨by rw [possible_snoc, hB, ha], reachProb_step doorModel σ h h1 (by rwa [ha])⟩
  have p0 := possible_start doorModel .away
  have stuck : ∀ {h : Hist DoorAct Unit} {B : Finset Door}, possible doorModel .away h = B →
      reachProb doorModel σ h .away = 1 → post doorModel.arena B (f B) () ≠ B := by
    intro h B hB h1 hp
    have := door_stuck σ f hf hp (Or.inl rfl) hB
    rw [h1] at this; exact one_ne_zero this
  -- the sets of possible states are {away}, {away, near}, {away, near, inside}
  cases h1 : f {.away} with
  | press => exact stuck p0 hw (by rw [h1]; decide +kernel)
  | walk =>
    obtain ⟨q1, w1⟩ := go .away p0 hw (by rw [h1]; exact uniformModel_pos.2 (by decide))
    rw [h1, show post doorModel.arena {.away} .walk () = {.away, .near} by decide +kernel] at q1
    cases h2 : f {.away, .near} with
    | walk => exact stuck q1 w1 (by rw [h2]; decide +kernel)
    | press =>
      obtain ⟨q2, w2⟩ := go .away q1 w1 (by rw [h2]; exact uniformModel_pos.2 (by decide))
      rw [h2, show post doorModel.arena {.away, .near} .press () = {.away, .near, .inside} by
        decide +kernel] at q2
      refine stuck q2 w2 ?_
      cases f {.away, .near, .inside} <;> decide +kernel

/-- For this model the least number of memory states is two. -/
theorem door_leastMemory : leastMemory doorModel .away = 2 := by
  refine le_antisymm (Nat.sInf_le possible_set_not_enough.2.1) (le_csInf ⟨2, possible_set_not_enough.2.1⟩ ?_)
  rintro k ⟨m, hm⟩
  by_contra hk
  have hk : k ≤ 1 := by omega
  have : Subsingleton (Fin k) := Fin.subsingleton_iff_le_one.2 hk
  refine possible_set_not_enough.2.2 m.strategy ⟨fun _ => m.act (m.init ()), fun h => ?_⟩ hm
  rw [Machine.strategy, Subsingleton.elim (m.run h) (m.init ())]

/-! ## 15. Limit sure and not almost sure, with exact probabilities (target 5) -/

inductive Latch | loose | latched | won | lost
  deriving DecidableEq, Repr

instance : Fintype Latch :=
  ⟨{.loose, .latched, .won, .lost}, fun x => by cases x <;> decide⟩

inductive LatchAct | shake | pull
  deriving DecidableEq, Repr

instance : Fintype LatchAct := ⟨{.shake, .pull}, fun x => by cases x <;> decide⟩

/-- Nothing is observed. `shake` latches with probability 1/2. `pull` wins when latched and loses
for ever when loose. -/
def latchModel : POMDP Latch LatchAct Unit :=
  uniformModel (fun _ => ()) (fun s a => match s, a with
    | .loose, .shake => {.loose, .latched}
    | .loose, .pull => {.lost}
    | .latched, .shake => {.latched}
    | .latched, .pull => {.won}
    | .won, _ => {.won}
    | .lost, _ => {.lost})
    (by decide) {.won} (by decide)

/-- The history after `k` times `shake`. -/
def shaken (k : ℕ) : Hist LatchAct Unit := ((), List.replicate k (.shake, ()))

theorem shaken_snoc (k : ℕ) : (shaken k).snoc .shake () = shaken (k + 1) := rfl

theorem latch_lost (σ : Strategy LatchAct Unit) (h : Hist LatchAct Unit) (n : ℕ) :
    reachFrom latchModel σ h .lost n = 0 := by
  refine reachFrom_eq_zero latchModel σ (fun _ s => s = .lost) ?_ ?_ n h _ rfl
  · rintro _ _ rfl; decide
  · rintro h s rfl t ht
    simpa using uniformModel_pos.1 ht

theorem latch_sum (f : Latch → ℚ) : ∑ t, f t = f .loose + f .latched + f .won + f .lost := by
  rw [show (univ : Finset Latch) = {.loose, .latched, .won, .lost} from rfl,
    sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
  ring

/-- Exact values at every horizon: if the first `pull` comes after `k` further shakes, then nothing
is reached before, and from then on the probability is `1 - (1/2)^k` from `loose` and `1` from
`latched`. -/
theorem latch_exact (σ : Strategy LatchAct Unit) (k : ℕ) :
    ∀ j, (∀ i < k, σ (shaken (j + i)) = .shake) → σ (shaken (j + k)) = .pull → ∀ n,
      reachFrom latchModel σ (shaken j) .loose n = (if n ≤ k then 0 else 1 - (1 / 2) ^ k) ∧
      reachFrom latchModel σ (shaken j) .latched n = (if n ≤ k then 0 else 1) := by
  have hl : Latch.loose ∉ latchModel.T := by decide
  have hd : Latch.latched ∉ latchModel.T := by decide
  have hw : Latch.won ∈ latchModel.T := by decide
  induction k with
  | zero =>
    intro j _ hp n
    cases n with
    | zero => simp [reachFrom_zero _ _ _ hl, reachFrom_zero _ _ _ hd]
    | succ n =>
      rw [Nat.add_zero] at hp
      have e1 : latchModel.δ .loose .pull = fun t => if t = .lost then 1 else 0 := by decide +kernel
      have e2 : latchModel.δ .latched .pull = fun t => if t = .won then 1 else 0 := by decide +kernel
      constructor
      · rw [reachFrom_succ _ _ _ hl, hp, latch_sum, e1]; simp [latch_lost]
      · rw [reachFrom_succ _ _ _ hd, hp, latch_sum, e2]; simp [reachFrom_of_mem _ _ _ hw]
  | succ k ih =>
    intro j hs hp n
    cases n with
    | zero => simp [reachFrom_zero _ _ _ hl, reachFrom_zero _ _ _ hd]
    | succ n =>
      have h0 := hs 0 (Nat.succ_pos _)
      rw [Nat.add_zero] at h0
      have e1 : latchModel.δ .loose .shake =
          fun t => if t = .loose ∨ t = .latched then 1 / 2 else 0 := by decide +kernel
      have e2 : latchModel.δ .latched .shake = fun t => if t = .latched then 1 else 0 := by
        decide +kernel
      obtain ⟨i1, i2⟩ := ih (j + 1) (fun i hi => by
        rw [Nat.add_right_comm, Nat.add_assoc]; exact hs (i + 1) (by omega))
        (by rw [Nat.add_right_comm, Nat.add_assoc]; exact hp) n
      have hsn : ∀ s, (shaken j).snoc .shake (latchModel.obs s) = shaken (j + 1) := fun _ => rfl
      constructor
      · rw [reachFrom_succ _ _ _ hl, h0, latch_sum, e1]
        simp only [hsn, i1, i2, Nat.succ_le_succ_iff]
        by_cases hn : n ≤ k
        · simp [hn]
        · simp only [hn, ite_false, reduceCtorEq, or_false, or_true, ite_true, zero_mul,
            add_zero]
          ring
      · rw [reachFrom_succ _ _ _ hd, h0, latch_sum, e2]
        simp only [hsn, i1, i2, Nat.succ_le_succ_iff]
        by_cases hn : n ≤ k <;> simp [hn]

/-- The probability of success is `1 - (1/2)^k` when the first `pull` comes after `k` shakes, and `0`
when `pull` never comes. -/
theorem latch_reachProb (σ : Strategy LatchAct Unit) :
    (∃ k, (∀ i < k, σ (shaken i) = .shake) ∧ σ (shaken k) = .pull ∧
      reachProb latchModel σ (latchModel.start .loose) .loose = 1 - (1 / 2) ^ k) ∨
    ((∀ i, σ (shaken i) = .shake) ∧
      reachProb latchModel σ (latchModel.start .loose) .loose = 0) := by
  by_cases h : ∃ k, σ (shaken k) = .pull
  · left
    refine ⟨Nat.find h, fun i hi => ?_, Nat.find_spec h, ?_⟩
    · have := Nat.find_min h hi
      cases hc : σ (shaken i) with
      | shake => rfl
      | pull => exact absurd hc this
    · have ex := latch_exact σ (Nat.find h) 0 (fun i hi => by
        have := Nat.find_min h hi
        rw [Nat.zero_add]
        cases hc : σ (shaken i) with
        | shake => rfl
        | pull => exact absurd hc this) (by rw [Nat.zero_add]; exact Nat.find_spec h)
      have hs : latchModel.start .loose = shaken 0 := rfl
      rw [hs]
      refine le_antisymm (reachProb_le _ _ _ _ fun n => ?_) ?_
      · rw [(ex n).1]
        split_ifs
        · have : (1 / 2 : ℝ) ^ Nat.find h ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          push_cast; linarith
        · push_cast; exact le_rfl
      · have := reachFrom_le_reachProb latchModel σ (shaken 0) .loose (Nat.find h + 1)
        rw [(ex _).1, ite_eq_right (by omega)] at this
        push_cast at this; exact this
  · right
    have hall : ∀ i, σ (shaken i) = .shake := by
      intro i
      cases hc : σ (shaken i) with
      | shake => rfl
      | pull => exact absurd ⟨i, hc⟩ h
    refine ⟨hall, reachProb_eq_zero latchModel σ
      (fun h s => (∃ k, h = shaken k) ∧ (s = .loose ∨ s = .latched)) ?_ ?_ ⟨⟨0, rfl⟩, Or.inl rfl⟩⟩
    · rintro _ _ ⟨-, rfl | rfl⟩ <;> decide
    · rintro _ s ⟨⟨k, rfl⟩, hs⟩ t ht
      rw [hall] at ht ⊢
      refine ⟨⟨k + 1, rfl⟩, ?_⟩
      have := uniformModel_pos.1 ht
      rcases hs with rfl | rfl
      · simpa using this
      · right; simpa using this

/-- Limit sure and not almost sure, with four states, two actions and one observation. -/
theorem latch_limitSure_not_almostSure :
    LimitSureWin latchModel .loose ∧ ¬ AlmostSureWin latchModel .loose := by
  constructor
  · intro ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    let σ : Strategy LatchAct Unit := fun h => if h.2.length < k then .shake else .pull
    have hσ : ∀ i, σ (shaken i) = if i < k then .shake else .pull := fun i => by
      simp [σ, shaken]
    refine ⟨σ, ?_⟩
    rcases latch_reachProb σ with ⟨j, h1, h2, h3⟩ | ⟨h1, -⟩
    · have : j = k := by
        rcases lt_trichotomy j k with h | h | h
        · rw [hσ, ite_eq_left h] at h2; cases h2
        · exact h
        · have := h1 k h; rw [hσ, ite_eq_right (lt_irrefl k)] at this; cases this
      rw [h3, this]; linarith
    · have := h1 k; rw [hσ, ite_eq_right (lt_irrefl k)] at this; cases this
  · rintro ⟨σ, hσ⟩
    unfold WinsAlmostSurely at hσ
    rcases latch_reachProb σ with ⟨k, -, -, h⟩ | ⟨-, h⟩
    · rw [hσ] at h
      have : (0 : ℝ) < (1 / 2) ^ k := by positivity
      linarith
    · rw [hσ] at h; exact one_ne_zero h

/-- No smaller example: with at most three states, limit sure success is almost sure, for any
finite set of actions and any observations. -/
theorem limitSure_iff_almostSure_of_card_le_three [Fintype St] [DecidableEq St] [Finite Act]
    (M : POMDP St Act Obs) (hcard : Fintype.card St ≤ 3) (s₀ : St) :
    LimitSureWin M s₀ ↔ AlmostSureWin M s₀ := by
  classical
  refine ⟨fun H => ?_, AlmostSureWin.limitSure⟩
  have hne : Nonempty Act := by obtain ⟨σ, -⟩ := H 1 one_pos; exact ⟨σ (M.start s₀)⟩
  by_cases hs : s₀ ∈ M.T
  · exact (start_in_target M hs).2.1.2 hne
  by_cases hall : ∀ s, Leads M s
  · exact almostSureWin_of_all_lead M hall s₀
  push Not at hall
  obtain ⟨y, hy⟩ := hall
  have hdead : ∀ s, ¬ Leads M s → ∀ a t, 0 < M.δ s a t → ¬ Leads M t :=
    fun s hs a t ht h => hs (.step a ht h)
  have h0 : Leads M s₀ := by
    by_contra hc
    obtain ⟨σ, hσ⟩ := H (1 / 2) (by norm_num)
    rw [reachProb_eq_zero M σ (fun _ s => ¬ Leads M s) (fun _ s h hT => h (.target hT))
      (fun _ s h t ht => hdead s h _ t ht) hc] at hσ
    norm_num at hσ
  obtain ⟨t, htT⟩ : ∃ t, t ∈ M.T := by
    clear H hs hy
    induction h0 with
    | target h => exact ⟨_, h⟩
    | step _ _ _ ih => exact ih
  have hyT : y ∉ M.T := fun h => hy (.target h)
  have n1 : s₀ ≠ y := fun h => hy (h ▸ h0)
  have n2 : s₀ ≠ t := fun h => hs (h ▸ htT)
  have n3 : y ≠ t := fun h => hyT (h ▸ htT)
  have huniv : (univ : Finset St) = {s₀, y, t} := by
    refine (eq_of_subset_of_card_le (subset_univ _) ?_).symm
    rw [card_univ, card_eq_three.2 ⟨s₀, y, t, n1, n2, n3, rfl⟩]; exact hcard
  have hsum : ∀ f : St → ℚ, ∑ r, f r = f s₀ + f y + f t := by
    intro f
    rw [huniv, sum_insert (by simp [n1, n2]), sum_pair n3]; ring
  have hcases : ∀ r, r = s₀ ∨ r = y ∨ r = t := fun r => by
    have : r ∈ (univ : Finset St) := mem_univ r
    rw [huniv] at this; simpa using this
  by_cases hgood : ∃ a, M.δ s₀ a y = 0 ∧ 0 < M.δ s₀ a t
  · obtain ⟨a, ha0, hat⟩ := hgood
    let m : Machine Unit Act Obs := ⟨fun _ => (), fun _ => a, fun _ _ => ()⟩
    refine ⟨m.strategy, Machine.reachProb_eq_one m M (fun _ s => s ≠ y) ?_ ?_ (h := M.start s₀) n1⟩
    · rintro _ s hsy hsT r hr rfl
      rcases hcases s with rfl | rfl | rfl
      · exact absurd ha0 hr.ne'
      · exact hsy rfl
      · exact hsT htT
    · rintro _ s hsy
      rcases hcases s with rfl | rfl | rfl
      · exact .step hat (.target htT)
      · exact absurd rfl hsy
      · exact .target htT
  · exfalso
    push Not at hgood
    have := Fintype.ofFinite Act
    -- a positive lower bound for the positive probabilities of moving to the dead state
    obtain ⟨b, -, hb⟩ := exists_min_image (univ : Finset Act)
      (fun a => if M.δ s₀ a y = 0 then 1 else M.δ s₀ a y) univ_nonempty
    set c : ℚ := if M.δ s₀ b y = 0 then 1 else M.δ s₀ b y with hc
    have hle1 : ∀ s a r, M.δ s a r ≤ 1 := fun s a r => by
      rw [← M.δ_sum s a]; exact single_le_sum (fun x _ => M.δ_nonneg s a x) (mem_univ r)
    have hc0 : 0 < c := by
      rw [hc]; split_ifs with h
      · exact one_pos
      · exact (M.δ_nonneg _ _ _).lt_of_ne' h
    have hc1 : c ≤ 1 := by rw [hc]; split_ifs; exacts [le_rfl, hle1 _ _ _]
    let f : St → ℚ := fun s => if s = t then 1 else if s = y then 0 else 1 - c
    have ft : f t = 1 := by simp [f]
    have fy : f y = 0 := by simp [f, n3]
    have fs : f s₀ = 1 - c := by simp [f, n1, n2]
    have hbound : ∀ σ n, reachFrom M σ (M.start s₀) s₀ n ≤ 1 - c := by
      intro σ n
      rw [← fs]
      refine reachFrom_le_of_superharmonic M σ f ?_ ?_ ?_ n _ _
      · intro s; rcases hcases s with rfl | rfl | rfl
        · rw [fs]; linarith
        · rw [fy]
        · rw [ft]; exact zero_le_one
      · intro s hsT; rcases hcases s with rfl | rfl | rfl
        · exact absurd hsT hs
        · exact absurd hsT hyT
        · rw [ft]
      · intro s hsT a
        rw [hsum, ft, fy, fs]
        have hz : ∀ r, Leads M r → M.δ y a r = 0 := fun r hr =>
          (M.δ_nonneg y a r).eq_of_not_lt' fun h => hdead y hy a r h hr
        rcases hcases s with rfl | rfl | rfl
        · rw [fs]
          have h1 := M.δ_sum s a
          rw [hsum] at h1
          have hmin := hb a (mem_univ a)
          have n0 := M.δ_nonneg s a s
          by_cases hy0 : M.δ s a y = 0
          · have ht0 : M.δ s a t = 0 := le_antisymm (hgood a hy0) (M.δ_nonneg _ _ _)
            rw [ht0]; nlinarith [hle1 s a s]
          · rw [ite_eq_right hy0] at hmin
            nlinarith
        · rw [fy, hz _ h0, hz _ (.target htT)]; simp
        · exact absurd htT hsT
    obtain ⟨σ, hσ⟩ := H ((c : ℝ) / 2) (by have : (0 : ℝ) < c := by exact_mod_cast hc0
                                          linarith)
    have := hσ.trans (reachProb_le M σ _ s₀ (c := ((1 - c : ℚ) : ℝ)) fun n => by
      exact_mod_cast hbound σ n)
    push_cast at this
    have h' : (0 : ℝ) < c := by exact_mod_cast hc0
    linarith

/-! ## 16. A set of states without a common strategy -/

inductive Side | left | right | won | lost
  deriving DecidableEq, Repr

instance : Fintype Side := ⟨{.left, .right, .won, .lost}, fun x => by cases x <;> decide⟩

/-- Nothing is observed. The action `true` wins from `left` and loses from `right`, and the other
way round for `false`. -/
def sideModel : POMDP Side Bool Unit :=
  uniformModel (fun _ => ()) (fun s a => match s, a with
    | .left, true => {.won}
    | .left, false => {.lost}
    | .right, true => {.lost}
    | .right, false => {.won}
    | .won, _ => {.won}
    | .lost, _ => {.lost})
    (by decide) {.won} (by decide)

theorem side_sum_le (σ : Strategy Bool Unit) (h : Hist Bool Unit) :
    reachProb sideModel σ h .left + reachProb sideModel σ h .right = 1 := by
  have lost0 : ∀ h, reachProb sideModel σ h .lost = 0 := fun h => by
    refine reachProb_eq_zero sideModel σ (fun _ s => s = .lost) ?_ ?_ rfl
    · rintro _ _ rfl; decide
    · rintro h s rfl t ht; simpa using uniformModel_pos.1 ht
  have won1 : ∀ h, reachProb sideModel σ h .won = 1 := fun h =>
    le_antisymm (reachProb_le_one _ _ _ _) (by
      have := reachFrom_le_reachProb sideModel σ h .won 0
      rwa [reachFrom_of_mem _ _ _ (by decide), Rat.cast_one] at this)
  have step : ∀ s t, s ∉ sideModel.T → sideModel.δ s (σ h) t = 1 →
      reachProb sideModel σ h s = reachProb sideModel σ (h.snoc (σ h) ()) t := by
    intro s t hs h1
    refine le_antisymm (reachProb_le _ _ _ _ fun n => ?_) (reachProb_le _ _ _ _ fun n => ?_)
    · refine le_trans ?_ (reachFrom_le_reachProb sideModel σ (h.snoc (σ h) ()) t n)
      have := reachFrom_le_succ sideModel σ n h s
      rw [reachFrom_one_outcome _ _ _ hs h1] at this; exact_mod_cast this
    · refine le_trans ?_ (reachFrom_le_reachProb sideModel σ h s (n + 1))
      rw [reachFrom_one_outcome _ _ _ hs h1]
  cases ha : σ h with
  | true =>
    rw [step .left .won (by decide) (by rw [ha]; decide +kernel),
      step .right .lost (by decide) (by rw [ha]; decide +kernel), lost0, won1]; norm_num
  | false =>
    rw [step .left .lost (by decide) (by rw [ha]; decide +kernel),
      step .right .won (by decide) (by rw [ha]; decide +kernel), lost0, won1]; norm_num

/-- From each of the two states there is a strategy that succeeds surely. Every common strategy has
success probabilities that add up to one, so none succeeds from both, not even limit surely. -/
theorem each_wins_no_common :
    SureWin sideModel .left ∧ SureWin sideModel .right ∧
      (∀ σ, reachProb sideModel σ (sideModel.start .left) .left +
        reachProb sideModel σ (sideModel.start .right) .right = 1) ∧
      ¬ ∃ σ h, CommonWin sideModel ∅ σ h {.left, .right} := by
  have win : ∀ (s : Side) (a : Bool), s ∉ sideModel.T → sideModel.δ s a .won = 1 →
      SureWin sideModel s := fun s a hs h1 =>
    (sureWin_iff_bounded _ _).2 ⟨fun _ => a, 1, by
      rw [reachWithin, reachFrom_one_outcome _ _ _ hs h1, reachFrom_of_mem _ _ _ (by decide)]⟩
  refine ⟨win _ true (by decide) (by decide +kernel), win _ false (by decide) (by decide +kernel),
    fun σ => side_sum_le σ _, ?_⟩
  rintro ⟨σ, h, H⟩
  have h1 := (H .left (by decide)).2
  have h2 := (H .right (by decide)).2
  have := side_sum_le σ h
  rw [h1, h2] at this; norm_num at this

/-! ## 17. Limit sure success depends on the probabilities -/

inductive Sig | idle | left | right | won | lost
  deriving DecidableEq, Repr

instance : Fintype Sig :=
  ⟨{.idle, .left, .right, .won, .lost}, fun x => by cases x <;> decide⟩

inductive SigAct | look | guess
  deriving DecidableEq, Repr

instance : Fintype SigAct := ⟨{.look, .guess}, fun x => by cases x <;> decide⟩

theorem sig_sum (f : Sig → ℚ) :
    ∑ t, f t = f .idle + f .left + f .right + f .won + f .lost := by
  rw [show (univ : Finset Sig) = {.idle, .left, .right, .won, .lost} from rfl,
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
  ring

/-- Transition probabilities. From `idle`, `look` picks a side with probability 1/2 each. On the left
a further `look` keeps the side with probability `p`, on the right with probability `1 - p`, and it
returns to `idle` otherwise. `guess` wins on the left and loses for ever on the right. -/
def sigProb (p : ℚ) : Sig → SigAct → Sig → ℚ
  | .idle, .look, .left => 1 / 2
  | .idle, .look, .right => 1 / 2
  | .idle, .guess, .idle => 1
  | .left, .look, .left => p
  | .left, .look, .idle => 1 - p
  | .right, .look, .right => 1 - p
  | .right, .look, .idle => p
  | .left, .guess, .won => 1
  | .right, .guess, .lost => 1
  | .won, _, .won => 1
  | .lost, _, .lost => 1
  | _, _, _ => 0

/-- The observation tells `idle`, `won` and `lost` apart, and does not tell the side. -/
def sigObs : Sig → Fin 3
  | .idle => 0
  | .left | .right => 1
  | .won | .lost => 2

def sigModel (p : ℚ) (h0 : 0 < p) (h1 : p < 1) : POMDP Sig SigAct (Fin 3) where
  obs := sigObs
  δ := sigProb p
  δ_nonneg := fun s a t => by
    cases s <;> cases a <;> cases t <;> simp only [sigProb] <;> linarith
  δ_sum := fun s a => by
    rw [sig_sum]; cases s <;> cases a <;> simp only [sigProb] <;> ring
  T := {.won}
  T_stays := fun s hs a t ht => by
    rw [mem_singleton] at hs ⊢; subst hs
    cases t <;> simp [sigProb] at ht ⊢

theorem sig_sameZeros {p q : ℚ} (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1) :
    SameZeros (sigModel p hp hp') (sigModel q hq hq') := by
  refine ⟨rfl, rfl, fun s a t => ?_⟩
  have e1 := hp.ne'
  have e2 := hq.ne'
  have e3 : 1 - p ≠ 0 := (sub_pos.2 hp').ne'
  have e4 : 1 - q ≠ 0 := (sub_pos.2 hq').ne'
  cases s <;> cases a <;> cases t <;> simp [sigModel, sigProb, e1, e2, e3, e4]

section SigBounds
variable {p : ℚ} (h0 : 0 < p) (h1 : p < 1)

/-- If `p ≤ 1/2`, looking never favours the left side: no strategy succeeds with probability above
one half. -/
theorem sig_upper (hp : p ≤ 1 / 2) (σ : Strategy SigAct (Fin 3)) (n : ℕ) :
    (∀ h, reachFrom (sigModel p h0 h1) σ h .idle n ≤ 1 / 2) ∧
    (∀ h (c : ℚ), 0 ≤ c → c ≤ 1 → c * reachFrom (sigModel p h0 h1) σ h .left n +
      reachFrom (sigModel p h0 h1) σ h .right n ≤ (1 + c) / 2) := by
  have hi : Sig.idle ∉ (sigModel p h0 h1).T := by simp [sigModel]
  have hl : Sig.left ∉ (sigModel p h0 h1).T := by simp [sigModel]
  have hr : Sig.right ∉ (sigModel p h0 h1).T := by simp [sigModel]
  have hw : Sig.won ∈ (sigModel p h0 h1).T := by simp [sigModel]
  have lost0 : ∀ h n, reachFrom (sigModel p h0 h1) σ h .lost n = 0 := fun h n => by
    refine reachFrom_eq_zero _ σ (fun _ s => s = .lost) ?_ ?_ n h _ rfl
    · rintro _ _ rfl; simp [sigModel]
    · rintro h s rfl t ht; cases t <;> simp [sigModel, sigProb] at ht ⊢
  induction n with
  | zero =>
    refine ⟨fun h => ?_, fun h c hc _ => ?_⟩
    · rw [reachFrom_zero _ _ _ hi]; norm_num
    · rw [reachFrom_zero _ _ _ hl, reachFrom_zero _ _ _ hr]; linarith
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    constructor
    · intro h
      rw [reachFrom_succ _ _ _ hi, sig_sum]
      cases ha : σ h with
      | look =>
        have := ih2 (h.snoc .look 1) 1 zero_le_one le_rfl
        simp only [sigModel, sigProb, sigObs] at this ⊢
        linarith
      | guess =>
        have := ih1 (h.snoc .guess 0)
        simp only [sigModel, sigProb, sigObs] at this ⊢
        linarith
    · intro h c hc hc1
      rw [reachFrom_succ _ _ _ hl, reachFrom_succ _ _ _ hr, sig_sum, sig_sum]
      cases ha : σ h with
      | look =>
        have hq : 0 < 1 - p := by linarith
        have i1 := ih1 (h.snoc .look 0)
        have i2 := ih2 (h.snoc .look 1) (c * p / (1 - p)) (by positivity)
          (by rw [div_le_one hq]; nlinarith)
        have i3 := mul_le_mul_of_nonneg_left i2 hq.le
        have e : (1 - p) * ((1 + c * p / (1 - p)) / 2) = ((1 - p) + c * p) / 2 := by
          field_simp
        have e' : ∀ L R : ℚ, (1 - p) * (c * p / (1 - p) * L + R) = c * p * L + (1 - p) * R := by
          intro L R; field_simp
        rw [e, e'] at i3
        have i4 := mul_le_mul_of_nonneg_left i1 (by nlinarith : 0 ≤ c * (1 - p) + p)
        simp only [sigModel, sigProb, sigObs] at i3 i4 ⊢
        linarith
      | guess =>
        rw [reachFrom_of_mem _ _ _ hw, lost0]
        simp only [sigModel, sigProb]
        linarith

/-- Look until the side has been kept `k` times in a row, then guess. The memory counts the looks
that remain. -/
def sigMachine (k : ℕ) : Machine ℕ SigAct (Fin 3) where
  init := fun _ => k + 1
  act := fun j => if j = 0 then .guess else .look
  upd := fun j o => if o = 0 then k + 1 else j - 1

theorem sig_lower_block (k : ℕ) (n : ℕ) (x : ℚ)
    (hx : ∀ h, (sigMachine k).run h = k + 1 →
      x ≤ reachFrom (sigModel p h0 h1) (sigMachine k).strategy h .idle n) (j : ℕ) :
    ∀ h, (sigMachine k).run h = j →
      p ^ j + (1 - p ^ j) * x ≤
        reachFrom (sigModel p h0 h1) (sigMachine k).strategy h .left (n + j + 1) ∧
      (1 - (1 - p) ^ j) * x ≤
        reachFrom (sigModel p h0 h1) (sigMachine k).strategy h .right (n + j + 1) := by
  have hl : Sig.left ∉ (sigModel p h0 h1).T := by simp [sigModel]
  have hr : Sig.right ∉ (sigModel p h0 h1).T := by simp [sigModel]
  have hw : Sig.won ∈ (sigModel p h0 h1).T := by simp [sigModel]
  induction j with
  | zero =>
    intro h hh
    have ha : (sigMachine k).strategy h = .guess := by rw [Machine.strategy, hh]; simp [sigMachine]
    rw [reachFrom_succ _ _ _ hl, sig_sum, ha, reachFrom_of_mem _ _ _ hw]
    constructor
    · simp [sigModel, sigProb]
    · simpa using reachFrom_nonneg _ _ _ _ _
  | succ j ih =>
    intro h hh
    have ha : (sigMachine k).strategy h = .look := by rw [Machine.strategy, hh]; simp [sigMachine]
    have r0 : (sigMachine k).run (h.snoc .look 0) = k + 1 := by
      rw [Machine.run_snoc]; simp [sigMachine]
    have r1 : (sigMachine k).run (h.snoc .look 1) = j := by
      rw [Machine.run_snoc, hh]; simp [sigMachine]
    obtain ⟨i1, i2⟩ := ih _ r1
    have i3 := (hx _ r0).trans (reachFrom_mono _ _ _ _ (by omega : n ≤ n + j + 1))
    have hq : 0 < 1 - p := by linarith
    rw [show n + (j + 1) + 1 = (n + j + 1) + 1 by ring, reachFrom_succ _ _ _ hl,
      reachFrom_succ _ _ _ hr, sig_sum, sig_sum, ha]
    have a1 := mul_le_mul_of_nonneg_left i1 h0.le
    have a2 := mul_le_mul_of_nonneg_left i2 hq.le
    have a3 := mul_le_mul_of_nonneg_left i3 h0.le
    have a4 := mul_le_mul_of_nonneg_left i3 hq.le
    simp only [sigModel, sigProb, sigObs] at a1 a2 a3 a4 ⊢
    constructor
    · rw [pow_succ]; linarith
    · rw [pow_succ]; linarith

/-- After `m` rounds the success probability from `idle` is at least the share of the left side
among decided rounds, times one minus a geometric term. -/
theorem sig_lower (k m : ℕ) :
    ∀ h, (sigMachine k).run h = k + 1 →
      p ^ k / (p ^ k + (1 - p) ^ k) * (1 - (1 - (p ^ k + (1 - p) ^ k) / 2) ^ m) ≤
        reachFrom (sigModel p h0 h1) (sigMachine k).strategy h .idle (m * (k + 2)) := by
  have hi : Sig.idle ∉ (sigModel p h0 h1).T := by simp [sigModel]
  have hq : 0 < 1 - p := by linarith
  have hP : 0 < p ^ k := pow_pos h0 k
  have hQ : 0 < (1 - p) ^ k := pow_pos hq k
  have hP1 : p ^ k ≤ 1 := pow_le_one₀ h0.le h1.le
  have hQ1 : (1 - p) ^ k ≤ 1 := pow_le_one₀ hq.le (by linarith)
  induction m with
  | zero => intro h _; simp [reachFrom_nonneg]
  | succ m ih =>
    intro h hh
    set x := p ^ k / (p ^ k + (1 - p) ^ k) * (1 - (1 - (p ^ k + (1 - p) ^ k) / 2) ^ m) with hx
    have ha : (sigMachine k).strategy h = .look := by rw [Machine.strategy, hh]; simp [sigMachine]
    have r1 : (sigMachine k).run (h.snoc .look 1) = k := by
      rw [Machine.run_snoc, hh]; simp [sigMachine]
    obtain ⟨i1, i2⟩ := sig_lower_block h0 h1 k (m * (k + 2)) x ih k _ r1
    rw [show (m + 1) * (k + 2) = (m * (k + 2) + k + 1) + 1 by ring, reachFrom_succ _ _ _ hi,
      sig_sum, ha]
    have e : p ^ k / (p ^ k + (1 - p) ^ k) * (1 - (1 - (p ^ k + (1 - p) ^ k) / 2) ^ (m + 1)) =
        1 / 2 * (p ^ k + (1 - p ^ k) * x) + 1 / 2 * ((1 - (1 - p) ^ k) * x) := by
      rw [hx, pow_succ]; field_simp; ring
    rw [e]
    simp only [sigModel, sigProb, sigObs] at i1 i2 ⊢
    linarith

/-- The threshold: success is limit sure exactly when `p > 1/2`. -/
theorem sig_limitSure_iff : LimitSureWin (sigModel p h0 h1) .idle ↔ 1 / 2 < p := by
  constructor
  · intro H
    by_contra hp
    obtain ⟨σ, n, hn⟩ := (limitSureWin_iff _ _).1 H (1 / 2) (by norm_num)
    have := (sig_upper h0 h1 (not_lt.1 hp) σ n).1 ((sigModel p h0 h1).start .idle)
    rw [reachWithin] at hn; linarith
  · intro hp
    rw [limitSureWin_iff]
    intro ε hε
    have hq : 0 < 1 - p := by linarith
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < ε / 2)
      ((div_lt_one h0).2 (by linarith) : (1 - p) / p < 1)
    have hP : 0 < p ^ k := pow_pos h0 k
    have hQ : 0 < (1 - p) ^ k := pow_pos hq k
    have hP1 : p ^ k ≤ 1 := pow_le_one₀ h0.le h1.le
    have hQ1 : (1 - p) ^ k ≤ 1 := pow_le_one₀ hq.le (by linarith)
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < ε / 2)
      (by linarith : 1 - (p ^ k + (1 - p) ^ k) / 2 < 1)
    refine ⟨(sigMachine k).strategy, m * (k + 2), lt_of_lt_of_le ?_ (sig_lower h0 h1 k m _ rfl)⟩
    set r := (1 - (p ^ k + (1 - p) ^ k) / 2) ^ m
    have hr0 : 0 ≤ r := pow_nonneg (by linarith) _
    have hc : 1 - ε / 2 < p ^ k / (p ^ k + (1 - p) ^ k) := by
      rw [div_pow, div_lt_iff₀ hP] at hk
      rw [lt_div_iff₀ (by linarith)]
      nlinarith
    have hc1 : p ^ k / (p ^ k + (1 - p) ^ k) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith

end SigBounds

/-- Converse question: limit sure success does not depend only on which probabilities are zero. -/
theorem limitSure_depends_on_probabilities :
    ∃ M M' : POMDP Sig SigAct (Fin 3), SameZeros M M' ∧ LimitSureWin M .idle ∧
      ¬ LimitSureWin M' .idle ∧ ¬ AlmostSureWin M .idle := by
  refine ⟨sigModel (2 / 3) (by norm_num) (by norm_num), sigModel (1 / 2) (by norm_num) (by norm_num),
    sig_sameZeros _ _ _ _, (sig_limitSure_iff _ _).2 (by norm_num), fun h => ?_, fun h => ?_⟩
  · exact absurd ((sig_limitSure_iff _ _).1 h) (by norm_num)
  · have := (almostSureWin_congr (sig_sameZeros (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) : SameZeros _ (sigModel (1 / 2) (by norm_num) (by norm_num))) .idle).1 h
    exact absurd ((sig_limitSure_iff _ _).1 this.limitSure) (by norm_num)

/-! ## 18. One fixed strategy with infinite memory depends on the probabilities -/

inductive Coin | heads | tails | won
  deriving DecidableEq, Repr

instance : Fintype Coin := ⟨{.heads, .tails, .won}, fun x => by cases x <;> decide⟩

inductive CoinAct | flip | cash
  deriving DecidableEq, Repr

instance : Fintype CoinAct := ⟨{.flip, .cash}, fun x => by cases x <;> decide⟩

theorem coin_sum (f : Coin → ℚ) : ∑ t, f t = f .heads + f .tails + f .won := by
  rw [show (univ : Finset Coin) = {.heads, .tails, .won} from rfl,
    sum_insert (by decide), sum_pair (by decide)]
  ring

def coinProb (p : ℚ) : Coin → CoinAct → Coin → ℚ
  | .won, _, .won => 1
  | .won, _, _ => 0
  | _, .cash, .won => 1
  | _, .cash, _ => 0
  | _, .flip, .heads => p
  | _, .flip, .tails => 1 - p
  | _, .flip, .won => 0

/-- A coin with probability `p` for heads. The coin is seen. `cash` wins at any time. -/
def coinModel (p : ℚ) (h0 : 0 < p) (h1 : p < 1) : POMDP Coin CoinAct Coin where
  obs := id
  δ := coinProb p
  δ_nonneg := fun s a t => by
    cases s <;> cases a <;> cases t <;> simp only [coinProb] <;> linarith
  δ_sum := fun s a => by
    rw [coin_sum]; cases s <;> cases a <;> simp only [coinProb] <;> ring
  T := {.won}
  T_stays := fun s hs a t ht => by
    rw [mem_singleton] at hs ⊢; subst hs
    cases t <;> simp [coinProb] at ht ⊢

/-- Flip until tails lead heads by one, then cash. The memory is a counter without a bound. -/
def leadMachine : Machine ℕ CoinAct Coin where
  init := fun _ => 1
  act := fun c => if c = 0 then .cash else .flip
  upd := fun c o => if o = .heads then c + 1 else c - 1

theorem coin_step {p : ℚ} (h0 : 0 < p) (h1 : p < 1) {h : Hist CoinAct Coin} {s : Coin}
    (hs : s ≠ .won) (n : ℕ) :
    (leadMachine.run h = 0 → reachFrom (coinModel p h0 h1) leadMachine.strategy h s (n + 1) = 1) ∧
    (∀ c, leadMachine.run h = c + 1 → ∃ h₁ h₂, leadMachine.run h₁ = c + 2 ∧ leadMachine.run h₂ = c ∧
      reachFrom (coinModel p h0 h1) leadMachine.strategy h s (n + 1) =
        p * reachFrom (coinModel p h0 h1) leadMachine.strategy h₁ .heads n +
        (1 - p) * reachFrom (coinModel p h0 h1) leadMachine.strategy h₂ .tails n) := by
  have hsT : s ∉ (coinModel p h0 h1).T := by simpa [coinModel] using hs
  have hw : Coin.won ∈ (coinModel p h0 h1).T := by simp [coinModel]
  constructor
  · intro hc
    have ha : leadMachine.strategy h = .cash := by rw [Machine.strategy, hc]; simp [leadMachine]
    rw [reachFrom_succ _ _ _ hsT, coin_sum, ha, reachFrom_of_mem _ _ _ hw]
    cases s <;> simp [coinModel, coinProb] at hs ⊢
  · intro c hc
    have ha : leadMachine.strategy h = .flip := by rw [Machine.strategy, hc]; simp [leadMachine]
    refine ⟨h.snoc .flip .heads, h.snoc .flip .tails, ?_, ?_, ?_⟩
    · rw [Machine.run_snoc, hc]; simp [leadMachine]
    · rw [Machine.run_snoc, hc]; simp [leadMachine]
    · rw [reachFrom_succ _ _ _ hsT, coin_sum, ha]
      cases s <;> simp [coinModel, coinProb] at hs ⊢

/-- The same strategy wins almost surely when heads have probability 1/3, and with probability at
most 1/2 when heads have probability 2/3. The two models have the same zero probabilities. -/
theorem fixed_strategy_depends_on_probabilities :
    ∃ (M M' : POMDP Coin CoinAct Coin) (σ : Strategy CoinAct Coin), SameZeros M M' ∧
      WinsAlmostSurely M σ .heads ∧ reachProb M' σ (M'.start .heads) .heads ≤ 1 / 2 := by
  have a0 : (0 : ℚ) < 1 / 3 := by norm_num
  have a1 : (1 / 3 : ℚ) < 1 := by norm_num
  have b0 : (0 : ℚ) < 2 / 3 := by norm_num
  have b1 : (2 / 3 : ℚ) < 1 := by norm_num
  refine ⟨coinModel (1 / 3) a0 a1, coinModel (2 / 3) b0 b1, leadMachine.strategy, ?_, ?_, ?_⟩
  · refine ⟨rfl, rfl, fun s a t => ?_⟩
    cases s <;> cases a <;> cases t <;> norm_num [coinModel, coinProb]
  · have key : ∀ (n : ℕ) h s, s ≠ .won →
        n * (1 - reachFrom (coinModel (1 / 3) a0 a1) leadMachine.strategy h s (n + 1)) ≤
          3 * leadMachine.run h := by
      intro n
      induction n with
      | zero => intro h s _; simp
      | succ n ih =>
        intro h s hs
        rcases hc : leadMachine.run h with _ | c
        · rw [(coin_step a0 a1 hs (n + 1)).1 hc]; simp
        · obtain ⟨h₁, h₂, r1, r2, e⟩ := (coin_step a0 a1 hs (n + 1)).2 c hc
          have i1 := ih h₁ .heads (by decide)
          have i2 := ih h₂ .tails (by decide)
          have n1 := reachFrom_nonneg (coinModel (1 / 3) a0 a1) leadMachine.strategy h s (n + 1 + 1)
          rw [r1] at i1; rw [r2] at i2
          have : ((n + 1 : ℕ) : ℚ) * (1 - reachFrom (coinModel (1 / 3) a0 a1) leadMachine.strategy h s
              (n + 1 + 1)) ≤ n * (1 - reachFrom (coinModel (1 / 3) a0 a1) leadMachine.strategy h s
              (n + 1 + 1)) + 1 := by push_cast; linarith
          refine this.trans ?_
          rw [e]; push_cast at i1 i2 ⊢; linarith
    refine (reachProb_eq_one_iff _ _ _ _).2 fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (3 / ε)
    have hn0 : (0 : ℚ) < n := (by positivity : (0 : ℚ) < 3 / ε).trans hn
    refine ⟨n + 1, ?_⟩
    have := key n ((coinModel (1 / 3) a0 a1).start .heads) .heads (by decide)
    rw [show leadMachine.run ((coinModel (1 / 3) a0 a1).start .heads) = 1 from rfl] at this
    rw [div_lt_iff₀ hε] at hn
    by_contra hc
    have h2 := mul_le_mul_of_nonneg_left (by linarith [not_lt.1 hc] : ε ≤ 1 - reachFrom
      (coinModel (1 / 3) a0 a1) leadMachine.strategy ((coinModel (1 / 3) a0 a1).start .heads) .heads
      (n + 1)) hn0.le
    push_cast at this
    linarith
  · have key : ∀ (n : ℕ) h s, s ≠ .won →
        reachFrom (coinModel (2 / 3) b0 b1) leadMachine.strategy h s n ≤
          (1 / 2) ^ leadMachine.run h := by
      intro n
      induction n with
      | zero =>
        intro h s hs
        rw [reachFrom_zero _ _ _ (by simpa [coinModel] using hs)]; positivity
      | succ n ih =>
        intro h s hs
        rcases hc : leadMachine.run h with _ | c
        · rw [(coin_step b0 b1 hs n).1 hc]; simp
        · obtain ⟨h₁, h₂, r1, r2, e⟩ := (coin_step b0 b1 hs n).2 c hc
          have i1 := ih h₁ .heads (by decide)
          have i2 := ih h₂ .tails (by decide)
          rw [r1] at i1; rw [r2] at i2
          rw [e, pow_succ]
          rw [pow_add] at i1
          linarith
    refine reachProb_le _ _ _ _ fun n => ?_
    have := key n ((coinModel (2 / 3) b0 b1).start .heads) .heads (by decide)
    rw [show leadMachine.run ((coinModel (2 / 3) b0 b1).start .heads) = 1 from rfl, pow_one] at this
    exact ((Rat.cast_le (K := ℝ)).2 this).trans (by norm_num)

/-! ## 19. An exponential lower bound on memory (target 4)

The player sees `n` random bits. Without a signal, the environment stores one position and the bit
shown there, then keeps showing random bits, and later asks for the stored bit by its position. A
wrong answer loses for ever. -/

inductive Quiz (n : ℕ)
  | walk (j : Fin (n + 1)) (c : Bool)
  | hold (i : Fin n) (b c : Bool)
  | ask (i : Fin n) (b : Bool)
  | won
  | lost
  deriving DecidableEq

inductive QuizObs (n : ℕ)
  | bit (c : Bool)
  | query (i : Fin n)
  | over
  deriving DecidableEq

def quizEquiv (n : ℕ) :
    Quiz n ≃ (Fin (n + 1) × Bool) ⊕ (Fin n × Bool × Bool) ⊕ (Fin n × Bool) ⊕ Bool where
  toFun
    | .walk j c => .inl (j, c)
    | .hold i b c => .inr (.inl (i, b, c))
    | .ask i b => .inr (.inr (.inl (i, b)))
    | .won => .inr (.inr (.inr true))
    | .lost => .inr (.inr (.inr false))
  invFun
    | .inl (j, c) => .walk j c
    | .inr (.inl (i, b, c)) => .hold i b c
    | .inr (.inr (.inl (i, b))) => .ask i b
    | .inr (.inr (.inr true)) => .won
    | .inr (.inr (.inr false)) => .lost
  left_inv := by rintro (_ | _ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _ | _) <;> rfl

instance (n : ℕ) : Fintype (Quiz n) := Fintype.ofEquiv _ (quizEquiv n).symm

/-- The number of states is linear in `n`. -/
theorem card_quiz (n : ℕ) : Fintype.card (Quiz n) = 8 * n + 4 := by
  rw [Fintype.card_congr (quizEquiv n)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

def quizObs {n : ℕ} : Quiz n → QuizObs n
  | .walk _ c => .bit c
  | .hold _ _ c => .bit c
  | .ask i _ => .query i
  | .won => .over
  | .lost => .over

def quizSucc {n : ℕ} : Quiz n → Bool → Finset (Quiz n)
  | .walk j _, _ =>
    if h : j.1 < n then
      {.walk ⟨j.1 + 1, by omega⟩ true, .walk ⟨j.1 + 1, by omega⟩ false,
        .hold ⟨j.1, h⟩ true true, .hold ⟨j.1, h⟩ false false}
    else {.won}
  | .hold i b _, _ => {.hold i b true, .hold i b false, .ask i b}
  | .ask _ b, g => if g = b then {.won} else {.lost}
  | .won, _ => {.won}
  | .lost, _ => {.lost}

/-- The family. The answer to a question is the action; at all other times it has no effect. -/
def memoryFamily (n : ℕ) : POMDP (Quiz n) Bool (QuizObs n) :=
  uniformModel quizObs quizSucc
    (by
      intro s a
      cases s <;> simp only [quizSucc] <;> (try split_ifs) <;> simp)
    {.won} (by simp [quizSucc])

def quizStart (n : ℕ) : Quiz n := .walk 0 false

theorem quiz_pos {n : ℕ} {s : Quiz n} {a : Bool} {t : Quiz n} :
    0 < (memoryFamily n).δ s a t ↔ t ∈ quizSucc s a := uniformModel_pos

/-- Memory of the winning machine: how many bits were recorded, the record, the last question. -/
abbrev QuizMem (n : ℕ) := Fin (n + 1) × (Fin n → Bool) × Option (Fin n)

def quizMachine (n : ℕ) : Machine (QuizMem n) Bool (QuizObs n) where
  init := fun _ => (0, fun _ => false, none)
  act := fun q => match q.2.2 with
    | some i => q.2.1 i
    | none => false
  upd := fun q o => match o with
    | .bit c =>
      if h : q.1.1 < n then (⟨q.1.1 + 1, by omega⟩, Function.update q.2.1 ⟨q.1.1, h⟩ c, none)
      else (q.1, q.2.1, none)
    | .query i => (q.1, q.2.1, some i)
    | .over => q

/-- What the memory knows in each state that occurs. -/
def QuizInv {n : ℕ} (q : QuizMem n) : Quiz n → Prop
  | .walk j _ => q.1 = j
  | .hold i b _ => i.1 < q.1.1 ∧ q.2.1 i = b
  | .ask i b => q.2.1 i = b ∧ q.2.2 = some i
  | .won => True
  | .lost => False

theorem quizInv_step {n : ℕ} (q : QuizMem n) (s t : Quiz n) (hq : QuizInv q s)
    (ht : t ∈ quizSucc s ((quizMachine n).act q)) :
    QuizInv ((quizMachine n).upd q (quizObs t)) t := by
  cases s with
  | walk j c =>
    obtain rfl : q.1 = j := hq
    simp only [quizSucc] at ht
    split_ifs at ht with h
    · simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> simp [quizMachine, quizObs, QuizInv, h]
    · rw [mem_singleton] at ht; subst ht; trivial
  | hold i b c =>
    obtain ⟨h1, h2⟩ := hq
    simp only [quizSucc, mem_insert, mem_singleton] at ht
    have hold : ∀ c', QuizInv ((quizMachine n).upd q (.bit c')) (.hold i b c') := by
      intro c'
      simp only [quizMachine]
      split_ifs with h
      · have hne : i ≠ ⟨q.1.1, h⟩ := fun e => by rw [e] at h1; exact lt_irrefl _ h1
        exact ⟨Nat.lt_succ_of_lt h1, by simpa [Function.update_of_ne hne] using h2⟩
      · exact ⟨h1, h2⟩
    rcases ht with rfl | rfl | rfl
    · exact hold true
    · exact hold false
    · exact ⟨h2, rfl⟩
  | ask i b =>
    obtain ⟨h1, h2⟩ := hq
    have ha : (quizMachine n).act q = b := by simp [quizMachine, h2, h1]
    rw [ha] at ht
    simp only [quizSucc, ite_true, mem_singleton] at ht
    subst ht; trivial
  | won => simp only [quizSucc, mem_singleton] at ht; subst ht; trivial
  | lost => exact hq.elim

theorem quiz_canHit {n : ℕ} (q : QuizMem n) (s : Quiz n) (hq : QuizInv q s) :
    (quizMachine n).CanHit (memoryFamily n) q s := by
  have hwon : ∀ q, (quizMachine n).CanHit (memoryFamily n) q .won :=
    fun q => .target (by simp [memoryFamily, uniformModel])
  have hask : ∀ q i b, QuizInv q (.ask i b) → (quizMachine n).CanHit (memoryFamily n) q (.ask i b) := by
    rintro q i b ⟨h1, h2⟩
    have ha : (quizMachine n).act q = b := by simp [quizMachine, h2, h1]
    exact .step (t := .won) (quiz_pos.2 (by simp [quizSucc, ha])) (hwon _)
  have hhold : ∀ q i b c, QuizInv q (.hold i b c) →
      (quizMachine n).CanHit (memoryFamily n) q (.hold i b c) := by
    intro q i b c h
    have ht : Quiz.ask i b ∈ quizSucc (.hold i b c) ((quizMachine n).act q) := by simp [quizSucc]
    exact .step (quiz_pos.2 ht) (hask _ _ _ (quizInv_step q _ _ h ht))
  cases s with
  | walk j c =>
    by_cases h : j.1 < n
    · have ht : Quiz.hold ⟨j.1, h⟩ true true ∈ quizSucc (.walk j c) ((quizMachine n).act q) := by
        simp [quizSucc, h]
      exact .step (quiz_pos.2 ht) (hhold _ _ _ _ (quizInv_step q _ _ hq ht))
    · exact .step (t := .won) (quiz_pos.2 (by simp [quizSucc, h])) (hwon _)
  | hold i b c => exact hhold _ _ _ _ hq
  | ask i b => exact hask _ _ _ hq
  | won => exact hwon _
  | lost => exact hq.elim

/-- Every model of the family is won almost surely, so the lower bound is not empty. -/
theorem memoryFamily_wins (n : ℕ) : AlmostSureWin (memoryFamily n) (quizStart n) :=
  ⟨_, Machine.reachProb_eq_one (quizMachine n) (memoryFamily n) QuizInv
    (fun q s hq _ t ht => quizInv_step q s t hq (quiz_pos.1 ht)) (fun q s => quiz_canHit q s)
    (h := (memoryFamily n).start (quizStart n)) rfl⟩

/-- The memory of `m` after the first `k` bits of `x`. -/
def afterBits {n : ℕ} {Q : Type x} (m : Machine Q Bool (QuizObs n)) (y : Fin n → Bool) : ℕ → Q
  | 0 => m.init (.bit false)
  | k + 1 => m.upd (afterBits m y k) (.bit (if h : k < n then y ⟨k, h⟩ else false))

theorem quiz_reaches {n : ℕ} {Q : Type x} (m : Machine Q Bool (QuizObs n)) (y : Fin n → Bool)
    (k : ℕ) (hk : k ≤ n) :
    let R := m.Reaches (memoryFamily n) (m.init ((memoryFamily n).obs (quizStart n))) (quizStart n)
    (∃ c, R (afterBits m y k) (.walk ⟨k, Nat.lt_succ_of_le hk⟩ c)) ∧
      ∀ i : Fin n, i.1 < k → ∃ c, R (afterBits m y k) (.hold i (y i) c) := by
  intro R
  induction k with
  | zero => exact ⟨⟨false, .refl⟩, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨⟨c, hc⟩, h2⟩ := ih (by omega)
    have hk' : k < n := hk
    have hb : afterBits m y (k + 1) = m.upd (afterBits m y k) (.bit (y ⟨k, hk'⟩)) := by
      simp [afterBits, hk']
    rw [hb]
    refine ⟨⟨y ⟨k, hk'⟩, .step hc (t := Quiz.walk ⟨k + 1, Nat.lt_succ_of_le hk⟩ (y ⟨k, hk'⟩))
      (quiz_pos.2 ?_)⟩, fun i hi => ?_⟩
    · simp only [quizSucc, dite_eq_left hk']; cases y ⟨k, hk'⟩ <;> simp
    · refine ⟨y ⟨k, hk'⟩, ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · obtain ⟨c', hc'⟩ := h2 i h
        refine .step hc' (t := Quiz.hold i (y i) (y ⟨k, hk'⟩)) (quiz_pos.2 ?_)
        simp only [quizSucc]; cases y ⟨k, hk'⟩ <;> simp
      · obtain rfl : i = ⟨k, hk'⟩ := Fin.ext h
        refine .step hc (t := Quiz.hold ⟨k, hk'⟩ (y ⟨k, hk'⟩) (y ⟨k, hk'⟩)) (quiz_pos.2 ?_)
        simp only [quizSucc, dite_eq_left hk']; cases y ⟨k, hk'⟩ <;> simp

/-- Every machine that wins the `n`-th model almost surely has at least `2 ^ n` memory states. -/
theorem memory_lower_bound (n : ℕ) {Q : Type x} [Fintype Q] (m : Machine Q Bool (QuizObs n))
    (hm : WinsAlmostSurely (memoryFamily n) m.strategy (quizStart n)) : 2 ^ n ≤ Fintype.card Q := by
  classical
  have hwin := (Machine.winsAlmostSurely_iff m (memoryFamily n) (quizStart n)).1 hm
  have hlost : ∀ q, ¬ m.CanHit (memoryFamily n) q .lost := by
    intro q h
    generalize hs : (Quiz.lost : Quiz n) = s at h
    induction h with
    | target hT => subst hs; simp [memoryFamily, uniformModel] at hT
    | step ht _ ih =>
      subst hs
      have := quiz_pos.1 ht
      simp only [quizSucc, mem_singleton] at this
      exact ih this.symm
  have hans : ∀ (y : Fin n → Bool) (i : Fin n),
      m.act (m.upd (afterBits m y n) (.query i)) = y i := by
    intro y i
    obtain ⟨c, hc⟩ := (quiz_reaches m y n le_rfl).2 i i.2
    have hq := Machine.Reaches.step hc (t := Quiz.ask i (y i)) (quiz_pos.2 (by simp [quizSucc]))
    by_contra hne
    exact hlost _ (hwin _ _ (.step hq (t := Quiz.lost) (quiz_pos.2 (by
      change Quiz.lost ∈ quizSucc (.ask i (y i)) (m.act (m.upd (afterBits m y n) (.query i)))
      simp [quizSucc, hne]))))
  have hinj : Function.Injective fun y : Fin n → Bool => afterBits m y n := by
    intro y z h
    funext i
    rw [← hans y i, ← hans z i]
    exact congrArg (fun q => m.act (m.upd q (.query i))) h
  simpa using Fintype.card_le_of_injective _ hinj

/-- The least memory for the family, with `8 n + 4` states, lies between `2 ^ n` and
`3 ^ (8 n + 4)`: the memory needed in general is exponential in the number of states, and no more. -/
theorem memoryFamily_leastMemory (n : ℕ) :
    Fintype.card (Quiz n) = 8 * n + 4 ∧
      2 ^ n ≤ leastMemory (memoryFamily n) (quizStart n) ∧
      leastMemory (memoryFamily n) (quizStart n) ≤ 3 ^ (8 * n + 4) := by
  obtain ⟨⟨m, hm⟩, -, h3⟩ := leastMemory_spec (memoryFamily_wins n)
  exact ⟨card_quiz n, by simpa using memory_lower_bound n m hm, by rwa [card_quiz] at h3⟩

/-! ## 20. Running the procedure -/

section Run

def doorActs : List DoorAct := [.walk, .press]
def doorStates : List Door := [.away, .near, .inside]

/-- The door model has a winner, and the returned machine wins. -/
theorem door_decided : ∃ m, decideAlmostSure doorModel doorActs doorStates .away = some m ∧
    WinsAlmostSurely doorModel m.strategy .away := by
  have ha : ∀ a, a ∈ doorActs := by decide
  have hs : ∀ s, s ∈ doorStates := by decide
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1
    ((decideAlmostSure_isSome_iff ha hs).2 possible_set_not_enough.1)
  exact ⟨m, hm, decideAlmostSure_wins ha hs hm⟩

/-- The first `n` actions of a machine when every observation is `o`. -/
def Machine.actions {Q : Type x} (m : Machine Q Act Obs) (o : Obs) : ℕ → Q → List Act
  | 0, _ => []
  | n + 1, q => m.act q :: m.actions o n (m.upd q o)

#guard decide (AlmostSureWin retryModel .waiting)
#guard decide (AlmostSureWin doorModel .away)
#guard !decide (AlmostSureWin latchModel .loose)
#guard !decide (AlmostSureWin sideModel .left ∧ {.left, .right} ∈ winSets sideModel.arena ∅)
#guard decide (AlmostSureWin (sigModel (2 / 3) (by norm_num) (by norm_num)) .idle) == false
#guard !decide (SafeAlmostSureWin doorModel {.near} .away)
#eval ((decideAlmostSure doorModel doorActs doorStates .away).map fun m =>
  m.actions () 9 (m.init ()))

end Run

/-! ## 21. Size of the limit sure example, and instances of the hypotheses used above -/

/-- `latchModel` is smallest in each of the three sizes: every model with limit sure and without
almost sure success has at least four states, two actions and one observation. -/
theorem latch_smallest [Fintype St] [DecidableEq St] [Fintype Act] [Fintype Obs]
    (M : POMDP St Act Obs) (s₀ : St) (h : LimitSureWin M s₀ ∧ ¬ AlmostSureWin M s₀) :
    Fintype.card Latch ≤ Fintype.card St ∧ Fintype.card LatchAct ≤ Fintype.card Act ∧
      Fintype.card Unit ≤ Fintype.card Obs := by
  refine ⟨?_, ?_, Fintype.card_pos_iff.2 ⟨M.obs s₀⟩⟩
  · by_contra hc
    exact h.2 ((limitSure_iff_almostSure_of_card_le_three M
      (Nat.lt_succ_iff.1 (not_le.1 hc)) s₀).1 h.1)
  · by_contra hc
    have : Subsingleton Act := Fintype.card_le_one_iff_subsingleton.1
      (Nat.lt_succ_iff.1 (not_le.1 hc))
    exact h.2 ((one_action_limit_iff M s₀).1 h.1)

/-- The coin model with a different observation for each state. Tails can be avoided surely, by
cashing at once, while success stays almost sure. -/
theorem coin_safe : SafeAlmostSureWin (coinModel (1 / 3) (by norm_num) (by norm_num)) {.tails}
    .heads := by decide +kernel

/-- Avoiding `near` in the door model rules out success, although success alone is almost sure. -/
theorem door_not_safe : AlmostSureWin doorModel .away ∧ ¬ SafeAlmostSureWin doorModel {.near} .away :=
  ⟨possible_set_not_enough.1, by decide +kernel⟩

/-- An instance for `distinct_observations_possibleSetBased`. -/
example : Function.Injective (coinModel (1 / 3) (by norm_num) (by norm_num)).obs :=
  Function.injective_id

/-- An instance for `one_outcome_all_equal`. -/
example : ∀ s a, ∃ t, sideModel.δ s a t = 1 := by decide +kernel

/-- An instance for `target_empty`. -/
example : ∃ M : POMDP Unit Unit Unit, M.T = ∅ :=
  ⟨uniformModel (fun _ => ()) (fun _ _ => {()}) (by simp) ∅ (by simp), rfl⟩

/-- An instance for `reachFrom_one_outcome`. -/
example : Side.left ∉ sideModel.T ∧ sideModel.δ .left true .won = 1 := by decide +kernel

end UnseenState

#print axioms UnseenState.reachWithin_mono
#print axioms UnseenState.reachWithin_le_one
#print axioms UnseenState.sum_pathProb
#print axioms UnseenState.tendsto_reachProb
#print axioms UnseenState.all_plays_hit_iff
#print axioms UnseenState.sureWin_iff_bounded
#print axioms UnseenState.SureWin.almostSure
#print axioms UnseenState.AlmostSureWin.limitSure
#print axioms UnseenState.Machine.winsAlmostSurely_iff
#print axioms UnseenState.SameZeros.machine_wins_iff
#print axioms UnseenState.winSets_fixed
#print axioms UnseenState.winSets_greatest
#print axioms UnseenState.mem_winSets_of_commonWin
#print axioms UnseenState.trackMachine_commonWin
#print axioms UnseenState.mem_winSets_iff
#print axioms UnseenState.safeAlmostSureWin_iff
#print axioms UnseenState.almostSureWin_iff
#print axioms UnseenState.almostSureWin_iff_fixedPoint
#print axioms UnseenState.decideSafeAlmostSure_some
#print axioms UnseenState.decideSafeAlmostSure_none
#print axioms UnseenState.decideAlmostSure_isSome_iff
#print axioms UnseenState.winsSurely_congr
#print axioms UnseenState.safeAlmostSureWin_congr
#print axioms UnseenState.almostSureWin_congr
#print axioms UnseenState.avoids_until_target_iff
#print axioms UnseenState.mem_possible_iff
#print axioms UnseenState.trackMachine_memory
#print axioms UnseenState.memory_enough
#print axioms UnseenState.leastMemory_spec
#print axioms UnseenState.start_in_target
#print axioms UnseenState.target_empty
#print axioms UnseenState.blind_iff_word
#print axioms UnseenState.one_action_limit_iff
#print axioms UnseenState.one_outcome_all_equal
#print axioms UnseenState.distinct_observations_possibleSetBased
#print axioms UnseenState.almostSureWin_of_all_lead
#print axioms UnseenState.retry_almostSure_not_sure
#print axioms UnseenState.possible_set_not_enough
#print axioms UnseenState.door_leastMemory
#print axioms UnseenState.latch_exact
#print axioms UnseenState.latch_reachProb
#print axioms UnseenState.latch_limitSure_not_almostSure
#print axioms UnseenState.limitSure_iff_almostSure_of_card_le_three
#print axioms UnseenState.latch_smallest
#print axioms UnseenState.each_wins_no_common
#print axioms UnseenState.sig_limitSure_iff
#print axioms UnseenState.limitSure_depends_on_probabilities
#print axioms UnseenState.fixed_strategy_depends_on_probabilities
#print axioms UnseenState.memoryFamily_wins
#print axioms UnseenState.memory_lower_bound
#print axioms UnseenState.memoryFamily_leastMemory
#print axioms UnseenState.door_decided
#print axioms UnseenState.coin_safe
#print axioms UnseenState.door_not_safe
#print axioms UnseenState.reachProb_eq_one_iff
#print axioms UnseenState.limitSureWin_iff
#print axioms UnseenState.WinsSurely.almostSurely
