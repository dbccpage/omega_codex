import Mathlib

namespace AnytimeDiscovery

-- A split reveals auxiliary information without charging for another test.
-- At a test, the left edge is acceptance. Its probability is conditional
-- on this node, not conditional on the gate remaining open in the future.
inductive Action where
  | split
  | test (isNull : Bool) (level : ℚ)
  deriving DecidableEq

structure State where
  r : ℚ
  v : ℚ
  spent : ℚ
  deriving DecidableEq

def initial : State := ⟨0, 0, 0⟩

def advance : Action → Bool → State → State
  | .split, _, s => s
  | .test b a, true, s =>
      ⟨s.r + 1, s.v + (if b then 1 else 0), s.spent + a⟩
  | .test _ a, false, s => ⟨s.r, s.v, s.spent + a⟩

def denom (s : State) : ℚ := max s.r 1
def share (s : State) : ℚ := s.v / denom s

inductive Tree where
  | tip
  | fork (act : Action) (p : ℚ) (yes no : Tree)
  deriving DecidableEq

def mix (p x y : ℚ) : ℚ := p * x + (1 - p) * y

def Local (a : Action) (p : ℚ) : Prop :=
  0 ≤ p ∧ p ≤ 1 ∧
    match a with
    | .split => True
    | .test b u => 0 ≤ u ∧ u ≤ 1 ∧ (b = true → p ≤ u)

def Valid : Tree → Prop
  | .tip => True
  | .fork a p l r => Local a p ∧ Valid l ∧ Valid r

def mean (f : State → ℚ) : Tree → State → ℚ
  | .tip, s => f s
  | .fork a p l r, s =>
      mix p (mean f l (advance a true s)) (mean f r (advance a false s))

def Every (P : State → Prop) : Tree → State → Prop
  | .tip, s => P s
  | .fork a _ l r, s =>
      P s ∧ Every P l (advance a true s) ∧ Every P r (advance a false s)

-- Stopping is pruning before looking at the next edge.
inductive Prunes : Tree → Tree → Prop where
  | stop (t) : Prunes t .tip
  | go {a p l r l' r'} :
      Prunes l l' → Prunes r r' →
      Prunes (.fork a p l r) (.fork a p l' r')

theorem every_here {P t s} (h : Every P t s) : P s := by
  cases t with
  | tip => exact h
  | fork => exact h.1

theorem prune_valid {t u} (d : Prunes t u) (h : Valid t) : Valid u := by
  induction d with
  | stop => trivial
  | go _ _ ih jh => exact ⟨h.1, ih h.2.1, jh h.2.2⟩

theorem prune_every {P t u s} (d : Prunes t u) (h : Every P t s) :
    Every P u s := by
  induction d generalizing s with
  | stop => exact every_here h
  | go _ _ ih jh => exact ⟨h.1, ih h.2.1, jh h.2.2⟩

theorem mix_mono {p x y X Y : ℚ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (hx : x ≤ X) (hy : y ≤ Y) : mix p x y ≤ mix p X Y :=
  add_le_add (mul_le_mul_of_nonneg_left hx hp)
    (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hq))

theorem mean_order {f g : State → ℚ} {t s}
    (h : Valid t) (k : Every (fun z => f z ≤ g z) t s) :
    mean f t s ≤ mean g t s := by
  induction t generalizing s with
  | tip => exact k
  | fork a p l r ih jh =>
    exact mix_mono h.1.1 h.1.2.1 (ih h.2.1 k.2.1) (jh h.2.2 k.2.2)

theorem mean_scale (c : ℚ) (f : State → ℚ) (t s) :
    mean (fun z => c * f z) t s = c * mean f t s := by
  induction t generalizing s with
  | tip => rfl
  | fork a p l r ih jh => simp only [mean, mix, ih, jh]; ring

theorem mean_const (c : ℚ) (t s) : mean (fun _ => c) t s = c := by
  induction t generalizing s with
  | tip => rfl
  | fork a p l r ih jh => simp only [mean, mix, ih, jh]; ring

def balance (s : State) := s.v - s.spent

theorem local_drift {a p} (h : Local a p) (s : State) :
    mix p (balance (advance a true s)) (balance (advance a false s)) ≤
      balance s := by
  cases a with
  | split => simp only [advance, mix]; linarith
  | test b u =>
    obtain ⟨_, _, hu, _, hb⟩ := h
    cases b with
    | false =>
      simp [advance, balance, mix]
      linarith only [hu]
    | true =>
      specialize hb rfl
      simp [advance, balance, mix]
      linarith only [hb]

theorem drift {t} (h : Valid t) (s) :
    mean State.v t s - mean State.spent t s ≤ balance s := by
  induction t generalizing s with
  | tip => exact le_rfl
  | fork a p l r ih jh =>
    have H := mix_mono h.1.1 h.1.2.1
      (ih h.2.1 (advance a true s)) (jh h.2.2 (advance a false s))
    have K := H.trans (local_drift h.1 s)
    simp only [mean, mix] at K ⊢
    linarith only [K]

def Budget (q : ℚ) := Every (fun s => s.spent ≤ q * denom s)

theorem stopped_mean_budget {t u q} (d : Prunes t u) (h : Valid t)
    (b : Budget q t initial) :
    mean State.v u initial ≤ q * mean denom u initial := by
  have H := drift (prune_valid d h) initial
  have K := mean_order (f := State.spent) (g := fun s => q * denom s)
    (prune_valid d h) (prune_every d b)
  rw [mean_scale] at K
  change mean State.v u initial - mean State.spent u initial ≤ 0 at H
  linarith

theorem share_le_count {s : State} (h : 0 ≤ s.v) : share s ≤ s.v := by
  have hd : 1 ≤ denom s := le_max_right _ _
  apply (div_le_iff₀ (by linarith : 0 < denom s)).2
  simpa using mul_le_mul_of_nonneg_left hd h

theorem counts_nonneg (t : Tree) (s : State) (h : 0 ≤ s.v) :
    Every (fun z => 0 ≤ z.v) t s := by
  induction t generalizing s with
  | tip => exact h
  | fork a p l r ih jh =>
    refine ⟨h, ih _ ?_, jh _ ?_⟩ <;>
      cases a with
      | split => exact h
      | test b u => cases b <;> simp [advance] <;> linarith

theorem every_map {P Q : State → Prop} (f : ∀ s, P s → Q s)
    {t s} (h : Every P t s) : Every Q t s := by
  induction t generalizing s with
  | tip => exact f _ h
  | fork a p l r ih jh => exact ⟨f _ h.1, ih h.2.1, jh h.2.2⟩

theorem mean_share_le_count {t} (h : Valid t) :
    mean share t initial ≤ mean State.v t initial :=
  mean_order h (every_map (fun _ => share_le_count)
    (counts_nonneg t initial (by decide)))

-- A fixed total spending cap restores the unconditional anytime guarantee.
theorem stopped_fixed_cap {t u q} (d : Prunes t u) (h : Valid t)
    (cap : Every (fun s => s.spent ≤ q) t initial) :
    mean share u initial ≤ q := by
  have hu := prune_valid d h
  have K := mean_order (f := State.spent) (g := fun _ => q) hu
    (prune_every d cap)
  rw [mean_const] at K
  have H := drift hu initial
  change mean State.v u initial - mean State.spent u initial ≤ 0 at H
  linarith [mean_share_le_count hu]

-- Linear order in q for bounded horizon: D can be max(depth,1).
theorem stopped_bounded_denominator {t u q D} (d : Prunes t u)
    (h : Valid t) (hq : 0 ≤ q) (b : Budget q t initial)
    (bd : Every (fun s => denom s ≤ D) t initial) :
    mean share u initial ≤ q * D := by
  have K := mean_order (f := denom) (g := fun _ => D) (prune_valid d h)
    (prune_every d bd)
  rw [mean_const] at K
  exact (mean_share_le_count (prune_valid d h)).trans
    ((stopped_mean_budget d h b).trans (mul_le_mul_of_nonneg_left K hq))

open Tree Action

def oneNull (q : ℚ) := fork (test true q) q tip tip

theorem one_null_lower {q : ℚ} (h : 0 ≤ q) (k : q ≤ 1) :
    Valid (oneNull q) ∧ Budget q (oneNull q) initial ∧
      mean share (oneNull q) initial = q := by
  simp [oneNull, Valid, Local, Budget, Every, initial, advance, denom,
    mean, share, mix, h, k]

-- Exact p-value realization at the example's null nodes:
-- mass p at a, the remaining mass at 1.
def twoPointCDF (a p u : ℚ) :=
  (if a ≤ u then p else 0) + (if 1 ≤ u then 1 - p else 0)

theorem twoPoint_superuniform {a p u : ℚ} (ha : a ≤ 1) (hp : p ≤ a)
    (hu : 0 ≤ u) (hu' : u ≤ 1) : twoPointCDF a p u ≤ u := by
  unfold twoPointCDF
  split_ifs <;> linarith

-- Deterministic zero p-values for the two nonnulls.
def signal (t : Tree) := fork (test false 0) 1 t t
def finish := signal (signal (oneNull 0))
def retryBranch := signal (signal (oneNull (1/2)))
def exampleTree := fork (test true (1/2)) (1/2) finish retryBranch
def readEarly := fork (test true (1/2)) (1/2) tip retryBranch

theorem unchanged (t : Tree) : Prunes t t := by
  induction t with
  | tip => exact .stop _
  | fork _ _ _ _ ih jh => exact .go ih jh

theorem early_is_stopping : Prunes exampleTree readEarly :=
  .go (.stop _) (unchanged _)

-- Zero-probability rejection edges of deterministic signals must not
-- authorize spending. Disable the retry unless both signals succeeded.
def gatedRetry :=
  fork (test false 0) 1
    (fork (test false 0) 1 (oneNull (1/2)) (oneNull 0))
    (signal (oneNull 0))

def gatedTree := fork (test true (1/2)) (1/2) finish gatedRetry
def gatedRead := fork (test true (1/2)) (1/2) tip gatedRetry

theorem budget_not_share_control :
    Valid gatedTree ∧ Budget (1/2) gatedTree initial ∧
    Prunes gatedTree gatedRead ∧
    mean share gatedTree initial = 1/4 ∧
    mean share gatedRead initial = 7/12 ∧ (1/2 : ℚ) < 7/12 := by
  refine ⟨?_, ?_, .go (.stop _) (unchanged _), ?_, ?_, ?_⟩ <;>
    norm_num [Valid, Local, gatedTree, gatedRead, finish, gatedRetry, signal,
      oneNull, Budget, Every, advance, initial, denom, share, mean, mix,
      max_def]

-- At the first read the gate closes on acceptance. On the still-open
-- branch even the subsequent expected report is below the nominal level.
theorem open_branch_not_unconditional :
    mean share gatedRetry (advance (test true (1/2)) false initial) = 1/6 ∧
    mean share gatedRead initial > 1/2 := by
  constructor
  · norm_num [gatedRetry, signal, oneNull, advance, initial, share, denom,
      mean, mix, max_def]
  · rw [budget_not_share_control.2.2.2.2.1]
    norm_num

-- Finite conditional e-values: acceptance implies a * e ≥ 1.
theorem evalue_local {ι : Type*} (I : Finset ι) (w e : ι → ℚ)
    (hit : ι → Bool) {a : ℚ} (ha : 0 ≤ a)
    (hw : ∀ i ∈ I, 0 ≤ w i) (he : ∀ i ∈ I, 0 ≤ e i)
    (hm : ∑ i ∈ I, w i * e i ≤ 1)
    (ht : ∀ i ∈ I, hit i = true → 1 ≤ a * e i) :
    (∑ i ∈ I, if hit i then w i else 0) ≤ a := by
  calc
    _ ≤ ∑ i ∈ I, a * (w i * e i) := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases b : hit i = true
      · simp only [b, if_true]
        have H := mul_le_mul_of_nonneg_left (ht i hi b) (hw i hi)
        linarith only [H]
      · simp only [b, if_false]
        exact mul_nonneg ha (mul_nonneg (hw i hi) (he i hi))
    _ = a * ∑ i ∈ I, w i * e i := by rw [Finset.mul_sum]
    _ ≤ a := by simpa using mul_le_mul_of_nonneg_left hm ha

def best (f : State → ℚ) : Tree → State → ℚ
  | tip, s => f s
  | fork a p l r, s => max (f s)
      (mix p (best f l (advance a true s)) (best f r (advance a false s)))

theorem best_upper (f : State → ℚ) {t u} (d : Prunes t u)
    (h : Valid t) (s) : mean f u s ≤ best f t s := by
  induction d generalizing s with
  | stop t => cases t with
              | tip => exact le_rfl
              | fork => exact le_max_left _ _
  | go _ _ ih jh =>
    exact (mix_mono h.1.1 h.1.2.1 (ih h.2.1 _) (jh h.2.2 _)).trans
      (le_max_right _ _)

theorem best_attained (f : State → ℚ) (t s) :
    ∃ u, Prunes t u ∧ mean f u s = best f t s := by
  induction t generalizing s with
  | tip => exact ⟨tip, .stop _, rfl⟩
  | fork a p l r ih jh =>
    obtain ⟨x, hx, ex⟩ := ih (advance a true s)
    obtain ⟨y, hy, ey⟩ := jh (advance a false s)
    by_cases H : mix p (best f l (advance a true s))
        (best f r (advance a false s)) ≤ f s
    · exact ⟨tip, .stop _, (max_eq_left H).symm⟩
    · refine ⟨fork a p x y, .go hx hy, ?_⟩
      simp only [mean, best, ex, ey, max_eq_right (le_of_not_ge H)]

theorem anytime_iff {t q} (h : Valid t) :
    (∀ u, Prunes t u → mean share u initial ≤ q) ↔
      best share t initial ≤ q := by
  constructor
  · intro H
    obtain ⟨u, d, e⟩ := best_attained share t initial
    exact e ▸ H u d
  · intro H u d
    exact (best_upper share d h initial).trans H

end AnytimeDiscovery

#print axioms AnytimeDiscovery.stopped_mean_budget
#print axioms AnytimeDiscovery.budget_not_share_control
#print axioms AnytimeDiscovery.stopped_bounded_denominator
#print axioms AnytimeDiscovery.stopped_fixed_cap
#print axioms AnytimeDiscovery.evalue_local
#print axioms AnytimeDiscovery.anytime_iff