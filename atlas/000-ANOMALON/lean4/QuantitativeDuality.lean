import Mathlib

open scoped BigOperators
open Classical

namespace QuantitativeDuality

section Foundations

variable {F R : Type*} [DecidableEq F] [DecidableEq R]

structure RuleSys (F : Type*) (R : Type*) where
  S : Finset F
  target : F
  prem : R → Finset F
  concl : R → F

namespace RuleSys

variable (P : RuleSys F R)

def step (A : Finset R) (U : Finset F) : Finset F :=
  U ∪ (A.filter (fun r => P.prem r ⊆ U)).image P.concl

def reach (A : Finset R) : ℕ → Finset F
  | 0 => P.S
  | n + 1 => P.step A (reach A n)

lemma reach_subset_succ (A : Finset R) (n : ℕ) :
    P.reach A n ⊆ P.reach A (n + 1) := by
  simp [reach, step]

lemma reach_mono (A : Finset R) {m n : ℕ} (h : m ≤ n) :
    P.reach A m ⊆ P.reach A n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => simp
  | succ d ih =>
      exact Finset.Subset.trans ih (P.reach_subset_succ A (m + d))

lemma reach_eq_of_fixed (A : Finset R) {k : ℕ}
    (h : P.step A (P.reach A k) = P.reach A k) :
    ∀ m : ℕ, P.reach A (k + m) = P.reach A k := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
      have hidx : k + (m + 1) = (k + m) + 1 := by omega
      rw [hidx]
      simp only [reach]
      rw [ih, h]

lemma reach_fixed [Fintype F] (A : Finset R) :
    P.step A (P.reach A (Fintype.card F)) = P.reach A (Fintype.card F) := by
  classical
  let n := Fintype.card F
  by_contra hne
  have strict : ∀ k ≤ n, P.reach A k ⊂ P.step A (P.reach A k) := by
    intro k hk
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨P.reach_subset_succ A k, ?_⟩
    intro heq
    have hstable := P.reach_eq_of_fixed A heq.symm (n - k)
    have hk' : k + (n - k) = n := by omega
    rw [hk'] at hstable
    apply hne
    change P.step A (P.reach A n) = P.reach A n
    rw [hstable, ← heq]
  have hlower : ∀ k ≤ n, k ≤ (P.reach A k).card := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
        have hkn : k ≤ n := by omega
        have hs := Finset.card_lt_card (strict k hkn)
        have hlt : (P.reach A k).card < (P.reach A (k + 1)).card := by
          simpa [reach] using hs
        have ihk := ih (by omega)
        omega
  have hsN := Finset.card_lt_card (strict n (le_refl n))
  have hltN : (P.reach A n).card < (P.reach A (n + 1)).card := by
    simpa [reach] using hsN
  have hn := hlower n (le_refl n)
  have hle : (P.reach A (n + 1)).card ≤ n := by
    simpa [n] using Finset.card_le_univ (P.reach A (n + 1))
  omega

def closure [Fintype F] (A : Finset R) : Finset F :=
  P.reach A (Fintype.card F)

def Derivable [Fintype F] (A : Finset R) (f : F) : Prop :=
  f ∈ P.closure A

inductive Derive (A : Finset R) : F → Prop where
  | start {f : F} (hf : f ∈ P.S) : Derive A f
  | rule (r : R) (hr : r ∈ A)
      (h : ∀ p : F, p ∈ P.prem r → Derive A p) : Derive A (P.concl r)

lemma derive_of_mem_reach [Fintype F] (A : Finset R) :
    ∀ n f, f ∈ P.reach A n → P.Derive A f := by
  intro n
  induction n with
  | zero =>
      intro f hf
      exact Derive.start hf
  | succ n ih =>
      intro f hf
      have hf' : f ∈ P.reach A n ∪
          (A.filter (fun r => P.prem r ⊆ P.reach A n)).image P.concl := by
        simpa [reach, step] using hf
      rcases Finset.mem_union.mp hf' with h | h
      · exact ih f h
      · rcases Finset.mem_image.mp h with ⟨r, hr, rfl⟩
        rcases Finset.mem_filter.mp hr with ⟨hrA, hprem⟩
        exact Derive.rule r hrA (fun p hp => ih p (hprem hp))

lemma mem_closure_of_derive [Fintype F] (A : Finset R) {f : F}
    (h : P.Derive A f) : P.Derivable A f := by
  induction h with
  | start hf =>
      exact P.reach_mono A (Nat.zero_le (Fintype.card F)) (by simpa [reach] using hf)
  | rule r hr hpre ih =>
      have hfix := P.reach_fixed A
      have hmem : P.concl r ∈ P.step A (P.closure A) := by
        have hpre' : P.prem r ⊆ P.closure A := fun p hp => ih p hp
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr
          ⟨r, Finset.mem_filter.mpr ⟨hr, hpre'⟩, rfl⟩
      change P.concl r ∈ P.closure A
      unfold closure at hmem ⊢
      rw [← hfix]
      exact hmem

lemma derivable_iff_derive [Fintype F] (A : Finset R) (f : F) :
    P.Derivable A f ↔ P.Derive A f := by
  constructor
  · intro h
    exact P.derive_of_mem_reach A (Fintype.card F) f h
  · exact P.mem_closure_of_derive A

lemma derivable_rule [Fintype F] (A : Finset R) (r : R) (hr : r ∈ A)
    (h : ∀ p, p ∈ P.prem r → P.Derivable A p) :
    P.Derivable A (P.concl r) := by
  apply P.mem_closure_of_derive A
  apply Derive.rule r hr
  intro p hp
  exact (P.derivable_iff_derive A p).mp (h p hp)

lemma derivable_mono [Fintype F] {A B : Finset R} (hAB : A ⊆ B) {f : F}
    (h : P.Derivable A f) : P.Derivable B f := by
  have hd := (P.derivable_iff_derive A f).mp h
  clear h
  apply P.mem_closure_of_derive B
  induction hd with
  | start hf => exact Derive.start hf
  | rule r hr hpre ih => exact Derive.rule r (hAB hr) ih

lemma derivable_start [Fintype F] (A : Finset R) {f : F} (hf : f ∈ P.S) :
    P.Derivable A f :=
  P.mem_closure_of_derive A (Derive.start hf)

lemma derivable_empty_iff [Fintype F] {f : F} :
    P.Derivable ∅ f ↔ f ∈ P.S := by
  constructor
  · intro h
    have hd := (P.derivable_iff_derive ∅ f).mp h
    induction hd with
    | start hf => exact hf
    | rule r hr _ _ => simp at hr
  · exact P.derivable_start ∅

def Enough [Fintype F] (A : Finset R) : Prop :=
  P.Derivable A P.target

def IsCut [Fintype F] (C : Finset R) : Prop :=
  ∀ E : Finset R, P.Enough E → (C ∩ E).Nonempty

lemma self_prem_rule_irrelevant [Fintype F] (A : Finset R) (r : R)
    (hself : P.concl r ∈ P.prem r) :
    (∀ U : Finset F, P.step (A.erase r) U = P.step A U) := by
  intro U
  ext x
  simp only [step, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro (hx | ⟨s, ⟨⟨_, hsA⟩, hsub⟩, rfl⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨s, ⟨hsA, hsub⟩, rfl⟩
  · rintro (hx | ⟨s, ⟨hsA, hsub⟩, rfl⟩)
    · exact Or.inl hx
    · by_cases hsr : s = r
      · subst s
        left
        exact hsub hself
      · exact Or.inr ⟨s, ⟨⟨hsr, hsA⟩, hsub⟩, rfl⟩

end RuleSys

end Foundations

section Packing

variable {F R : Type*} [DecidableEq F] [DecidableEq R] [Fintype F] [Fintype R]

def ruleCostSum (c : R → ℕ) (A : Finset R) : ℕ :=
  ∑ r ∈ A, c r

def NatPacking (P : RuleSys F R) (c : R → ℕ)
    (w : Finset R → ℕ) : Prop :=
  (∀ C : Finset R, ¬ P.IsCut C → w C = 0) ∧
  (∀ r : R,
    (∑ C : Finset R, if r ∈ C then w C else 0) ≤ c r)

def natTotal (w : Finset R → ℕ) : ℕ :=
  ∑ C : Finset R, w C

def RatPacking (P : RuleSys F R) (c : R → ℕ)
    (w : Finset R → ℚ) : Prop :=
  (∀ C : Finset R, 0 ≤ w C) ∧
  (∀ C : Finset R, ¬ P.IsCut C → w C = 0) ∧
  (∀ r : R,
    (∑ C : Finset R, if r ∈ C then w C else 0) ≤ (c r : ℚ))

def ratTotal (w : Finset R → ℚ) : ℚ :=
  ∑ C : Finset R, w C

theorem natTotal_le_cost_of_enough
    (P : RuleSys F R) (c : R → ℕ) (w : Finset R → ℕ)
    (hw : NatPacking P c w) (E : Finset R) (hE : P.Enough E) :
    natTotal w ≤ ruleCostSum c E := by
  classical
  have hstep : ∀ C : Finset R,
      w C ≤ ∑ r ∈ E, (if r ∈ C then w C else 0) := by
    intro C
    by_cases hC : P.IsCut C
    · rcases hC E hE with ⟨r0, hr0⟩
      rw [Finset.mem_inter] at hr0
      have h0 : ∀ r ∈ E, 0 ≤ (if r ∈ C then w C else 0) := by
        intro r hr
        by_cases hrc : r ∈ C <;> simp [hrc]
      have hle := Finset.single_le_sum
        (s := E) (f := fun r => if r ∈ C then w C else 0) h0 hr0.2
      simpa [hr0.1] using hle
    · rw [hw.1 C hC]
      exact Nat.zero_le _
  calc
    natTotal w = ∑ C : Finset R, w C := rfl
    _ ≤ ∑ C : Finset R, ∑ r ∈ E, (if r ∈ C then w C else 0) :=
        Finset.sum_le_sum (fun C _ => hstep C)
    _ = ∑ r ∈ E, ∑ C : Finset R, (if r ∈ C then w C else 0) := by
        rw [Finset.sum_comm]
    _ ≤ ∑ r ∈ E, c r := by
        apply Finset.sum_le_sum
        intro r hr
        exact hw.2 r
    _ = ruleCostSum c E := rfl

theorem ratTotal_le_cost_of_enough
    (P : RuleSys F R) (c : R → ℕ) (w : Finset R → ℚ)
    (hw : RatPacking P c w) (E : Finset R) (hE : P.Enough E) :
    ratTotal w ≤ (ruleCostSum c E : ℚ) := by
  classical
  have hstep : ∀ C : Finset R,
      w C ≤ ∑ r ∈ E, (if r ∈ C then w C else 0) := by
    intro C
    by_cases hC : P.IsCut C
    · rcases hC E hE with ⟨r0, hr0⟩
      rw [Finset.mem_inter] at hr0
      have h0 : ∀ r ∈ E, 0 ≤ (if r ∈ C then w C else 0) := by
        intro r hr
        by_cases hrc : r ∈ C
        · simp [hrc, hw.1 C]
        · simp [hrc]
      have hle := Finset.single_le_sum
        (s := E) (f := fun r => if r ∈ C then w C else 0) h0 hr0.2
      simpa [hr0.1] using hle
    · rw [hw.2.1 C hC]
      exact le_of_eq (by simp)
  calc
    ratTotal w = ∑ C : Finset R, w C := rfl
    _ ≤ ∑ C : Finset R, ∑ r ∈ E, (if r ∈ C then w C else 0) :=
        Finset.sum_le_sum (fun C _ => hstep C)
    _ = ∑ r ∈ E, ∑ C : Finset R, (if r ∈ C then w C else 0) := by
        rw [Finset.sum_comm]
    _ ≤ ∑ r ∈ E, (c r : ℚ) := by
        apply Finset.sum_le_sum
        intro r hr
        exact hw.2.2 r
    _ = (ruleCostSum c E : ℚ) := by
        simp [ruleCostSum]

lemma ratPacking_of_natPacking (P : RuleSys F R) (c : R → ℕ)
    (w : Finset R → ℕ) (hw : NatPacking P c w) :
    RatPacking P c (fun C => (w C : ℚ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro C
    dsimp only
    exact_mod_cast Nat.zero_le (w C)
  · intro C hC
    simp [hw.1 C hC]
  · intro r
    have h := hw.2 r
    have hcast :
        (∑ C : Finset R, if r ∈ C then (w C : ℚ) else 0)
          = ((∑ C : Finset R, if r ∈ C then w C else 0 : ℕ) : ℚ) := by
      push_cast
      rfl
    rw [hcast]
    exact_mod_cast h

theorem target_in_start_no_positive_cut
    (P : RuleSys F R) (ht : P.target ∈ P.S) (C : Finset R) :
    ¬ P.IsCut C := by
  intro hC
  have hEmpty : P.Enough (∅ : Finset R) := by
    simpa [RuleSys.Enough] using (RuleSys.derivable_empty_iff (P := P)).mpr ht
  rcases hC ∅ hEmpty with ⟨r, hr⟩
  simpa using hr

theorem non_derivable_unbounded_nat
    (P : RuleSys F R) (c : R → ℕ)
    (hno : ∀ A : Finset R, ¬ P.Enough A) :
    ∀ n : ℕ, ∃ w : Finset R → ℕ, NatPacking P c w ∧ n ≤ natTotal w := by
  intro n
  let w : Finset R → ℕ := fun C => if C = ∅ then n else 0
  have hallCut : ∀ C : Finset R, P.IsCut C := by
    intro C E hE
    exact (hno E hE).elim
  have hw : NatPacking P c w := by
    constructor
    · intro C hC
      exact (hC (hallCut C)).elim
    · intro r
      have hzero : (∑ C : Finset R, if r ∈ C then w C else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro C hCuni
        by_cases hC0 : C = ∅
        · subst C
          simp
        · simp [w, hC0]
      rw [hzero]
      exact Nat.zero_le _
  refine ⟨w, hw, ?_⟩
  have htotal : natTotal w = n := by
    simp [natTotal, w]
  omega

end Packing

section MinimumCost

variable {F R : Type*} [DecidableEq F] [DecidableEq R] [Fintype F] [Fintype R]

namespace RuleSys

noncomputable def minCostTo (P : RuleSys F R) (c : R → ℕ) (f : F) : WithTop ℕ :=
  Finset.univ.inf (fun A : Finset R =>
    if P.Derivable A f then (ruleCostSum c A : WithTop ℕ) else ⊤)

lemma minCostTo_le_of_derivable (P : RuleSys F R) (c : R → ℕ)
    {A : Finset R} {f : F} (hA : P.Derivable A f) :
    P.minCostTo c f ≤ (ruleCostSum c A : WithTop ℕ) := by
  classical
  unfold minCostTo
  have hle := Finset.inf_le
    (s := (Finset.univ : Finset (Finset R)))
    (f := fun B : Finset R =>
      if P.Derivable B f then (ruleCostSum c B : WithTop ℕ) else ⊤)
    (Finset.mem_univ A)
  simpa [hA] using hle

lemma minCostTo_eq_top_of_not_derivable (P : RuleSys F R) (c : R → ℕ)
    {f : F} (h : ¬ ∃ A : Finset R, P.Derivable A f) :
    P.minCostTo c f = ⊤ := by
  classical
  unfold minCostTo
  apply top_unique
  rw [Finset.le_inf_iff]
  intro A hA
  have hnot : ¬ P.Derivable A f := by
    intro hd; exact h ⟨A, hd⟩
  simp [hnot]

lemma exists_derivable_cost_eq_minCostTo (P : RuleSys F R) (c : R → ℕ)
    {f : F} (hfin : P.minCostTo c f ≠ ⊤) :
    ∃ A : Finset R, P.Derivable A f ∧
      P.minCostTo c f = (ruleCostSum c A : WithTop ℕ) := by
  classical
  obtain ⟨A, hAuniv, hAeq⟩ := Finset.exists_mem_eq_inf
    (Finset.univ : Finset (Finset R))
    ⟨∅, Finset.mem_univ ∅⟩
    (fun B : Finset R =>
      if P.Derivable B f then (ruleCostSum c B : WithTop ℕ) else ⊤)
  have hAfin : P.Derivable A f := by
    by_contra hAd
    have : P.minCostTo c f = ⊤ := by
      unfold minCostTo
      rw [hAeq]
      simp [hAd]
    exact hfin this
  refine ⟨A, hAfin, ?_⟩
  unfold minCostTo
  rw [hAeq]
  simp [hAfin]

noncomputable def dist (P : RuleSys F R) (c : R → ℕ) (f : F) : ℕ :=
  if h : P.minCostTo c f = ⊤ then 0
  else Classical.choose (WithTop.ne_top_iff_exists.mp h)

lemma minCostTo_eq_coe_dist (P : RuleSys F R) (c : R → ℕ) {f : F}
    (h : P.minCostTo c f ≠ ⊤) :
    P.minCostTo c f = (P.dist c f : WithTop ℕ) := by
  have hex := WithTop.ne_top_iff_exists.mp h
  have hspec := Classical.choose_spec hex
  simpa [dist, h] using hspec.symm

lemma dist_le_ruleCostSum (P : RuleSys F R) (c : R → ℕ)
    {A : Finset R} {f : F} (hA : P.Derivable A f) :
    P.dist c f ≤ ruleCostSum c A := by
  have hle := P.minCostTo_le_of_derivable c hA
  have hne : P.minCostTo c f ≠ ⊤ := by
    intro ht
    rw [ht] at hle
    simp at hle
  rw [P.minCostTo_eq_coe_dist c hne] at hle
  exact WithTop.coe_le_coe.mp hle

lemma dist_eq_zero_of_start (P : RuleSys F R) (c : R → ℕ)
    {f : F} (hf : f ∈ P.S) : P.dist c f = 0 := by
  have hA : P.Derivable ∅ f := (P.derivable_empty_iff).mpr hf
  have hle := P.dist_le_ruleCostSum c hA
  simpa [ruleCostSum] using hle

lemma exists_derivable_cost_eq_dist (P : RuleSys F R) (c : R → ℕ)
    {f : F} (hf : ∃ A : Finset R, P.Derivable A f) :
    ∃ A : Finset R, P.Derivable A f ∧
      ruleCostSum c A = P.dist c f := by
  have hneTop : P.minCostTo c f ≠ ⊤ := by
    intro ht
    rcases hf with ⟨A, hA⟩
    have hle := P.minCostTo_le_of_derivable c hA
    rw [ht] at hle
    simp at hle
  rcases P.exists_derivable_cost_eq_minCostTo c hneTop with ⟨A, hA, heq⟩
  rw [P.minCostTo_eq_coe_dist c hneTop] at heq
  have hcost : ruleCostSum c A = P.dist c f := by
    exact_mod_cast heq.symm
  exact ⟨A, hA, hcost⟩

end RuleSys

end MinimumCost

section OneNonStartPremise

variable {F R : Type*} [DecidableEq F] [DecidableEq R] [Fintype F] [Fintype R]

namespace RuleSys

def activePrem (P : RuleSys F R) (r : R) : Finset F :=
  (P.prem r).filter (fun f => f ∉ P.S)

noncomputable def premDist (P : RuleSys F R) (c : R → ℕ) (r : R) : ℕ :=
  ∑ p ∈ P.activePrem r, P.dist c p

lemma activePrem_card_le_one_elim (P : RuleSys F R) (r : R)
    (hcard : (P.activePrem r).card ≤ 1) :
    P.activePrem r = ∅ ∨ ∃ p : F, P.activePrem r = {p} := by
  classical
  by_cases hne : (P.activePrem r).Nonempty
  · rcases hne with ⟨p, hp⟩
    refine Or.inr ⟨p, ?_⟩
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨hp, ?_⟩
    intro q hq
    by_contra hqp
    have hpair : ({p, q} : Finset F) ⊆ P.activePrem r := by
      intro x hx
      simp at hx
      rcases hx with rfl | rfl <;> assumption
    have hc := Finset.card_le_card hpair
    have hpq : p ≠ q := Ne.symm hqp
    simp [Finset.card_pair hpq] at hc
    omega
  · left
    exact Finset.not_nonempty_iff_eq_empty.mp hne

lemma premDist_eq_zero_of_empty (P : RuleSys F R) (c : R → ℕ) (r : R)
    (h : P.activePrem r = ∅) : P.premDist c r = 0 := by
  simp [premDist, h]

lemma premDist_eq_dist_of_singleton (P : RuleSys F R) (c : R → ℕ)
    (r : R) (p : F) (h : P.activePrem r = {p}) :
    P.premDist c r = P.dist c p := by
  simp [premDist, h]

lemma premDist_eq_zero_or_dist (P : RuleSys F R) (c : R → ℕ) (r : R)
    (hcard : (P.activePrem r).card ≤ 1) :
    P.premDist c r = 0 ∨
      ∃ p : F, P.activePrem r = {p} ∧ P.premDist c r = P.dist c p := by
  rcases P.activePrem_card_le_one_elim r hcard with h | ⟨p, hp⟩
  · left; exact P.premDist_eq_zero_of_empty c r h
  · right
    exact ⟨p, hp, P.premDist_eq_dist_of_singleton c r p hp⟩

lemma dist_concl_le_premDist_add_cost (P : RuleSys F R) (c : R → ℕ)
    (r : R) (hcard : (P.activePrem r).card ≤ 1)
    (hact : ∀ p ∈ P.activePrem r, P.minCostTo c p ≠ ⊤) :
    P.dist c (P.concl r) ≤ P.premDist c r + c r := by
  classical
  rcases P.activePrem_card_le_one_elim r hcard with hempty | ⟨p, hsingle⟩
  · have hderive : P.Derivable ({r} : Finset R) (P.concl r) := by
      apply P.derivable_rule ({r} : Finset R) r (by simp)
      intro q hq
      have hqS : q ∈ P.S := by
        by_contra hqnot
        have : q ∈ P.activePrem r := Finset.mem_filter.mpr ⟨hq, hqnot⟩
        simp [hempty] at this
      exact P.derivable_start _ hqS
    have hle := P.dist_le_ruleCostSum c hderive
    have hpdz := P.premDist_eq_zero_of_empty c r hempty
    simpa [ruleCostSum, hpdz] using hle
  · have hpremFin : P.minCostTo c p ≠ ⊤ := by
      apply hact p
      simp [hsingle]
    rcases P.exists_derivable_cost_eq_dist c
        (by
          have hspec := WithTop.ne_top_iff_exists.mp hpremFin
          rcases hspec with ⟨n, hn⟩
          have hd : ∃ A : Finset R, P.Derivable A p := by
            by_contra hno
            have : P.minCostTo c p = ⊤ := P.minCostTo_eq_top_of_not_derivable c hno
            exact hpremFin this
          exact hd) with ⟨A, hA, hAcost⟩
    let B : Finset R := insert r A
    have hderive : P.Derivable B (P.concl r) := by
      apply P.derivable_rule B r (by simp [B])
      intro q hq
      by_cases hqS : q ∈ P.S
      · exact P.derivable_start B hqS
      · have hqact : q ∈ P.activePrem r := Finset.mem_filter.mpr ⟨hq, hqS⟩
        have hqp : q = p := by
          have := Finset.mem_singleton.mp (by simpa [hsingle] using hqact)
          exact this
        subst q
        exact P.derivable_mono (by simp [B]) hA
    have hcostB : ruleCostSum c B ≤ P.dist c p + c r := by
      by_cases hrA : r ∈ A
      · have hB : B = A := by simp [B, hrA]
        rw [hB, hAcost]
        omega
      · have hsum : ruleCostSum c B = c r + ruleCostSum c A := by
          simp [B, ruleCostSum, Finset.sum_insert hrA]
        rw [hsum, hAcost]
        omega
    have hle := P.dist_le_ruleCostSum c hderive
    have hpd := P.premDist_eq_dist_of_singleton c r p hsingle
    rw [hpd]
    omega

noncomputable def thresholdCut (P : RuleSys F R) (c : R → ℕ) (t : ℕ) : Finset R :=
  Finset.univ.filter (fun r : R =>
    (∀ p ∈ P.activePrem r, P.minCostTo c p ≠ ⊤) ∧
    P.premDist c r < t ∧ t ≤ P.dist c (P.concl r))

noncomputable def thresholdPacking (P : RuleSys F R) (c : R → ℕ)
    (C : Finset R) : ℕ :=
  ∑ t ∈ Finset.Icc 1 (P.dist c P.target),
    if P.thresholdCut c t = C then 1 else 0

lemma exists_threshold_rule_of_derive (P : RuleSys F R) (c : R → ℕ)
    (hclass : ∀ r : R, (P.activePrem r).card ≤ 1)
    {A : Finset R} {f : F} (hf : P.Derive A f) {t : ℕ}
    (ht1 : 1 ≤ t) (htf : t ≤ P.dist c f) :
    ∃ r : R, r ∈ A ∧ r ∈ P.thresholdCut c t := by
  classical
  induction hf with
  | start hfS =>
      have hz := P.dist_eq_zero_of_start c hfS
      omega
  | rule r hr hpre ih =>
      have hact : ∀ p ∈ P.activePrem r, P.minCostTo c p ≠ ⊤ := by
        intro p hp
        have hpm : p ∈ P.prem r := (Finset.mem_filter.mp hp).1
        have hD : P.Derivable A p := by
          apply P.mem_closure_of_derive A
          exact hpre p hpm
        have hle := P.minCostTo_le_of_derivable c hD
        intro ht
        rw [ht] at hle
        simp at hle
      rcases P.activePrem_card_le_one_elim r (hclass r) with hempty | ⟨p, hsingle⟩
      · have hpd := P.premDist_eq_zero_of_empty c r hempty
        refine ⟨r, hr, ?_⟩
        have h0lt : P.premDist c r < t := by rw [hpd]; omega
        simpa [thresholdCut, h0lt, htf] using hact
      · have hpdef : p ∈ P.activePrem r := by simp [hsingle]
        have hpPrem : p ∈ P.prem r := (Finset.mem_filter.mp hpdef).1
        have hpDer : P.Derive A p := hpre p hpPrem
        have hpd := P.premDist_eq_dist_of_singleton c r p hsingle
        by_cases htp : t ≤ P.dist c p
        · rcases ih p hpPrem htp with ⟨s, hsA, hsCut⟩
          exact ⟨s, hsA, hsCut⟩
        · have hplt : P.dist c p < t := by omega
          refine ⟨r, hr, ?_⟩
          have hlt' : P.premDist c r < t := by rw [hpd]; exact hplt
          simpa [thresholdCut, hlt', htf] using hact

lemma thresholdCut_isCut (P : RuleSys F R) (c : R → ℕ)
    (hclass : ∀ r : R, (P.activePrem r).card ≤ 1) {t : ℕ}
    (ht1 : 1 ≤ t) (ht2 : t ≤ P.dist c P.target) :
    P.IsCut (P.thresholdCut c t) := by
  intro E hE
  have hd : P.Derive E P.target := (P.derivable_iff_derive E P.target).mp hE
  rcases P.exists_threshold_rule_of_derive c hclass hd ht1 ht2 with ⟨r, hrE, hrC⟩
  exact ⟨r, Finset.mem_inter.mpr ⟨hrC, hrE⟩⟩

lemma thresholdPacking_isPacking (P : RuleSys F R) (c : R → ℕ)
    (hclass : ∀ r : R, (P.activePrem r).card ≤ 1) :
    NatPacking P c (P.thresholdPacking c) := by
  classical
  constructor
  · intro C hC
    by_contra hne
    have hpos : 0 < P.thresholdPacking c C := Nat.pos_of_ne_zero hne
    have hnonempty : (Finset.Icc 1 (P.dist c P.target)).filter
        (fun t => P.thresholdCut c t = C) |>.Nonempty := by
      by_contra hno
      have hz : (Finset.Icc 1 (P.dist c P.target)).filter
          (fun t => P.thresholdCut c t = C) = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hno
      simp [thresholdPacking, hz] at hpos
    rcases hnonempty with ⟨t, ht⟩
    rw [Finset.mem_filter] at ht
    have htI := ht.1
    rw [Finset.mem_Icc] at htI
    have hcut : P.IsCut C := by
      rw [← ht.2]
      exact P.thresholdCut_isCut c hclass htI.1 htI.2
    exact hC hcut
  · intro r
    let I : Finset ℕ := Finset.Icc 1 (P.dist c P.target)
    have h1 : ∀ C : Finset R,
        (if r ∈ C then P.thresholdPacking c C else 0)
          = ∑ t ∈ I,
              if r ∈ C ∧ P.thresholdCut c t = C then 1 else 0 := by
      intro C
      by_cases hrC : r ∈ C
      · simp [thresholdPacking, I, hrC]
      · simp [thresholdPacking, I, hrC]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hinner : ∀ t ∈ I,
        (∑ C : Finset R,
          if r ∈ C ∧ P.thresholdCut c t = C then 1 else 0)
          = if r ∈ P.thresholdCut c t then 1 else 0 := by
      intro t ht
      let C0 := P.thresholdCut c t
      by_cases hmem : r ∈ C0
      · trans (if r ∈ C0 ∧ C0 = C0 then (1 : ℕ) else 0)
        · apply Finset.sum_eq_single C0
          · intro C hC hCne
            have hneq : P.thresholdCut c t ≠ C := by
              intro heq; exact hCne heq.symm
            simp [C0, hneq]
          · intro hCnot
            simp at hCnot
        · have hr' : r ∈ P.thresholdCut c t := hmem
          simp [C0, hmem]
      · -- sum is zero
        trans (0 : ℕ)
        · apply Finset.sum_eq_zero
          intro C hC
          by_cases heq : C0 = C
          · subst C
            simp [C0, hmem]
          · have hneq : P.thresholdCut c t ≠ C := by simpa [C0] using heq
            simp [hneq]
        · have hr' : r ∉ P.thresholdCut c t := hmem
          rw [if_neg hr']
    rw [Finset.sum_congr rfl (fun t ht => hinner t ht)]
    -- bound the number of threshold cuts containing r
    by_cases hact : ∀ p ∈ P.activePrem r, P.minCostTo c p ≠ ⊤
    · let p := P.premDist c r
      let d := P.dist c (P.concl r)
      let b := min (P.dist c P.target) d
      have hsub : ∀ t ∈ I,
          (if r ∈ P.thresholdCut c t then (1 : ℕ) else 0) ≤
            (if t ∈ Finset.Ioc p b then 1 else 0) := by
        intro t htI
        by_cases hmem : r ∈ P.thresholdCut c t
        · rw [if_pos hmem]
          have hfilt := Finset.mem_filter.mp hmem
          have hpt : p < t := hfilt.2.2.1
          have htd : t ≤ d := hfilt.2.2.2
          have htI' := Finset.mem_Icc.mp htI
          have htb : t ≤ b := le_min htI'.2 htd
          have : t ∈ Finset.Ioc p b := Finset.mem_Ioc.mpr ⟨hpt, htb⟩
          simp [this]
        · simp [hmem]
      have hsumle := Finset.sum_le_sum hsub
      have hcardIoc : (∑ t ∈ I,
          if t ∈ Finset.Ioc p b then (1 : ℕ) else 0) ≤ (Finset.Ioc p b).card := by
        calc
          (∑ t ∈ I, if t ∈ Finset.Ioc p b then (1 : ℕ) else 0)
              = (I.filter (fun t => t ∈ Finset.Ioc p b)).card := by
                rw [Finset.card_filter]
          _ ≤ (Finset.Ioc p b).card := by
                apply Finset.card_le_card
                intro t ht
                exact (Finset.mem_filter.mp ht).2
      have hbell : d ≤ p + c r :=
        P.dist_concl_le_premDist_add_cost c r (hclass r) hact
      have hb_le_d : b ≤ d := min_le_right _ _
      have hbd : b - p ≤ c r := by
        have : d - p ≤ c r := by omega
        have : b - p ≤ d - p := Nat.sub_le_sub_right hb_le_d p
        omega
      calc
        (∑ t ∈ I, if r ∈ P.thresholdCut c t then (1 : ℕ) else 0)
          ≤ (∑ t ∈ I, if t ∈ Finset.Ioc p b then (1 : ℕ) else 0) := hsumle
        _ ≤ (Finset.Ioc p b).card := hcardIoc
        _ = b - p := by simp
        _ ≤ c r := hbd
    · -- no cut contains r
      have hzero : ∀ t ∈ I, (if r ∈ P.thresholdCut c t then (1 : ℕ) else 0) = 0 := by
        intro t ht
        have hnot : r ∉ P.thresholdCut c t := by
          intro hmem
          have hf := (Finset.mem_filter.mp hmem).2.1
          exact hact hf
        simp [hnot]
      rw [Finset.sum_eq_zero hzero]
      exact Nat.zero_le _

lemma thresholdPacking_total (P : RuleSys F R) (c : R → ℕ) :
    natTotal (P.thresholdPacking c) = P.dist c P.target := by
  classical
  let I : Finset ℕ := Finset.Icc 1 (P.dist c P.target)
  have h1 : natTotal (P.thresholdPacking c)
      = ∑ t ∈ I, ∑ C : Finset R,
          if P.thresholdCut c t = C then (1 : ℕ) else 0 := by
    unfold natTotal
    simp_rw [thresholdPacking]
    rw [Finset.sum_comm]
  rw [h1]
  have hinner : ∀ t ∈ I,
      (∑ C : Finset R, if P.thresholdCut c t = C then (1 : ℕ) else 0) = 1 := by
    intro t ht
    let C0 := P.thresholdCut c t
    trans (if P.thresholdCut c t = C0 then (1 : ℕ) else 0)
    · apply Finset.sum_eq_single C0
      · intro C hC hne
        have hneq : P.thresholdCut c t ≠ C := Ne.symm hne
        simp [hneq]
      · intro hCnot
        simp at hCnot
    · simp [C0]
  rw [Finset.sum_congr rfl (fun t ht => hinner t ht)]
  rw [Finset.sum_const, smul_eq_mul, mul_one]
  simp [I]

theorem one_nonstart_premise_equality
    (P : RuleSys F R) (c : R → ℕ)
    (hclass : ∀ r : R, (P.activePrem r).card ≤ 1)
    (hder : ∃ A : Finset R, P.Enough A) :
    ∃ E : Finset R,
      P.Enough E ∧
      (∀ B : Finset R, P.Enough B → ruleCostSum c E ≤ ruleCostSum c B) ∧
      NatPacking P c (P.thresholdPacking c) ∧
      natTotal (P.thresholdPacking c) = ruleCostSum c E ∧
      (∀ w : Finset R → ℕ, NatPacking P c w → natTotal w ≤ ruleCostSum c E) ∧
      RatPacking P c (fun C => (P.thresholdPacking c C : ℚ)) ∧
      ratTotal (fun C => (P.thresholdPacking c C : ℚ)) = (ruleCostSum c E : ℚ) ∧
      (∀ w : Finset R → ℚ, RatPacking P c w →
        ratTotal w ≤ (ruleCostSum c E : ℚ)) := by
  classical
  rcases P.exists_derivable_cost_eq_dist c hder with ⟨E, hE, hcost⟩
  have hmin : ∀ B : Finset R, P.Enough B → ruleCostSum c E ≤ ruleCostSum c B := by
    intro B hB
    rw [hcost]
    exact P.dist_le_ruleCostSum c hB
  have hpack := P.thresholdPacking_isPacking c hclass
  have htot := P.thresholdPacking_total c
  have hrat := ratPacking_of_natPacking P c (P.thresholdPacking c) hpack
  refine ⟨E, hE, hmin, hpack, ?_, ?_, hrat, ?_, ?_⟩
  · rw [htot, hcost]
  · intro w hw
    exact natTotal_le_cost_of_enough P c w hw E hE
  · rw [show ratTotal (fun C => (P.thresholdPacking c C : ℚ)) =
        ((natTotal (P.thresholdPacking c) : ℕ) : ℚ) by
      simp [ratTotal, natTotal]]
    rw [htot, hcost]
  · intro w hw
    exact ratTotal_le_cost_of_enough P c w hw E hE

end RuleSys

end OneNonStartPremise

section UnaryTarget

variable {F R : Type*} [DecidableEq F] [DecidableEq R] [Fintype F] [Fintype R]

theorem unary_equality (P : RuleSys F R) (c : R → ℕ)
    (hprem : ∀ r : R, (P.prem r).card ≤ 1)
    (hder : ∃ A : Finset R, P.Enough A) :
    ∃ E : Finset R,
      P.Enough E ∧
      (∀ B : Finset R, P.Enough B → ruleCostSum c E ≤ ruleCostSum c B) ∧
      NatPacking P c (P.thresholdPacking c) ∧
      natTotal (P.thresholdPacking c) = ruleCostSum c E ∧
      RatPacking P c (fun C => (P.thresholdPacking c C : ℚ)) ∧
      ratTotal (fun C => (P.thresholdPacking c C : ℚ)) = (ruleCostSum c E : ℚ) := by
  have hclass : ∀ r : R, (P.activePrem r).card ≤ 1 := by
    intro r
    exact le_trans (Finset.card_filter_le _ _) (hprem r)
  rcases P.one_nonstart_premise_equality c hclass hder with
    ⟨E, hE, hmin, hpack, htot, _, hrat, hratt, _⟩
  exact ⟨E, hE, hmin, hpack, htot, hrat, hratt⟩

end UnaryTarget

section EqualityConverse

variable {F R : Type*} [DecidableEq F] [DecidableEq R] [Fintype F] [Fintype R]

def EqualityForAllCosts (P : RuleSys F R) : Prop :=
  ∀ c : R → ℕ, (∃ A : Finset R, P.Enough A) →
    ∃ E : Finset R, ∃ w : Finset R → ℕ,
      P.Enough E ∧
      (∀ B : Finset R, P.Enough B → ruleCostSum c E ≤ ruleCostSum c B) ∧
      NatPacking P c w ∧ natTotal w = ruleCostSum c E

theorem equality_all_costs_no_rational_advantage
    (P : RuleSys F R) (hEq : EqualityForAllCosts P)
    (c : R → ℕ) (hder : ∃ A : Finset R, P.Enough A)
    (w : Finset R → ℚ) (hw : RatPacking P c w) :
    ∃ v : Finset R → ℕ,
      NatPacking P c v ∧ ratTotal w ≤ (natTotal v : ℚ) := by
  classical
  rcases hEq c hder with ⟨E, v, hE, hmin, hv, hvtot⟩
  refine ⟨v, hv, ?_⟩
  have hle := ratTotal_le_cost_of_enough P c w hw E hE
  rw [hvtot]
  exact hle

end EqualityConverse

section CountermodelTriangle

abbrev KFact := Fin 3 ⊕ Fin 2
abbrev KRule := Fin 3 ⊕ Fin 3

def kStart : KFact := Sum.inr 0
def kTarget : KFact := Sum.inr 1
def kFact (i : Fin 3) : KFact := Sum.inl i
def kToken (i : Fin 3) : KRule := Sum.inl i
def kPair (e : Fin 3) : KRule := Sum.inr e

def kEdge (e : Fin 3) : Fin 3 × Fin 3 :=
  if e = 0 then (0, 1) else if e = 1 then (1, 2) else (0, 2)

def KSystem : RuleSys KFact KRule where
  S := {kStart}
  target := kTarget
  prem := fun r =>
    match r with
    | Sum.inl _ => ∅
    | Sum.inr e =>
        let p := kEdge e
        {kFact p.1, kFact p.2}
  concl := fun r =>
    match r with
    | Sum.inl i => kFact i
    | Sum.inr _ => kTarget

def kUnitCost : KRule → ℕ := fun _ => 1
def kGapCost : KRule → ℕ := fun r =>
  match r with
  | Sum.inl _ => 1
  | Sum.inr _ => 0

lemma k_token_mem_iff (A : Finset KRule) (i : Fin 3) :
    kToken i ∈ A ↔ Sum.inl i ∈ A := Iff.rfl

lemma KSystem_enough_iff (A : Finset KRule) :
    KSystem.Enough A ↔
      (∃ e : Fin 3,
        kPair e ∈ A ∧
        kToken (kEdge e).1 ∈ A ∧
        kToken (kEdge e).2 ∈ A) := by
  classical
  constructor
  · intro h
    have hd := (KSystem.derivable_iff_derive A kTarget).mp h
    generalize hf : kTarget = f at hd
    cases hd with
    | start hS =>
        rw [← hf] at hS
        simp [KSystem, kTarget, kStart] at hS
    | rule r hr hpre =>
        cases r with
        | inl i =>
            simp [KSystem, kTarget, kFact] at hf
        | inr e =>
            refine ⟨e, hr, ?_, ?_⟩
            · have h1 := hpre (kFact (kEdge e).1) (by
                simp [KSystem, kFact, kEdge])
              generalize hg1 : kFact (kEdge e).1 = g1 at h1
              cases h1 with
              | start hS =>
                  rw [← hg1] at hS
                  simp [KSystem, kStart, kFact] at hS
              | rule s hs _ =>
                  cases s with
                  | inl i =>
                      have hi : i = (kEdge e).1 := by
                        simp [KSystem, kFact] at hg1
                        exact hg1.symm
                      simpa [kToken, hi] using hs
                  | inr _ =>
                      simp [KSystem, kTarget, kFact] at hg1
            · have h2 := hpre (kFact (kEdge e).2) (by
                simp [KSystem, kFact, kEdge])
              generalize hg2 : kFact (kEdge e).2 = g2 at h2
              cases h2 with
              | start hS =>
                  rw [← hg2] at hS
                  simp [KSystem, kStart, kFact] at hS
              | rule s hs _ =>
                  cases s with
                  | inl i =>
                      have hi : i = (kEdge e).2 := by
                        simp [KSystem, kFact] at hg2
                        exact hg2.symm
                      simpa [kToken, hi] using hs
                  | inr _ =>
                      simp [KSystem, kTarget, kFact] at hg2
  · rintro ⟨e, hp, h1, h2⟩
    apply KSystem.mem_closure_of_derive A
    apply RuleSys.Derive.rule (kPair e) hp
    intro p hp'
    simp [KSystem, kPair, kEdge] at hp'
    rcases hp' with rfl | rfl
    · apply RuleSys.Derive.rule (kToken (kEdge e).1) h1
      intro q hq; simp [KSystem, kToken] at hq
    · apply RuleSys.Derive.rule (kToken (kEdge e).2) h2
      intro q hq; simp [KSystem, kToken] at hq

lemma KSystem_min_unit :
    ∃ E : Finset KRule, KSystem.Enough E ∧ ruleCostSum kUnitCost E = 3 ∧
      ∀ B : Finset KRule, KSystem.Enough B → 3 ≤ ruleCostSum kUnitCost B := by
  have hE0 : KSystem.Enough ({kToken 0, kToken 1, kPair 0} : Finset KRule) := by
    apply KSystem.mem_closure_of_derive
    apply RuleSys.Derive.rule (kPair 0) (by simp)
    intro p hp
    simp [KSystem, kPair, kEdge] at hp
    rcases hp with rfl | rfl
    · apply RuleSys.Derive.rule (kToken 0) (by simp)
      intro q hq; simp [KSystem, kToken] at hq
    · apply RuleSys.Derive.rule (kToken 1) (by simp)
      intro q hq; simp [KSystem, kToken] at hq
  refine ⟨{kToken 0, kToken 1, kPair 0}, hE0, ?_, ?_⟩
  · simp [ruleCostSum, kUnitCost, kToken, kPair]
  · intro B hB
    rcases (KSystem_enough_iff B).mp hB with ⟨e, hp, h1, h2⟩
    have hsub : ({kPair e, kToken (kEdge e).1, kToken (kEdge e).2} : Finset KRule) ⊆ B := by
      intro r hr
      simp at hr
      rcases hr with rfl | rfl | rfl <;> assumption
    have hcard : ({kPair e, kToken (kEdge e).1, kToken (kEdge e).2} : Finset KRule).card = 3 := by
      fin_cases e <;> decide
    have hcost : ruleCostSum kUnitCost B = B.card := by simp [ruleCostSum, kUnitCost]
    have hcardle := Finset.card_le_card hsub
    omega

lemma KSystem_min_gap :
    ∃ E : Finset KRule, KSystem.Enough E ∧ ruleCostSum kGapCost E = 2 ∧
      ∀ B : Finset KRule, KSystem.Enough B → 2 ≤ ruleCostSum kGapCost B := by
  have hE0 : KSystem.Enough ({kToken 0, kToken 1, kPair 0} : Finset KRule) := by
    apply KSystem.mem_closure_of_derive
    apply RuleSys.Derive.rule (kPair 0) (by simp)
    intro p hp
    simp [KSystem, kPair, kEdge] at hp
    rcases hp with rfl | rfl
    · apply RuleSys.Derive.rule (kToken 0) (by simp)
      intro q hq; simp [KSystem, kToken] at hq
    · apply RuleSys.Derive.rule (kToken 1) (by simp)
      intro q hq; simp [KSystem, kToken] at hq
  refine ⟨{kToken 0, kToken 1, kPair 0}, hE0, ?_, ?_⟩
  · simp [ruleCostSum, kGapCost, kToken, kPair]
  · intro B hB
    rcases (KSystem_enough_iff B).mp hB with ⟨e, hp, h1, h2⟩
    have hne : kToken (kEdge e).1 ≠ kToken (kEdge e).2 := by
      simp [kToken, kEdge]
      fin_cases e <;> decide
    have hcard2 : ({kToken (kEdge e).1, kToken (kEdge e).2} : Finset KRule).card = 2 := by
      simp [hne]
    have hsum : ruleCostSum kGapCost B ≥
        ({kToken (kEdge e).1, kToken (kEdge e).2} : Finset KRule).card := by
      have hsub : ({kToken (kEdge e).1, kToken (kEdge e).2} : Finset KRule) ⊆ B := by
        intro r hr; simp at hr; rcases hr with rfl | rfl <;> assumption
      have hnonneg : ∀ r ∈ B, 0 ≤ kGapCost r := fun r _ => Nat.zero_le _
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := kGapCost) hsub (by
        intro x hxB hxnot; exact Nat.zero_le _)
      have hlhs : (∑ i ∈ ({kToken (kEdge e).1, kToken (kEdge e).2} : Finset KRule), kGapCost i) = 2 := by
        rw [Finset.sum_pair hne]
        simp [kGapCost, kToken]
      rw [hlhs] at this
      unfold ruleCostSum
      omega
    omega

def KUnitNatPacking : Finset KRule → ℕ := fun C =>
  if C = ({kToken 0, kPair 1} : Finset KRule) ∨
     C = ({kToken 1, kPair 2} : Finset KRule) ∨
     C = ({kToken 2, kPair 0} : Finset KRule) then 1 else 0

lemma KUnitNatPacking_isPacking : NatPacking KSystem kUnitCost KUnitNatPacking := by
  classical
  constructor
  · intro C hC
    by_contra hne
    have hpos : 0 < KUnitNatPacking C := Nat.pos_of_ne_zero hne
    simp only [KUnitNatPacking] at hpos
    split_ifs at hpos with h
    rcases h with h | h | h
    · subst C
      apply hC
      intro E hE
      rcases (KSystem_enough_iff E).mp hE with ⟨e, hp, h1, h2⟩
      fin_cases e <;> simp [kPair, kToken, kEdge] at hp h1 h2
      · exact ⟨kToken 0, Finset.mem_inter.mpr ⟨by simp, h1⟩⟩
      · exact ⟨kPair 1, Finset.mem_inter.mpr ⟨by simp, hp⟩⟩
      · exact ⟨kToken 0, Finset.mem_inter.mpr ⟨by simp, h1⟩⟩
    · subst C
      apply hC
      intro E hE
      rcases (KSystem_enough_iff E).mp hE with ⟨e, hp, h1, h2⟩
      fin_cases e <;> simp [kPair, kToken, kEdge] at hp h1 h2
      · exact ⟨kToken 1, Finset.mem_inter.mpr ⟨by simp, h2⟩⟩
      · exact ⟨kToken 1, Finset.mem_inter.mpr ⟨by simp, h1⟩⟩
      · exact ⟨kPair 2, Finset.mem_inter.mpr ⟨by simp, hp⟩⟩
    · subst C
      apply hC
      intro E hE
      rcases (KSystem_enough_iff E).mp hE with ⟨e, hp, h1, h2⟩
      fin_cases e <;> simp [kPair, kToken, kEdge] at hp h1 h2
      · exact ⟨kPair 0, Finset.mem_inter.mpr ⟨by simp, hp⟩⟩
      · exact ⟨kToken 2, Finset.mem_inter.mpr ⟨by simp, h2⟩⟩
      · exact ⟨kToken 2, Finset.mem_inter.mpr ⟨by simp, h2⟩⟩
    · simp at hpos
  · intro r
    cases r with
    | inl i =>
      fin_cases i
      · -- r = kToken 0, unique support {kToken 0, kPair 1}
        have hEq : (∑ C : Finset KRule,
            if kToken 0 ∈ C then KUnitNatPacking C else 0) = 1 := by
          trans (if kToken 0 ∈ ({kToken 0, kPair 1} : Finset KRule)
            then KUnitNatPacking ({kToken 0, kPair 1} : Finset KRule) else 0)
          · apply Finset.sum_eq_single ({kToken 0, kPair 1} : Finset KRule)
            · intro C _ hCne
              by_cases hrC : kToken 0 ∈ C
              · have hvan : KUnitNatPacking C = 0 := by
                  simp only [KUnitNatPacking]
                  split_ifs with h
                  · rcases h with rfl | rfl | rfl
                    · exact absurd rfl hCne
                    · simp [kToken, kPair] at hrC
                    · simp [kToken, kPair] at hrC
                  · rfl
                simp [hrC, hvan]
              · simp [hrC]
            · intro hCnot
              exact (hCnot (Finset.mem_univ _)).elim
          · simp [KUnitNatPacking]
        exact hEq.le
      · -- r = kToken 1, unique support {kToken 1, kPair 2}
        have hEq : (∑ C : Finset KRule,
            if kToken 1 ∈ C then KUnitNatPacking C else 0) = 1 := by
          trans (if kToken 1 ∈ ({kToken 1, kPair 2} : Finset KRule)
            then KUnitNatPacking ({kToken 1, kPair 2} : Finset KRule) else 0)
          · apply Finset.sum_eq_single ({kToken 1, kPair 2} : Finset KRule)
            · intro C _ hCne
              by_cases hrC : kToken 1 ∈ C
              · have hvan : KUnitNatPacking C = 0 := by
                  simp only [KUnitNatPacking]
                  split_ifs with h
                  · rcases h with rfl | rfl | rfl
                    · simp [kToken, kPair] at hrC
                    · exact absurd rfl hCne
                    · simp [kToken, kPair] at hrC
                  · rfl
                simp [hrC, hvan]
              · simp [hrC]
            · intro hCnot
              exact (hCnot (Finset.mem_univ _)).elim
          · simp [KUnitNatPacking]
        exact hEq.le
      · -- r = kToken 2, unique support {kToken 2, kPair 0}
        have hEq : (∑ C : Finset KRule,
            if kToken 2 ∈ C then KUnitNatPacking C else 0) = 1 := by
          trans (if kToken 2 ∈ ({kToken 2, kPair 0} : Finset KRule)
            then KUnitNatPacking ({kToken 2, kPair 0} : Finset KRule) else 0)
          · apply Finset.sum_eq_single ({kToken 2, kPair 0} : Finset KRule)
            · intro C _ hCne
              by_cases hrC : kToken 2 ∈ C
              · have hvan : KUnitNatPacking C = 0 := by
                  simp only [KUnitNatPacking]
                  split_ifs with h
                  · rcases h with rfl | rfl | rfl
                    · simp [kToken, kPair] at hrC
                    · simp [kToken, kPair] at hrC
                    · exact absurd rfl hCne
                  · rfl
                simp [hrC, hvan]
              · simp [hrC]
            · intro hCnot
              exact (hCnot (Finset.mem_univ _)).elim
          · simp [KUnitNatPacking]
        exact hEq.le
    | inr e =>
      fin_cases e
      · -- r = kPair 0, unique support {kToken 2, kPair 0}
        have hEq : (∑ C : Finset KRule,
            if kPair 0 ∈ C then KUnitNatPacking C else 0) = 1 := by
          trans (if kPair 0 ∈ ({kToken 2, kPair 0} : Finset KRule)
            then KUnitNatPacking ({kToken 2, kPair 0} : Finset KRule) else 0)
          · apply Finset.sum_eq_single ({kToken 2, kPair 0} : Finset KRule)
            · intro C _ hCne
              by_cases hrC : kPair 0 ∈ C
              · have hvan : KUnitNatPacking C = 0 := by
                  simp only [KUnitNatPacking]
                  split_ifs with h
                  · rcases h with rfl | rfl | rfl
                    · simp [kToken, kPair] at hrC
                    · simp [kToken, kPair] at hrC
                    · exact absurd rfl hCne
                  · rfl
                simp [hrC, hvan]
              · simp [hrC]
            · intro hCnot
              exact (hCnot (Finset.mem_univ _)).elim
          · simp [KUnitNatPacking]
        exact hEq.le
      · -- r = kPair 1, unique support {kToken 0, kPair 1}
        have hEq : (∑ C : Finset KRule,
            if kPair 1 ∈ C then KUnitNatPacking C else 0) = 1 := by
          trans (if kPair 1 ∈ ({kToken 0, kPair 1} : Finset KRule)
            then KUnitNatPacking ({kToken 0, kPair 1} : Finset KRule) else 0)
          · apply Finset.sum_eq_single ({kToken 0, kPair 1} : Finset KRule)
            · intro C _ hCne
              by_cases hrC : kPair 1 ∈ C
              · have hvan : KUnitNatPacking C = 0 := by
                  simp only [KUnitNatPacking]
                  split_ifs with h
                  · rcases h with rfl | rfl | rfl
                    · exact absurd rfl hCne
                    · simp [kToken, kPair] at hrC
                    · simp [kToken, kPair] at hrC
                  · rfl
                simp [hrC, hvan]
              · simp [hrC]
            · intro hCnot
              exact (hCnot (Finset.mem_univ _)).elim
          · simp [KUnitNatPacking]
        exact hEq.le
      · -- r = kPair 2, unique support {kToken 1, kPair 2}
        have hEq : (∑ C : Finset KRule,
            if kPair 2 ∈ C then KUnitNatPacking C else 0) = 1 := by
          trans (if kPair 2 ∈ ({kToken 1, kPair 2} : Finset KRule)
            then KUnitNatPacking ({kToken 1, kPair 2} : Finset KRule) else 0)
          · apply Finset.sum_eq_single ({kToken 1, kPair 2} : Finset KRule)
            · intro C _ hCne
              by_cases hrC : kPair 2 ∈ C
              · have hvan : KUnitNatPacking C = 0 := by
                  simp only [KUnitNatPacking]
                  split_ifs with h
                  · rcases h with rfl | rfl | rfl
                    · simp [kToken, kPair] at hrC
                    · exact absurd rfl hCne
                    · simp [kToken, kPair] at hrC
                  · rfl
                simp [hrC, hvan]
              · simp [hrC]
            · intro hCnot
              exact (hCnot (Finset.mem_univ _)).elim
          · simp [KUnitNatPacking]
        exact hEq.le

end CountermodelTriangle

end QuantitativeDuality