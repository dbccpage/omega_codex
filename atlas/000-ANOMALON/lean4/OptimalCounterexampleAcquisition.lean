import Mathlib

namespace OptimalCounterexampleAcquisition

/-! Finite capability sets, necessary obstruction edges, and cost. -/

section Core

variable {U : Type*} [Fintype U] [DecidableEq U]

def cost (w : U → ℕ) (B : Finset U) : ℕ := B.sum w

def Hits (C : Finset (Finset U)) (B : Finset U) : Prop :=
  ∀ H ∈ C, (B ∩ H).Nonempty

def Necessary (F : Finset U → Prop) (H : Finset U) : Prop :=
  ∀ S : Finset U, F S → (S ∩ H).Nonempty

def ValidFamily (F : Finset U → Prop) (C : Finset (Finset U)) : Prop :=
  ∀ H ∈ C, Necessary F H

def UpwardClosed (F : Finset U → Prop) : Prop :=
  ∀ A B : Finset U, A ⊆ B → F A → F B

def IsHittingOpt (w : U → ℕ) (C : Finset (Finset U)) (B : Finset U) : Prop :=
  Hits C B ∧ ∀ S : Finset U, Hits C S → cost w B ≤ cost w S

def GlobalOptimal (w : U → ℕ) (F : Finset U → Prop) (B : Finset U) : Prop :=
  F B ∧ ∀ S : Finset U, F S → cost w B ≤ cost w S

lemma cost_nonnegative (w : U → ℕ) (B : Finset U) : 0 ≤ cost w B :=
  Nat.zero_le _

lemma cost_empty (w : U → ℕ) : cost w (∅ : Finset U) = 0 := by
  simp [cost]

lemma cost_zero_of_zero_weights (w : U → ℕ) (hw : ∀ u : U, w u = 0)
    (B : Finset U) : cost w B = 0 := by
  unfold cost
  apply Finset.sum_eq_zero
  intro u hu
  exact hw u

lemma hits_empty_family (B : Finset U) : Hits (∅ : Finset (Finset U)) B := by
  intro H hH
  simp at hH

lemma validFamily_empty (F : Finset U → Prop) :
    ValidFamily F (∅ : Finset (Finset U)) := by
  intro H hH
  simp at hH

lemma validFamily_insert (F : Finset U → Prop) {C : Finset (Finset U)} {H : Finset U}
    (hC : ValidFamily F C) (hH : Necessary F H) :
    ValidFamily F (insert H C) := by
  intro H' hH'
  rcases Finset.mem_insert.mp hH' with hEq | hHC
  · cases hEq
    exact hH
  · exact hC H' hHC

lemma hits_of_validFamily (F : Finset U → Prop) {C : Finset (Finset U)}
    (hC : ValidFamily F C) {S : Finset U} (hS : F S) : Hits C S := by
  intro H hH
  exact hC H hH S hS

lemma relaxed_infeasible_implies_infeasible (F : Finset U → Prop)
    {C : Finset (Finset U)} (hC : ValidFamily F C)
    (hNo : ∀ S : Finset U, ¬ Hits C S) :
    ∀ S : Finset U, ¬ F S := by
  intro S hS
  exact hNo S (hits_of_validFamily F hC hS)

lemma infeasible_of_empty_necessary (F : Finset U → Prop) {H : Finset U}
    (hEmpty : H = ∅) (hH : Necessary F H) :
    ∀ S : Finset U, ¬ F S := by
  intro S hS
  have hne := hH S hS
  simpa [hEmpty] using hne

lemma empty_constraints_optimum (w : U → ℕ) :
    IsHittingOpt w (∅ : Finset (Finset U)) (∅ : Finset U) := by
  constructor
  · exact hits_empty_family ∅
  · intro S _
    simp [cost]

lemma optimal_empty_constraints_has_zero_cost (w : U → ℕ) {B : Finset U}
    (hB : IsHittingOpt w (∅ : Finset (Finset U)) B) : cost w B = 0 := by
  have hle : cost w B ≤ cost w ∅ := hB.2 ∅ (hits_empty_family ∅)
  rw [cost_empty] at hle
  omega

lemma all_hitting_sets_optimal_zero_cost (w : U → ℕ)
    (hw : ∀ u : U, w u = 0) (C : Finset (Finset U)) {B : Finset U}
    (hB : Hits C B) : IsHittingOpt w C B := by
  refine ⟨hB, ?_⟩
  intro S _
  rw [cost_zero_of_zero_weights w hw B, cost_zero_of_zero_weights w hw S]

lemma zero_cost_multiple_optima [Nonempty U] :
    ∃ B B' : Finset U, B ≠ B' ∧
      IsHittingOpt (fun _ : U => 0) (∅ : Finset (Finset U)) B ∧
      IsHittingOpt (fun _ : U => 0) (∅ : Finset (Finset U)) B' := by
  obtain ⟨u⟩ := ‹Nonempty U›
  have hopt (B : Finset U) :
      IsHittingOpt (fun _ : U => 0) (∅ : Finset (Finset U)) B := by
    exact all_hitting_sets_optimal_zero_cost (fun _ : U => 0) (by intro x; rfl)
      ∅ (hits_empty_family B)
  refine ⟨∅, {u}, ?_, hopt ∅, hopt {u}⟩
  intro hEq
  have hcard := congrArg Finset.card hEq
  simp at hcard

lemma only_empty_finset_of_empty_universe [IsEmpty U] (B : Finset U) : B = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u hu
  exact isEmptyElim u

/-- Every feasible candidate hits every necessary obstruction edge. -/
lemma necessary_family_hits (F : Finset U → Prop) {C : Finset (Finset U)}
    (hC : ValidFamily F C) {S : Finset U} (hS : F S) : Hits C S :=
  hits_of_validFamily F hC hS

end Core

/-! A sound obstruction oracle returns an edge disjoint from the failed candidate. -/

section Oracle

variable {U : Type*} [Fintype U] [DecidableEq U]

structure ObstructionOracle (F : Finset U → Prop) where
  answer : Finset U → Finset U
  disjoint_answer : ∀ B : Finset U, ¬ F B → B ∩ answer B = ∅
  necessary_answer : ∀ B : Finset U, ¬ F B → ∀ S : Finset U,
    F S → (S ∩ answer B).Nonempty

lemma oracle_answer_is_necessary (F : Finset U → Prop) (oracle : ObstructionOracle F)
    {B : Finset U} (hB : ¬ F B) : Necessary F (oracle.answer B) := by
  intro S hS
  exact oracle.necessary_answer B hB S hS

lemma candidate_excluded_after_obstruction (F : Finset U → Prop)
    (oracle : ObstructionOracle F) {B : Finset U} (hB : ¬ F B)
    {C : Finset (Finset U)} (hEdge : oracle.answer B ∈ C) : ¬ Hits C B := by
  intro hHit
  have hne := hHit (oracle.answer B) hEdge
  rw [oracle.disjoint_answer B hB] at hne
  simp at hne

lemma excluded_candidate_cannot_recur (F : Finset U → Prop)
    (oracle : ObstructionOracle F) {B : Finset U} (hB : ¬ F B)
    {C : Finset (Finset U)} (hEdge : oracle.answer B ∈ C)
    {B' : Finset U} (hHit : Hits C B') : B' ≠ B := by
  intro hEq
  subst B'
  exact candidate_excluded_after_obstruction F oracle hB hEdge hHit

lemma new_edge_not_already_discovered (F : Finset U → Prop)
    (oracle : ObstructionOracle F) {B : Finset U} (hB : ¬ F B)
    {C : Finset (Finset U)} (hHit : Hits C B) : oracle.answer B ∉ C := by
  intro hEdge
  exact candidate_excluded_after_obstruction F oracle hB hEdge hHit

lemma valid_family_after_obstruction (F : Finset U → Prop)
    (oracle : ObstructionOracle F) {B : Finset U} {C : Finset (Finset U)}
    (hC : ValidFamily F C) (hB : ¬ F B) :
    ValidFamily F (insert (oracle.answer B) C) := by
  apply validFamily_insert F hC
  exact oracle_answer_is_necessary F oracle hB

lemma empty_obstruction_certifies_infeasibility (F : Finset U → Prop)
    (oracle : ObstructionOracle F) (B : Finset U) (hB : ¬ F B)
    (hEmpty : oracle.answer B = ∅) : ∀ S : Finset U, ¬ F S := by
  apply infeasible_of_empty_necessary F hEmpty
  exact oracle_answer_is_necessary F oracle hB

/-- For upward-closed feasibility, the complement of an infeasible candidate is sound. -/
def complementOracle (F : Finset U → Prop) (hUp : UpwardClosed F) :
    ObstructionOracle F where
  answer B := (Finset.univ : Finset U) \ B
  disjoint_answer := by
    intro B hB
    ext u
    simp [Finset.mem_sdiff]
  necessary_answer := by
    intro B hB S hS
    by_contra hNo
    have hSub : S ⊆ B := by
      intro u huS
      by_contra huB
      apply hNo
      refine ⟨u, Finset.mem_inter.mpr ⟨huS, ?_⟩⟩
      simp [Finset.mem_sdiff, huB]
    exact hB (hUp S B hSub hS)

end Oracle

/-! The relaxed feasible region is the finite set of all hitting candidates. -/

section Relaxation

variable {U : Type*} [Fintype U] [DecidableEq U]

noncomputable def hittingSets (C : Finset (Finset U)) : Finset (Finset U) := by
  classical
  exact ((Finset.univ : Finset U).powerset).filter (fun B => Hits C B)

lemma mem_hittingSets {C : Finset (Finset U)} {B : Finset U} :
    B ∈ hittingSets C ↔ Hits C B := by
  classical
  simp [hittingSets]

noncomputable def relaxedCard (C : Finset (Finset U)) : ℕ := (hittingSets C).card

lemma hittingSets_empty :
    hittingSets (∅ : Finset (Finset U)) = (Finset.univ : Finset U).powerset := by
  classical
  ext B
  simp [hittingSets, Hits]

lemma relaxedCard_empty :
    relaxedCard (∅ : Finset (Finset U)) = ((Finset.univ : Finset U).powerset).card := by
  simp [relaxedCard, hittingSets_empty]

lemma hittingSets_insert_ssubset {C : Finset (Finset U)} {H B : Finset U}
    (hHit : Hits C B) (hDisjoint : B ∩ H = ∅) :
    hittingSets (insert H C) ⊂ hittingSets C := by
  classical
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro S hS
    rw [mem_hittingSets] at hS ⊢
    intro H' hH'
    exact hS H' (Finset.mem_insert_of_mem hH')
  · intro hEq
    have hBmem : B ∈ hittingSets C := mem_hittingSets.mpr hHit
    have hBnot : B ∉ hittingSets (insert H C) := by
      intro hBnew
      have hHhit : (B ∩ H).Nonempty :=
        (mem_hittingSets.mp hBnew) H (Finset.mem_insert_self H C)
      rw [hDisjoint] at hHhit
      simp at hHhit
    exact hBnot (by rw [hEq]; exact hBmem)

lemma relaxedCard_insert_lt {C : Finset (Finset U)} {H B : Finset U}
    (hHit : Hits C B) (hDisjoint : B ∩ H = ∅) :
    relaxedCard (insert H C) < relaxedCard C := by
  unfold relaxedCard
  exact Finset.card_lt_card (hittingSets_insert_ssubset hHit hDisjoint)

end Relaxation

/-! The exhaustive optimizer scans every finite subset and keeps a least-cost hit. It is a specification-level
`noncomputable` definition (it enumerates `Finset.toList`); it is not an executable program. -/

section ExhaustiveOptimizer

variable {U : Type*} [Fintype U] [DecidableEq U]

instance (C : Finset (Finset U)) (B : Finset U) : Decidable (Hits C B) := by
  unfold Hits; infer_instance

def hitsBool (C : Finset (Finset U)) (B : Finset U) : Bool := decide (Hits C B)

lemma hitsBool_eq_true_iff (C : Finset (Finset U)) (B : Finset U) :
    hitsBool C B = true ↔ Hits C B := by
  simp [hitsBool]

noncomputable def allCandidates : List (Finset U) :=
  (Finset.univ : Finset (Finset U)).toList

noncomputable def candidateList (C : Finset (Finset U)) : List (Finset U) :=
  allCandidates.filter (fun B => hitsBool C B)

lemma mem_allCandidates (B : Finset U) : B ∈ allCandidates := by
  simp [allCandidates]

lemma mem_candidateList (C : Finset (Finset U)) (B : Finset U) :
    B ∈ candidateList C ↔ B ∈ allCandidates ∧ Hits C B := by
  simp [candidateList, hitsBool_eq_true_iff]

def pickMin {α : Type*} (key : α → ℕ) : List α → Option α
  | [] => none
  | x :: xs =>
      match pickMin key xs with
      | none => some x
      | some y => if key x ≤ key y then some x else some y

theorem pickMin_none {α : Type*} (key : α → ℕ) :
    ∀ L : List α, pickMin key L = none → L = [] := by
  intro L
  cases L with
  | nil => intro _; rfl
  | cons x xs =>
    intro h
    change (match pickMin key xs with
      | none => some x
      | some y => if key x ≤ key y then some x else some y) = none at h
    cases htail : pickMin key xs with
    | none => simp [htail] at h
    | some y =>
      by_cases hxy : key x ≤ key y
      · simp [htail, hxy] at h
      · simp [htail, hxy] at h

theorem pickMin_spec {α : Type*} (key : α → ℕ) :
    ∀ (L : List α) (B : α), pickMin key L = some B →
      B ∈ L ∧ ∀ S ∈ L, key B ≤ key S := by
  intro L
  induction L with
  | nil =>
    intro B h
    simp [pickMin] at h
  | cons x xs ih =>
    intro B h
    change (match pickMin key xs with
      | none => some x
      | some y => if key x ≤ key y then some x else some y) = some B at h
    cases htail : pickMin key xs with
    | none =>
      have hxs : xs = [] := pickMin_none key xs htail
      have hs : some x = some B := by simpa [htail] using h
      have hEq : x = B := Option.some.inj hs
      subst B
      constructor
      · simp
      · intro S hS
        rw [hxs] at hS
        simp at hS
        subst S
        exact le_rfl
    | some y =>
      have hySpec := ih y htail
      by_cases hxy : key x ≤ key y
      · have hs : some x = some B := by simpa [htail, hxy] using h
        have hEq : x = B := Option.some.inj hs
        subst B
        constructor
        · simp
        · intro S hS
          rcases List.mem_cons.mp hS with hS | hS
          · subst S
            exact le_rfl
          · exact le_trans hxy (hySpec.2 S hS)
      · have hyx : key y ≤ key x := by omega
        have hs : some y = some B := by simpa [htail, hxy] using h
        have hEq : y = B := Option.some.inj hs
        subst B
        constructor
        · exact List.mem_cons.mpr (Or.inr hySpec.1)
        · intro S hS
          rcases List.mem_cons.mp hS with hS | hS
          · subst S
            exact hyx
          · exact hySpec.2 S hS

noncomputable def exhaustiveOptimizer (w : U → ℕ) (C : Finset (Finset U)) : Option (Finset U) :=
  pickMin (cost w) (candidateList C)

theorem exhaustiveOptimizer_some_spec (w : U → ℕ) (C : Finset (Finset U))
    {B : Finset U} (hOpt : exhaustiveOptimizer w C = some B) :
    IsHittingOpt w C B := by
  have hPick := pickMin_spec (cost w) (candidateList C) B hOpt
  have hBspec := (mem_candidateList C B).mp hPick.1
  refine ⟨hBspec.2, ?_⟩
  intro S hS
  have hSmem : S ∈ allCandidates := mem_allCandidates S
  have hScandidate : S ∈ candidateList C :=
    (mem_candidateList C S).mpr ⟨hSmem, hS⟩
  exact hPick.2 S hScandidate

theorem exhaustiveOptimizer_none_spec (w : U → ℕ) (C : Finset (Finset U))
    (hOpt : exhaustiveOptimizer w C = none) :
    ∀ S : Finset U, ¬ Hits C S := by
  intro S hS
  have hScandidate : S ∈ candidateList C :=
    (mem_candidateList C S).mpr ⟨mem_allCandidates S, hS⟩
  have hEmpty : candidateList C = [] := pickMin_none (cost w) _ hOpt
  rw [hEmpty] at hScandidate
  simp at hScandidate

theorem exhaustiveOptimizer_exact (w : U → ℕ) (C : Finset (Finset U)) :
    (∃ S : Finset U, Hits C S) ↔ ∃ B : Finset U, exhaustiveOptimizer w C = some B := by
  constructor
  · rintro ⟨S, hS⟩
    cases hOpt : exhaustiveOptimizer w C with
    | some B => exact ⟨B, rfl⟩
    | none => exact False.elim (exhaustiveOptimizer_none_spec w C hOpt S hS)
  · rintro ⟨B, hOpt⟩
    exact ⟨B, (exhaustiveOptimizer_some_spec w C hOpt).1⟩

end ExhaustiveOptimizer

/-! Counterexample-guided acquisition. The fuel-bounded definition is structurally recursive. -/

section Acquisition

variable {U : Type*} [Fintype U] [DecidableEq U]
variable {F : Finset U → Prop}

inductive AcquireOutcome (U : Type*) where
  | success (B : Finset U)
  | relaxedInfeasible
  | outOfFuel

def acquire (opt : Finset (Finset U) → Option (Finset U))
    (oracle : ObstructionOracle F) (dec : Finset U → Bool) :
    ℕ → Finset (Finset U) → AcquireOutcome U × List (Finset U)
  | 0, C =>
      match opt C with
      | none => (AcquireOutcome.relaxedInfeasible, [])
      | some B =>
          match dec B with
          | true => (AcquireOutcome.success B, [])
          | false => (AcquireOutcome.outOfFuel, [B])
  | n + 1, C =>
      match opt C with
      | none => (AcquireOutcome.relaxedInfeasible, [])
      | some B =>
          match dec B with
          | true => (AcquireOutcome.success B, [])
          | false =>
              let r := acquire opt oracle dec n (insert (oracle.answer B) C)
              (r.1, B :: r.2)

lemma not_feasible_of_dec_false (dec : Finset U → Bool)
    (hDec : ∀ S : Finset U, dec S = true ↔ F S) {B : Finset U}
    (h : dec B = false) : ¬ F B := by
  intro hF
  have hTrue : dec B = true := (hDec B).2 hF
  rw [h] at hTrue
  cases hTrue

theorem acquire_correct
    (opt : Finset (Finset U) → Option (Finset U))
    (oracle : ObstructionOracle F) (dec : Finset U → Bool) (w : U → ℕ)
    (hOptSome : ∀ C B, opt C = some B → IsHittingOpt w C B)
    (hOptNone : ∀ C, opt C = none → ∀ S, ¬ Hits C S)
    (hDec : ∀ S : Finset U, dec S = true ↔ F S) :
    ∀ (n : ℕ) (C : Finset (Finset U)), ValidFamily F C → relaxedCard C ≤ n →
      (∃ B : Finset U,
        (acquire opt oracle dec n C).1 = AcquireOutcome.success B ∧
          GlobalOptimal w F B) ∨
      ((acquire opt oracle dec n C).1 = AcquireOutcome.relaxedInfeasible ∧
        ∀ S : Finset U, ¬ F S) := by
  intro n
  induction n with
  | zero =>
    intro C hValid hRank
    have hRankZero : relaxedCard C = 0 := by omega
    have hCard : (hittingSets C).card = 0 := by
      simpa [relaxedCard] using hRankZero
    have hEmpty : hittingSets C = ∅ := Finset.card_eq_zero.mp hCard
    have hNoHits : ∀ S : Finset U, ¬ Hits C S := by
      intro S hS
      have hMem : S ∈ hittingSets C := mem_hittingSets.mpr hS
      rw [hEmpty] at hMem
      simp at hMem
    cases hOpt : opt C with
    | none =>
      right
      constructor
      · simp [acquire, hOpt]
      · intro S hFS
        exact hNoHits S (hits_of_validFamily F hValid hFS)
    | some B =>
      have hHit : Hits C B := (hOptSome C B hOpt).1
      exact False.elim (hNoHits B hHit)
  | succ n ih =>
    intro C hValid hRank
    cases hOpt : opt C with
    | none =>
      right
      constructor
      · simp [acquire, hOpt]
      · intro S hFS
        exact hOptNone C hOpt S (hits_of_validFamily F hValid hFS)
    | some B =>
      have hBOpt : IsHittingOpt w C B := hOptSome C B hOpt
      cases hDecB : dec B with
      | true =>
        have hFB : F B := (hDec B).mp hDecB
        left
        refine ⟨B, ?_, ?_⟩
        · simp [acquire, hOpt, hDecB]
        · refine ⟨hFB, ?_⟩
          intro S hFS
          exact hBOpt.2 S (hits_of_validFamily F hValid hFS)
      | false =>
        have hNotF : ¬ F B := not_feasible_of_dec_false dec hDec hDecB
        have hValid' : ValidFamily F (insert (oracle.answer B) C) :=
          valid_family_after_obstruction F oracle hValid hNotF
        have hRank' : relaxedCard (insert (oracle.answer B) C) ≤ n := by
          have hLt : relaxedCard (insert (oracle.answer B) C) < relaxedCard C :=
            relaxedCard_insert_lt hBOpt.1 (oracle.disjoint_answer B hNotF)
          omega
        have hIH := ih (insert (oracle.answer B) C) hValid' hRank'
        have hRun : (acquire opt oracle dec (n + 1) C).1 =
            (acquire opt oracle dec n (insert (oracle.answer B) C)).1 := by
          simp [acquire, hOpt, hDecB]
        rcases hIH with ⟨B', hSuccess, hGlobal⟩ | ⟨hInfeasible, hNoFeasible⟩
        · left
          refine ⟨B', ?_, hGlobal⟩
          rw [hRun, hSuccess]
        · right
          exact ⟨by rw [hRun, hInfeasible], hNoFeasible⟩

theorem abstract_acquisition_terminates
    (opt : Finset (Finset U) → Option (Finset U))
    (oracle : ObstructionOracle F) (dec : Finset U → Bool) (w : U → ℕ)
    (hOptSome : ∀ C B, opt C = some B → IsHittingOpt w C B)
    (hOptNone : ∀ C, opt C = none → ∀ S, ¬ Hits C S)
    (hDec : ∀ S : Finset U, dec S = true ↔ F S) :
    (acquire opt oracle dec ((Finset.univ : Finset U).powerset).card
      (∅ : Finset (Finset U))).1 ≠ AcquireOutcome.outOfFuel := by
  have hBound : relaxedCard (∅ : Finset (Finset U)) ≤
      ((Finset.univ : Finset U).powerset).card := by
    rw [relaxedCard_empty]
  rcases acquire_correct opt oracle dec w hOptSome hOptNone hDec
      ((Finset.univ : Finset U).powerset).card ∅ (validFamily_empty F) hBound with
    ⟨B, hSuccess, _⟩ | ⟨hInfeasible, _⟩
  · intro hBad
    rw [hSuccess] at hBad
    cases hBad
  · intro hBad
    rw [hInfeasible] at hBad
    cases hBad

lemma trace_candidates_hit
    (opt : Finset (Finset U) → Option (Finset U))
    (oracle : ObstructionOracle F) (dec : Finset U → Bool)
    (hOptHit : ∀ C B, opt C = some B → Hits C B) :
    ∀ (n : ℕ) (C : Finset (Finset U)) (B : Finset U),
      B ∈ (acquire opt oracle dec n C).2 → Hits C B := by
  intro n
  induction n with
  | zero =>
    intro C B hMem
    cases hOpt : opt C with
    | none =>
      have hFalse : B ∈ ([] : List (Finset U)) := by simpa [acquire, hOpt] using hMem
      simp at hFalse
    | some B₀ =>
      have hHit := hOptHit C B₀ hOpt
      cases hDecB : dec B₀ with
      | true =>
        have hFalse : B ∈ ([] : List (Finset U)) := by
          simpa [acquire, hOpt, hDecB] using hMem
        simp at hFalse
      | false =>
        have hEq : B = B₀ := by simpa [acquire, hOpt, hDecB] using hMem
        rw [hEq]
        exact hHit
  | succ n ih =>
    intro C B hMem
    cases hOpt : opt C with
    | none =>
      have hFalse : B ∈ ([] : List (Finset U)) := by simpa [acquire, hOpt] using hMem
      simp at hFalse
    | some B₀ =>
      have hHit₀ := hOptHit C B₀ hOpt
      cases hDecB : dec B₀ with
      | true =>
        have hFalse : B ∈ ([] : List (Finset U)) := by
          simpa [acquire, hOpt, hDecB] using hMem
        simp at hFalse
      | false =>
        have hCons : B ∈ B₀ ::
            (acquire opt oracle dec n (insert (oracle.answer B₀) C)).2 := by
          simpa [acquire, hOpt, hDecB] using hMem
        rcases List.mem_cons.mp hCons with hEq | hTail
        · rw [hEq]
          exact hHit₀
        · intro H hH
          exact ih (insert (oracle.answer B₀) C) B hTail H
            (Finset.mem_insert_of_mem hH)

theorem acquire_trace_nodup
    (opt : Finset (Finset U) → Option (Finset U))
    (oracle : ObstructionOracle F) (dec : Finset U → Bool) (w : U → ℕ)
    (hOptSome : ∀ C B, opt C = some B → IsHittingOpt w C B)
    (hDec : ∀ S : Finset U, dec S = true ↔ F S) :
    ∀ (n : ℕ) (C : Finset (Finset U)), (acquire opt oracle dec n C).2.Nodup := by
  have hOptHit : ∀ C B, opt C = some B → Hits C B := by
    intro C B h
    exact (hOptSome C B h).1
  intro n
  induction n with
  | zero =>
    intro C
    cases hOpt : opt C with
    | none => simp [acquire, hOpt]
    | some B =>
      cases hDecB : dec B with
      | true => simp [acquire, hOpt, hDecB]
      | false => simp [acquire, hOpt, hDecB]
  | succ n ih =>
    intro C
    cases hOpt : opt C with
    | none => simp [acquire, hOpt]
    | some B =>
      cases hDecB : dec B with
      | true => simp [acquire, hOpt, hDecB]
      | false =>
        have hNotF : ¬ F B := not_feasible_of_dec_false dec hDec hDecB
        have hNotMem : B ∉ (acquire opt oracle dec n (insert (oracle.answer B) C)).2 := by
          intro hMem
          have hHit := trace_candidates_hit opt oracle dec hOptHit n
            (insert (oracle.answer B) C) B hMem
          have hEdgeHit := hHit (oracle.answer B) (Finset.mem_insert_self _ _)
          have hDis := oracle.disjoint_answer B hNotF
          simpa [hDis] using hEdgeHit
        have hTail : (acquire opt oracle dec n (insert (oracle.answer B) C)).2.Nodup :=
          ih (insert (oracle.answer B) C)
        have hCons :
            (B :: (acquire opt oracle dec n (insert (oracle.answer B) C)).2).Nodup :=
          List.nodup_cons.mpr ⟨hNotMem, hTail⟩
        simpa [acquire, hOpt, hDecB] using hCons

lemma list_length_le_finset_card {α : Type*} [DecidableEq α] (s : Finset α)
    (l : List α) (hNodup : l.Nodup) (hSub : l.toFinset ⊆ s) : l.length ≤ s.card := by
  calc
    l.length = l.toFinset.card := (List.toFinset_card_of_nodup hNodup).symm
    _ ≤ s.card := Finset.card_le_card hSub

theorem unsuccessful_iterations_bounded
    (opt : Finset (Finset U) → Option (Finset U))
    (oracle : ObstructionOracle F) (dec : Finset U → Bool) (w : U → ℕ)
    (hOptSome : ∀ C B, opt C = some B → IsHittingOpt w C B)
    (hDec : ∀ S : Finset U, dec S = true ↔ F S)
    (n : ℕ) (C : Finset (Finset U)) :
    (acquire opt oracle dec n C).2.length ≤
      ((Finset.univ : Finset U).powerset).card := by
  apply list_length_le_finset_card _ _
    (acquire_trace_nodup opt oracle dec w hOptSome hDec n C)
  intro B hB
  exact Finset.mem_powerset.mpr (Finset.subset_univ B)

theorem executable_acquisition_correct
    (w : U → ℕ) (F : Finset U → Prop) (feas : Finset U → Bool)
    (hFeas : ∀ S : Finset U, feas S = true ↔ F S)
    (oracle : ObstructionOracle F) :
    (∃ B : Finset U,
        (acquire (exhaustiveOptimizer w) oracle feas
          ((Finset.univ : Finset U).powerset).card (∅ : Finset (Finset U))).1 =
            AcquireOutcome.success B ∧ GlobalOptimal w F B) ∨
    ((acquire (exhaustiveOptimizer w) oracle feas
        ((Finset.univ : Finset U).powerset).card (∅ : Finset (Finset U))).1 =
          AcquireOutcome.relaxedInfeasible ∧ ∀ S : Finset U, ¬ F S) := by
  have hOptSome : ∀ C B, exhaustiveOptimizer w C = some B → IsHittingOpt w C B := by
    intro C B h
    exact exhaustiveOptimizer_some_spec w C h
  have hOptNone : ∀ C, exhaustiveOptimizer w C = none → ∀ S, ¬ Hits C S := by
    intro C h S
    exact exhaustiveOptimizer_none_spec w C h S
  have hBound : relaxedCard (∅ : Finset (Finset U)) ≤
      ((Finset.univ : Finset U).powerset).card := by
    rw [relaxedCard_empty]
  exact acquire_correct (exhaustiveOptimizer w) oracle feas w hOptSome hOptNone hFeas
    ((Finset.univ : Finset U).powerset).card ∅ (validFamily_empty F) hBound

theorem executable_acquisition_terminates
    (w : U → ℕ) (F : Finset U → Prop) (feas : Finset U → Bool)
    (hFeas : ∀ S : Finset U, feas S = true ↔ F S)
    (oracle : ObstructionOracle F) :
    (acquire (exhaustiveOptimizer w) oracle feas
      ((Finset.univ : Finset U).powerset).card (∅ : Finset (Finset U))).1 ≠
        AcquireOutcome.outOfFuel := by
  rcases executable_acquisition_correct w F feas hFeas oracle with
    ⟨B, hSuccess, _⟩ | ⟨hInfeasible, _⟩
  · intro hBad
    rw [hSuccess] at hBad
    cases hBad
  · intro hBad
    rw [hInfeasible] at hBad
    cases hBad

end Acquisition

end OptimalCounterexampleAcquisition

#print axioms OptimalCounterexampleAcquisition.acquire_correct
#print axioms OptimalCounterexampleAcquisition.abstract_acquisition_terminates
#print axioms OptimalCounterexampleAcquisition.exhaustiveOptimizer_some_spec
#print axioms OptimalCounterexampleAcquisition.exhaustiveOptimizer_none_spec
#print axioms OptimalCounterexampleAcquisition.executable_acquisition_correct
#print axioms OptimalCounterexampleAcquisition.unsuccessful_iterations_bounded
#print axioms OptimalCounterexampleAcquisition.complementOracle
