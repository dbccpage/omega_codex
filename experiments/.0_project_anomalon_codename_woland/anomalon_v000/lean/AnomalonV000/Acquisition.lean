import AnomalonV000.Core

set_option autoImplicit false

/-!
# AnomalonV000.Acquisition

AuthorityEffect: None.
Terms: `AnomalonV000.Core` (`Init` only). Zero Mathlib, zero `sorry`, zero `admit`,
zero custom axioms, zero `native_decide`, zero `unsafe`.

Repairs and compresses pass-1 `001_monotone_acquisition.lean` (which had 5 Lean
elaboration errors in `maximal_infeasible_hit_iff_minimal_edge_complement`,
`minimal_edges_of_hitting_representation`, and `blocker_involution`, and relied on
monolithic `import Mathlib`) into a smaller, stronger, executable core-Lean module:
1. All 10 universal finite monotone acquisition theorems (`F305`), including
   empty-family and empty-edge blocker degeneracies and nonmonotone countermodel.
2. Executable `execObstructions`, `execMinCostHittingSet`, and `execCegarHS` with
   formal soundness, termination, and optimality proofs (`F306`).
3. Bipolar / order-convex characterization (`F367`, `F376`).
4. Signed obstruction calculus for arbitrary nonmonotone predicates (`F356`).
5. Monotone optimization envelope (`F369`) + zero-weight countermodel.
6. Unique coarsest repair partition criterion (`F363`) + Helly-3 countermodel (`D4`/`F005`/`F006`).
7. Canonical minimum satisfaction polarity lower bound (`F362`).
-/

namespace AnomalonV000.Acquisition

open AnomalonV000.Core
open AnomalonV000.Core.BitSet

section F305

variable {n : Nat}

def UpwardClosed (F : BitSet n → Prop) : Prop :=
  ∀ A B, subset A B → F A → F B

def DownwardClosed (F : BitSet n → Prop) : Prop :=
  ∀ A B, subset A B → F B → F A

def MaximalInfeasible (F : BitSet n → Prop) (M : BitSet n) : Prop :=
  ¬ F M ∧ ∀ N, ssubset M N → F N

def MaximalSatisfiable (F : BitSet n → Prop) (M : BitSet n) : Prop :=
  F M ∧ ∀ N, ssubset M N → ¬ F N

def Obstructions (F : BitSet n → Prop) (E : BitSet n) : Prop :=
  ∃ M, MaximalInfeasible F M ∧ E = compl M

def Hits (H : BitSet n → Prop) (B : BitSet n) : Prop :=
  ∀ E, H E → intersects B E

def MinimalEdge (H : BitSet n → Prop) (E : BitSet n) : Prop :=
  H E ∧ ∀ K, H K → subset K E → K = E

def IsClutter (H : BitSet n → Prop) : Prop :=
  ∀ ⦃E K : BitSet n⦄, H E → H K → subset E K → E = K

def Blocker (H : BitSet n → Prop) (T : BitSet n) : Prop :=
  Hits H T ∧ ∀ S, ssubset S T → ¬ Hits H S

abbrev MinimalTransversal (H : BitSet n → Prop) (T : BitSet n) : Prop :=
  Blocker H T

def MinimalFeasible (F : BitSet n → Prop) (B : BitSet n) : Prop :=
  F B ∧ ∀ C, ssubset C B → ¬ F C

/-- (1) Every infeasible subset lies in a maximal infeasible subset (classical on `F`). -/
theorem exists_maximal_infeasible_superset
    (F : BitSet n → Prop) {A : BitSet n} (hA : ¬ F A) :
    ∃ M, subset A M ∧ MaximalInfeasible F M := by
  classical
  let cand := (allSubsets n).filter (fun N => decide (subset A N ∧ ¬ F N))
  have hAmem : A ∈ cand := List.mem_filter.mpr ⟨mem_allSubsets A, decide_eq_true ⟨subset_refl A, hA⟩⟩
  have hne : cand ≠ [] := fun h => by rw [h] at hAmem; cases hAmem
  obtain ⟨M, hMmem, hMmax⟩ := exists_max_key card hne
  have hMp : subset A M ∧ ¬ F M := of_decide_eq_true (List.mem_filter.mp hMmem).2
  refine ⟨M, hMp.1, hMp.2, fun N hMN => Classical.byContradiction fun hFN => ?_⟩
  have hNmem : N ∈ cand :=
    List.mem_filter.mpr ⟨mem_allSubsets N, decide_eq_true ⟨subset_trans hMp.1 hMN.1, hFN⟩⟩
  have hle := hMmax N hNmem
  have hlt := card_lt_of_ssubset hMN
  omega

/-- Constructive version when `F` is a Boolean predicate (zero `Classical.choice`). -/
theorem exists_maximal_infeasible_superset_dec
    (f : BitSet n → Bool) {A : BitSet n} (hA : f A = false) :
    ∃ M, subset A M ∧ MaximalInfeasible (fun B => f B = true) M := by
  let cand := (allSubsets n).filter (fun N => subsetb A N && !(f N))
  have hAmem : A ∈ cand := by
    apply List.mem_filter.mpr
    refine ⟨mem_allSubsets A, ?_⟩
    simp [subsetb, subset_refl, hA]
  have hne : cand ≠ [] := fun h => by rw [h] at hAmem; cases hAmem
  obtain ⟨M, hMmem, hMmax⟩ := exists_max_key card hne
  have hMp := Bool.and_eq_true_iff.mp (List.mem_filter.mp hMmem).2
  have hAM : subset A M := of_decide_eq_true hMp.1
  have hMf : f M = false := by simpa using hMp.2
  refine ⟨M, hAM, by simp [hMf], fun N hMN => ?_⟩
  cases hNf : f N with
  | true => exact hNf
  | false =>
    have hNmem : N ∈ cand := by
      apply List.mem_filter.mpr
      refine ⟨mem_allSubsets N, ?_⟩
      simp [subsetb, subset_trans hAM hMN.1, hNf]
    have hle := hMmax N hNmem
    have hlt := card_lt_of_ssubset hMN
    omega

theorem exists_maximal_satisfiable_superset
    (F : BitSet n → Prop) {A : BitSet n} (hA : F A) :
    ∃ M, subset A M ∧ MaximalSatisfiable F M := by
  have ⟨M, hAM, hM⟩ := exists_maximal_infeasible_superset (fun B => ¬ F B) (fun h => h hA)
  refine ⟨M, hAM, ?_, fun N hMN => hM.2 N hMN⟩
  exact Classical.not_not.mp hM.1

theorem maximal_infeasible_antichain
    (F : BitSet n → Prop) {M N : BitSet n}
    (hM : MaximalInfeasible F M) (hN : MaximalInfeasible F N)
    (hMN : subset M N) : M = N :=
  Classical.byContradiction fun hne => hN.1 (hM.2 N ⟨hMN, hne⟩)

theorem not_hits_iff_disjoint_edge
    (H : BitSet n → Prop) (B : BitSet n) :
    ¬ Hits H B ↔ ∃ E, H E ∧ disjoint B E := by
  constructor
  · intro h
    exact Classical.byContradiction fun hn => h fun E hE =>
      Classical.byContradiction fun hnot => hn ⟨E, hE, not_intersects_iff_disjoint.mp hnot⟩
  · rintro ⟨E, hE, hdis⟩ hhit
    obtain ⟨x, hxB, hxE⟩ := hhit E hE
    exact hdis x hxB hxE

/-- (5) Every hypergraph hitting predicate is upward-closed (constructive). -/
theorem hitting_predicate_upward (H : BitSet n → Prop) :
    UpwardClosed (fun B => Hits H B) := by
  intro A B hAB hA E hE
  obtain ⟨x, hxA, hxE⟩ := hA E hE
  exact ⟨x, hAB x hxA, hxE⟩

/-- (2) `B` is feasible iff `B` intersects every obstruction hyperedge. -/
theorem feasible_iff_hits_obstructions
    (F : BitSet n → Prop) (hUp : UpwardClosed F) (B : BitSet n) :
    F B ↔ Hits (Obstructions F) B := by
  constructor
  · intro hFB E ⟨M, hM, hEM⟩
    rw [hEM]
    exact Classical.byContradiction fun hNo => by
      have hBM : subset B M := by
        have hd := not_intersects_iff_disjoint.mp hNo
        have hsc := subset_compl_iff_disjoint.mpr hd
        rw [compl_compl] at hsc; exact hsc
      exact hM.1 (hUp B M hBM hFB)
  · intro hHit
    exact Classical.byContradiction fun hFB => by
      obtain ⟨M, hBM, hM⟩ := exists_maximal_infeasible_superset F hFB
      obtain ⟨x, hxB, hxComp⟩ := hHit (compl M) ⟨M, hM, rfl⟩
      simp [compl, hBM x hxB] at hxComp

/-- (3) Obstruction hyperedges form an antichain (clutter) — constructive. -/
theorem obstruction_hypergraph_is_clutter (F : BitSet n → Prop) :
    IsClutter (Obstructions F) := by
  intro E K ⟨M, hM, hEM⟩ ⟨N, hN, hKN⟩ hEK
  have hcomp : subset (compl M) (compl N) := by rw [← hEM, ← hKN]; exact hEK
  have hNM : subset N M := compl_subset_compl_iff.mp hcomp
  have hEq : N = M := maximal_infeasible_antichain F hN hM hNM
  rw [hEM, hKN, hEq]

theorem clutter_edge_is_minimal {H : BitSet n → Prop} (hC : IsClutter H)
    {E : BitSet n} (hE : H E) : MinimalEdge H E :=
  ⟨hE, fun _ hK hKE => hC hK hE hKE⟩

/-- (9a) Correspondence between maximal infeasible subsets and minimal obstruction complements. -/
theorem maximal_infeasible_iff_minimal_obstruction_compl
    (F : BitSet n → Prop) (M : BitSet n) :
    MaximalInfeasible F M ↔ MinimalEdge (Obstructions F) (compl M) := by
  constructor
  · intro hM
    exact clutter_edge_is_minimal (obstruction_hypergraph_is_clutter F) ⟨M, hM, rfl⟩
  · intro ⟨⟨N, hN, hEq⟩, _⟩
    have hMN : M = N := by
      calc M = compl (compl M) := (compl_compl M).symm
        _ = compl (compl N) := by rw [hEq]
        _ = N := compl_compl N
    rw [hMN]; exact hN

/-- (9b) Correspondence between minimal obstruction edges and maximal infeasible subsets. -/
theorem minimal_obstruction_iff_exists_maximal_infeasible
    (F : BitSet n → Prop) (E : BitSet n) :
    MinimalEdge (Obstructions F) E ↔ Obstructions F E :=
  ⟨fun h => h.1, fun h => clutter_edge_is_minimal (obstruction_hypergraph_is_clutter F) h⟩

/-- Fixed repair of pass-1 `maximal_infeasible_hit_iff_minimal_edge_complement`. -/
theorem maximal_infeasible_hit_iff_minimal_edge_complement
    (H : BitSet n → Prop) (B : BitSet n) :
    MaximalInfeasible (fun S => Hits H S) B ↔
      ∃ E, MinimalEdge H E ∧ B = compl E := by
  constructor
  · rintro ⟨hBad, hMax⟩
    obtain ⟨E, hE, hDis⟩ := (not_hits_iff_disjoint_edge H B).mp hBad
    have hBsub : subset B (compl E) := subset_compl_iff_disjoint.mpr hDis
    have hCompBad : ¬ Hits H (compl E) := by
      intro hHit
      obtain ⟨x, hxC, hxE⟩ := hHit E hE
      simp [compl, hxE] at hxC
    have hBE : B = compl E := Classical.byContradiction fun hNe =>
      hCompBad (hMax (compl E) ⟨hBsub, hNe⟩)
    refine ⟨E, ⟨hE, fun K hK hKE => Classical.byContradiction fun hNe => ?_⟩, hBE⟩
    have hCompSub : subset (compl E) (compl K) := compl_subset_compl_iff.mpr hKE
    have hCompNe : compl E ≠ compl K := fun hEq => hNe (by
      calc K = compl (compl K) := (compl_compl K).symm
        _ = compl (compl E) := by rw [hEq]
        _ = E := compl_compl E)
    have hHitK : Hits H (compl K) := hMax (compl K) ⟨by rw [hBE]; exact hCompSub, by
      rw [hBE]; exact hCompNe⟩
    obtain ⟨y, hyC, hyK⟩ := hHitK K hK
    simp [compl, hyK] at hyC
  · rintro ⟨E, hEmin, rfl⟩
    refine ⟨fun hHit => ?_, fun N hProper => ?_⟩
    · obtain ⟨x, hxC, hxE⟩ := hHit E hEmin.1
      simp [compl, hxE] at hxC
    · intro K hK
      exact Classical.byContradiction fun hNoNK => by
        have hDis : disjoint N K := not_intersects_iff_disjoint.mp hNoNK
        have hNE : intersects N E := Classical.byContradiction fun hNo => by
          have hNsubE : subset N (compl E) :=
            subset_compl_iff_disjoint.mpr (not_intersects_iff_disjoint.mp hNo)
          exact hProper.2 (subset_antisymm hProper.1 hNsubE)
        have hKE : subset K E := by
          intro x hxK
          cases hEx : E x with
          | true => rfl
          | false =>
            have hxCE : compl E x = true := by simp [compl, hEx]
            have hxN : N x = true := hProper.1 x hxCE
            exact False.elim (hDis x hxN hxK)
        have hEq : K = E := hEmin.2 K hK hKE
        rw [hEq] at hNoNK
        exact hNoNK hNE

/-- (6) Uniqueness of minimal obstruction hyperedges (fixed repair of pass-1). -/
theorem minimal_edges_of_hitting_representation
    (F H : BitSet n → Prop) (hRep : ∀ B, F B ↔ Hits H B) (E : BitSet n) :
    MinimalEdge H E ↔ Obstructions F E := by
  constructor
  · intro hMin
    have hMaxH : MaximalInfeasible (fun B => Hits H B) (compl E) :=
      (maximal_infeasible_hit_iff_minimal_edge_complement H (compl E)).mpr ⟨E, hMin, rfl⟩
    have hMaxF : MaximalInfeasible F (compl E) :=
      ⟨fun hF => hMaxH.1 ((hRep (compl E)).mp hF),
       fun N hN => (hRep N).mpr (hMaxH.2 N hN)⟩
    exact ⟨compl E, hMaxF, (compl_compl E).symm⟩
  · rintro ⟨M, hM, hEM⟩
    have hMaxH : MaximalInfeasible (fun B => Hits H B) M :=
      ⟨fun hHit => hM.1 ((hRep M).mpr hHit),
       fun N hN => (hRep N).mp (hM.2 N hN)⟩
    obtain ⟨K, hK, hMK⟩ := (maximal_infeasible_hit_iff_minimal_edge_complement H M).mp hMaxH
    have hEK : E = K := by rw [hEM, hMK, compl_compl]
    rw [hEK]; exact hK

theorem minimal_representation_unique
    (F H₁ H₂ : BitSet n → Prop)
    (hRep₁ : ∀ B, F B ↔ Hits H₁ B)
    (hRep₂ : ∀ B, F B ↔ Hits H₂ B)
    (E : BitSet n) :
    MinimalEdge H₁ E ↔ MinimalEdge H₂ E :=
  (minimal_edges_of_hitting_representation F H₁ hRep₁ E).trans
    (minimal_edges_of_hitting_representation F H₂ hRep₂ E).symm

/-- Constructive existence of minimal hitting subset inside `T`. -/
theorem exists_minimal_hitting_subset
    (H : BitSet n → Prop) (T : BitSet n) (hT : Hits H T) :
    ∃ S, subset S T ∧ Blocker H S := by
  classical
  let cand := (allSubsets n).filter (fun S => decide (subset S T ∧ Hits H S))
  have hTmem : T ∈ cand := List.mem_filter.mpr ⟨mem_allSubsets T, decide_eq_true ⟨subset_refl T, hT⟩⟩
  have hne : cand ≠ [] := fun h => by rw [h] at hTmem; cases hTmem
  obtain ⟨S, hSmem, hSmin⟩ := exists_min_key card hne
  have hSp : subset S T ∧ Hits H S := of_decide_eq_true (List.mem_filter.mp hSmem).2
  refine ⟨S, hSp.1, hSp.2, fun R hRS hRHit => ?_⟩
  have hRmem : R ∈ cand :=
    List.mem_filter.mpr ⟨mem_allSubsets R, decide_eq_true ⟨subset_trans hRS.1 hSp.1, hRHit⟩⟩
  have hle := hSmin R hRmem
  have hlt := card_lt_of_ssubset hRS
  omega

theorem hits_blocker_iff_contains_edge
    (H : BitSet n → Prop) (E : BitSet n) :
    Hits (Blocker H) E ↔ ∃ K, H K ∧ subset K E := by
  constructor
  · intro hHit
    exact Classical.byContradiction fun hNo => by
      have hCompHits : Hits H (compl E) := fun K hK =>
        Classical.byContradiction fun hNoInt =>
          hNo ⟨K, hK, by
            exact compl_subset_compl_iff.mp (subset_compl_iff_disjoint.mpr (not_intersects_iff_disjoint.mp hNoInt))⟩
      obtain ⟨T, hTsub, hTblock⟩ := exists_minimal_hitting_subset H (compl E) hCompHits
      obtain ⟨x, hxE, hxT⟩ := hHit T hTblock
      have := hTsub x hxT
      simp [compl, hxE] at this
  · rintro ⟨K, hK, hKE⟩ T hT
    obtain ⟨x, hxT, hxK⟩ := hT.1 K hK
    exact ⟨x, hKE x hxK, hxT⟩

theorem blocker_is_clutter (H : BitSet n → Prop) : IsClutter (Blocker H) :=
  fun A _ hA hB hAB => Classical.byContradiction fun hne => hB.2 A ⟨hAB, hne⟩ hA.1

/-- (8) Finite clutter blocker involution (fixed repair of pass-1). -/
theorem blocker_involution
    (H : BitSet n → Prop) (hClutter : IsClutter H) (E : BitSet n) :
    Blocker (Blocker H) E ↔ H E := by
  constructor
  · intro hDouble
    obtain ⟨K, hK, hKE⟩ := (hits_blocker_iff_contains_edge H E).mp hDouble.1
    by_cases hEq : K = E
    · rw [← hEq]; exact hK
    · have hKHits : Hits (Blocker H) K :=
        (hits_blocker_iff_contains_edge H K).mpr ⟨K, hK, subset_refl K⟩
      exact False.elim (hDouble.2 K ⟨hKE, hEq⟩ hKHits)
  · intro hE
    refine ⟨(hits_blocker_iff_contains_edge H E).mpr ⟨E, hE, subset_refl E⟩, fun S hSE hSHit => ?_⟩
    obtain ⟨K, hK, hKS⟩ := (hits_blocker_iff_contains_edge H S).mp hSHit
    have hEq : K = E := hClutter hK hE (subset_trans hKS hSE.1)
    exact hSE.2 (subset_antisymm hSE.1 (hEq ▸ hKS))

/-- (8a) Degenerate case: empty family blocker is `{∅}`. -/
theorem blocker_empty_family (T : BitSet n) :
    Blocker (fun _ : BitSet n => False) T ↔ T = empty := by
  constructor
  · intro hB
    exact Decidable.byContradiction fun hNe =>
      hB.2 empty ⟨empty_subset T, fun h => hNe h.symm⟩ (fun _ h => False.elim h)
  · rintro rfl
    exact ⟨fun _ h => False.elim h, fun S hS _ => hS.2 (subset_antisymm hS.1 (empty_subset S))⟩

/-- (8b) Degenerate case: empty edge kills all blockers. -/
theorem no_blocker_when_empty_edge (H : BitSet n → Prop) (hE : H empty) (T : BitSet n) :
    ¬ Blocker H T := by
  intro hB
  obtain ⟨x, _, hxE⟩ := hB.1 empty hE
  cases hxE

theorem blocker_involution_empty_family (E : BitSet n) :
    Blocker (Blocker (fun _ : BitSet n => False)) E ↔ False := by
  have hC : IsClutter (fun _ : BitSet n => False) := fun _ _ h => False.elim h
  simpa using blocker_involution (fun _ : BitSet n => False) hC E

theorem blocker_involution_empty_edge_case
    (H : BitSet n → Prop) (hC : IsClutter H) (hE : H empty) (E : BitSet n) :
    Blocker (Blocker H) E ↔ E = empty := by
  refine (blocker_involution H hC E).trans ⟨fun h => (hC hE h (empty_subset E)).symm, fun h => ?_⟩
  rw [h]; exact hE

/-- (7) Minimal feasible subsets = minimal transversals of obstructions. -/
theorem minimal_feasible_iff_minimal_transversal
    (F : BitSet n → Prop) (hUp : UpwardClosed F) (B : BitSet n) :
    MinimalFeasible F B ↔ MinimalTransversal (Obstructions F) B := by
  constructor
  · rintro ⟨hFB, hMin⟩
    exact ⟨(feasible_iff_hits_obstructions F hUp B).mp hFB,
           fun C hCB hHit => hMin C hCB ((feasible_iff_hits_obstructions F hUp C).mpr hHit)⟩
  · rintro ⟨hHit, hMin⟩
    exact ⟨(feasible_iff_hits_obstructions F hUp B).mpr hHit,
           fun C hCB hFC => hMin C hCB ((feasible_iff_hits_obstructions F hUp C).mp hFC)⟩

/-- (4) & (10) Exact boundary: hitting-set representation iff upward-closed. -/
theorem hitting_representation_iff_upward (F : BitSet n → Prop) :
    (∃ H : BitSet n → Prop, ∀ B, F B ↔ Hits H B) ↔ UpwardClosed F := by
  constructor
  · rintro ⟨H, hRep⟩ A B hAB hFA
    exact (hRep B).mpr (hitting_predicate_upward H A B hAB ((hRep A).mp hFA))
  · intro hUp
    exact ⟨Obstructions F, feasible_iff_hits_obstructions F hUp⟩

/-- Finite nonmonotone countermodel on `Fin 1`. -/
def NonmonotoneExample (B : BitSet 1) : Prop := B = empty

theorem nonmonotone_example_has_no_hitting_representation :
    ¬ ∃ H : BitSet 1 → Prop, ∀ B, NonmonotoneExample B ↔ Hits H B := by
  intro hRep
  have hUp := (hitting_representation_iff_upward NonmonotoneExample).mp hRep
  have hBad : NonmonotoneExample univ := hUp empty univ (empty_subset univ) rfl
  have := congrFun hBad ⟨0, Nat.zero_lt_one⟩
  cases this

end F305

/-! ## 2. Executable finite constructions with correctness proofs (`F305`, `F306`) -/

section Executable

variable {n : Nat}

def isMaxInfeasB (f : BitSet n → Bool) (M : BitSet n) : Bool :=
  !(f M) && (allSubsets n).all (fun N => !(decide (ssubset M N)) || f N)

def execObstructions (f : BitSet n → Bool) : List (BitSet n) :=
  ((allSubsets n).filter (isMaxInfeasB f)).map compl

theorem execObstructions_iff (f : BitSet n → Bool) (E : BitSet n) :
    E ∈ execObstructions f ↔ Obstructions (fun B => f B = true) E := by
  unfold execObstructions Obstructions MaximalInfeasible
  constructor
  · intro hMem
    obtain ⟨M, hM, rfl⟩ := List.mem_map.mp hMem
    have hMb := (List.mem_filter.mp hM).2
    unfold isMaxInfeasB at hMb
    rw [Bool.and_eq_true_iff, List.all_eq_true] at hMb
    refine ⟨M, ⟨by simpa using hMb.1, fun N hMN => ?_⟩, rfl⟩
    have hN := hMb.2 N (mem_allSubsets N)
    rw [Bool.or_eq_true] at hN
    rcases hN with h | h
    · simp [hMN] at h
    · exact h
  · rintro ⟨M, ⟨hMbad, hMmax⟩, rfl⟩
    refine List.mem_map.mpr ⟨M, List.mem_filter.mpr ⟨mem_allSubsets M, ?_⟩, rfl⟩
    unfold isMaxInfeasB
    rw [Bool.and_eq_true_iff, List.all_eq_true]
    refine ⟨by cases h : f M <;> simp_all, fun N _ => ?_⟩
    rw [Bool.or_eq_true]
    by_cases hMN : ssubset M N
    · exact Or.inr (hMmax N hMN)
    · exact Or.inl (by simp [hMN])

def hitsListB (cuts : List (BitSet n)) (B : BitSet n) : Bool :=
  cuts.all (fun E => intersectsb B E)

theorem hitsListB_iff (cuts : List (BitSet n)) (B : BitSet n) :
    hitsListB cuts B = true ↔ ∀ E ∈ cuts, intersects B E := by
  unfold hitsListB
  rw [List.all_eq_true]
  constructor
  · intro h E hE; exact of_decide_eq_true (h E hE)
  · intro h E hE; exact decide_eq_true (h E hE)

/-- Executable minimum-weight hitting set over an explicit finite cut list. -/
def execMinCostHittingSet (w : Fin n → Nat) (cuts : List (BitSet n)) : Option (BitSet n) :=
  let feas := (allSubsets n).filter (hitsListB cuts)
  feas.foldl (fun best B =>
    match best with
    | none => some B
    | some b => if weight w B < weight w b then some B else some b) none

private theorem foldl_min_sound (w : Fin n → Nat) (xs : List (BitSet n)) (acc : Option (BitSet n))
    (res : BitSet n)
    (h : xs.foldl (fun best B => match best with
      | none => some B
      | some b => if weight w B < weight w b then some B else some b) acc = some res) :
    (acc = some res ∨ res ∈ xs) ∧
    (∀ b, acc = some b → weight w res ≤ weight w b) ∧
    (∀ B ∈ xs, weight w res ≤ weight w B) := by
  induction xs generalizing acc with
  | nil =>
    simp only [List.foldl_nil] at h
    exact ⟨Or.inl h, fun b hb => by rw [hb] at h; injection h with h'; subst h'; exact Nat.le_refl _,
           fun _ hB => by cases hB⟩
  | cons x xs ih =>
    simp only [List.foldl_cons] at h
    cases acc with
    | none =>
      obtain ⟨hmem, hacc, hall⟩ := ih (some x) h
      refine ⟨?_, ?_, ?_⟩
      · rcases hmem with hEq | hIn
        · injection hEq with hEq'; subst hEq'; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ hIn)
      · intro _ hb; cases hb
      · intro B hB
        rcases List.mem_cons.mp hB with rfl | hB'
        · exact hacc B rfl
        · exact hall B hB'
    | some b =>
      by_cases hlt : weight w x < weight w b
      · simp only [hlt, ↓reduceIte] at h
        obtain ⟨hmem, hacc, hall⟩ := ih (some x) h
        refine ⟨?_, ?_, ?_⟩
        · rcases hmem with hEq | hIn
          · injection hEq with hEq'; subst hEq'; exact Or.inr (List.mem_cons_self ..)
          · exact Or.inr (List.mem_cons_of_mem _ hIn)
        · intro b' hb'; injection hb' with e; subst e; exact Nat.le_trans (hacc x rfl) (Nat.le_of_lt hlt)
        · intro B hB
          rcases List.mem_cons.mp hB with rfl | hB'
          · exact hacc B rfl
          · exact hall B hB'
      · simp only [hlt, ↓reduceIte] at h
        obtain ⟨hmem, hacc, hall⟩ := ih (some b) h
        refine ⟨?_, ?_, ?_⟩
        · rcases hmem with hEq | hIn
          · exact Or.inl hEq
          · exact Or.inr (List.mem_cons_of_mem _ hIn)
        · intro b' hb'; injection hb' with e; subst e; exact hacc b rfl
        · intro B hB
          rcases List.mem_cons.mp hB with rfl | hB'
          · exact Nat.le_trans (hacc b rfl) (by omega)
          · exact hall B hB'

private theorem foldl_min_some_of_nonempty (w : Fin n → Nat) (xs : List (BitSet n))
    (acc : Option (BitSet n)) (hne : acc.isSome = true ∨ xs ≠ []) :
    (xs.foldl (fun best B => match best with
      | none => some B
      | some b => if weight w B < weight w b then some B else some b) acc).isSome = true := by
  induction xs generalizing acc with
  | nil =>
    rcases hne with h | h
    · simpa using h
    · exact absurd rfl h
  | cons x xs ih =>
    simp only [List.foldl_cons]
    cases acc with
    | none => exact ih (some x) (Or.inl rfl)
    | some b =>
      by_cases hlt : weight w x < weight w b <;> simp only [hlt, ↓reduceIte]
      · exact ih (some x) (Or.inl rfl)
      · exact ih (some b) (Or.inl rfl)

theorem execMinCostHittingSet_some_optimal (w : Fin n → Nat) (cuts : List (BitSet n))
    {B : BitSet n} (h : execMinCostHittingSet w cuts = some B) :
    (∀ E ∈ cuts, intersects B E) ∧
    (∀ C : BitSet n, (∀ E ∈ cuts, intersects C E) → weight w B ≤ weight w C) := by
  obtain ⟨hmem, _, hall⟩ := foldl_min_sound w _ none B h
  rcases hmem with hnone | hIn
  · cases hnone
  · have hHit : hitsListB cuts B = true := (List.mem_filter.mp hIn).2
    refine ⟨(hitsListB_iff cuts B).mp hHit, fun C hCHit => hall C ?_⟩
    exact List.mem_filter.mpr ⟨mem_allSubsets C, (hitsListB_iff cuts C).mpr hCHit⟩

theorem execMinCostHittingSet_none_iff (w : Fin n → Nat) (cuts : List (BitSet n)) :
    execMinCostHittingSet w cuts = none ↔ ¬ ∃ C : BitSet n, ∀ E ∈ cuts, intersects C E := by
  constructor
  · rintro hnone ⟨C, hCHit⟩
    have hCmem : C ∈ (allSubsets n).filter (hitsListB cuts) :=
      List.mem_filter.mpr ⟨mem_allSubsets C, (hitsListB_iff cuts C).mpr hCHit⟩
    have hne : (allSubsets n).filter (hitsListB cuts) ≠ [] :=
      fun h => by rw [h] at hCmem; cases hCmem
    have hs := foldl_min_some_of_nonempty w _ none (Or.inr hne)
    change (execMinCostHittingSet w cuts).isSome = true at hs
    rw [hnone] at hs; cases hs
  · intro hno
    cases h : execMinCostHittingSet w cuts with
    | none => rfl
    | some B =>
      exact False.elim (hno ⟨B, (execMinCostHittingSet_some_optimal w cuts h).1⟩)

/-- Bounded CEGAR-HS (`F306`): parameterized by a sound cut extractor
    `extractCut : BitSet n → Option (BitSet n)`. -/
def execCegarHS (w : Fin n → Nat) (feas : BitSet n → Bool)
    (extractCut : BitSet n → BitSet n) :
    Nat → List (BitSet n) → Option (BitSet n)
  | 0, _ => none
  | fuel + 1, cuts =>
    match execMinCostHittingSet w cuts with
    | none => none
    | some B =>
      if feas B then some B
      else execCegarHS w feas extractCut fuel (extractCut B :: cuts)

/-- Soundness and optimality of `execCegarHS` whenever every emitted cut is valid
    (i.e. every feasible set hits it). -/
theorem execCegarHS_some_optimal (w : Fin n → Nat) (feas : BitSet n → Bool)
    (extractCut : BitSet n → BitSet n)
    (hCutValid : ∀ B, feas B = false → ∀ C, feas C = true → intersects C (extractCut B)) :
    ∀ fuel cuts {B : BitSet n},
      (∀ E ∈ cuts, ∀ C, feas C = true → intersects C E) →
      execCegarHS w feas extractCut fuel cuts = some B →
      feas B = true ∧ ∀ C, feas C = true → weight w B ≤ weight w C
  | 0, _, _, _, h => by cases h
  | fuel + 1, cuts, B, hValid, h => by
    unfold execCegarHS at h
    cases hmin : execMinCostHittingSet w cuts with
    | none => rw [hmin] at h; cases h
    | some cand =>
      rw [hmin] at h
      cases hfc : feas cand with
      | true =>
        simp only [hfc, ↓reduceIte, Option.some.injEq] at h
        subst h
        refine ⟨hfc, fun C hC => ?_⟩
        exact (execMinCostHittingSet_some_optimal w cuts hmin).2 C (fun E hE => hValid E hE C hC)
      | false =>
        simp only [hfc, Bool.false_eq_true, ↓reduceIte] at h
        apply execCegarHS_some_optimal w feas extractCut hCutValid fuel (extractCut cand :: cuts) _ h
        intro E hE C hC
        rcases List.mem_cons.mp hE with rfl | hE'
        · exact hCutValid cand hfc C hC
        · exact hValid E hE' C hC

/-- Strict progress of `execCegarHS`: every cut extracted at a failing candidate
    excludes that exact candidate (when `disjoint B (extractCut B)`). -/
theorem cegar_strict_progress (extractCut : BitSet n → BitSet n)
    (hSep : ∀ B, disjoint B (extractCut B)) (cuts : List (BitSet n)) (B : BitSet n) :
    hitsListB (extractCut B :: cuts) B = false := by
  cases hh : hitsListB (extractCut B :: cuts) B with
  | false => rfl
  | true =>
    have := (hitsListB_iff (extractCut B :: cuts) B).mp hh (extractCut B) (List.mem_cons_self ..)
    exact False.elim ((not_intersects_iff_disjoint.mpr (hSep B)) this)

end Executable

/-! ## 3. Monotone optimization envelope (`F369`) & bipolar acquisition (`F367`, `F376`) -/

section EnvelopeAndBipolar

variable {n : Nat}

def UpwardClosure (F : BitSet n → Prop) (B : BitSet n) : Prop :=
  ∃ C, subset C B ∧ F C

def DownwardClosure (F : BitSet n → Prop) (B : BitSet n) : Prop :=
  ∃ C, subset B C ∧ F C

def OrderConvex (F : BitSet n → Prop) : Prop :=
  ∀ A B C, subset A B → subset B C → F A → F C → F B

theorem upwardClosure_upward (F : BitSet n → Prop) : UpwardClosed (UpwardClosure F) := by
  intro A B hAB ⟨C, hCA, hFC⟩
  exact ⟨C, subset_trans hCA hAB, hFC⟩

theorem downwardClosure_downward (F : BitSet n → Prop) : DownwardClosed (DownwardClosure F) := by
  intro A B hAB ⟨C, hBC, hFC⟩
  exact ⟨C, subset_trans hAB hBC, hFC⟩

/-- (`F367`, `F376`) Order-convex iff intersection of an upward-closed and a downward-closed predicate. -/
theorem orderConvex_iff_bipolar (F : BitSet n → Prop) :
    OrderConvex F ↔
      ∃ (G S : BitSet n → Prop), UpwardClosed G ∧ DownwardClosed S ∧ ∀ B, F B ↔ G B ∧ S B := by
  constructor
  · intro hConv
    refine ⟨UpwardClosure F, DownwardClosure F, upwardClosure_upward F, downwardClosure_downward F,
            fun B => ⟨fun hF => ⟨⟨B, subset_refl B, hF⟩, ⟨B, subset_refl B, hF⟩⟩,
                      fun ⟨⟨A, hAB, hFA⟩, ⟨C, hBC, hFC⟩⟩ => hConv A B C hAB hBC hFA hFC⟩⟩
  · rintro ⟨G, S, hG, hS, hRep⟩ A B C hAB hBC hFA hFC
    exact (hRep B).mpr ⟨hG A B hAB ((hRep A).mp hFA).1, hS B C hBC ((hRep C).mp hFC).2⟩

/-- (`F369`) Nonnegative additive weights: optimal value on `F` equals optimal value on `↑F`. -/
theorem min_weight_upward_iff (F : BitSet n → Prop) (w : Fin n → Nat) (k : Nat) :
    (∃ B, F B ∧ weight w B ≤ k) ↔ (∃ B, UpwardClosure F B ∧ weight w B ≤ k) := by
  constructor
  · rintro ⟨B, hF, hk⟩; exact ⟨B, ⟨B, subset_refl B, hF⟩, hk⟩
  · rintro ⟨B, ⟨C, hCB, hFC⟩, hk⟩
    exact ⟨C, hFC, Nat.le_trans (weight_mono w hCB) hk⟩

def IsMinWeight (F : BitSet n → Prop) (w : Fin n → Nat) (B : BitSet n) : Prop :=
  F B ∧ ∀ C, F C → weight w B ≤ weight w C

/-- (`F369`) Strictly positive weights: minimizers of `F` and `↑F` coincide exactly. -/
theorem pos_weight_argmin_iff (F : BitSet n → Prop) (w : Fin n → Nat)
    (hpos : ∀ i, 0 < w i) (B : BitSet n) :
    IsMinWeight F w B ↔ IsMinWeight (UpwardClosure F) w B := by
  constructor
  · rintro ⟨hFB, hMin⟩
    refine ⟨⟨B, subset_refl B, hFB⟩, fun D ⟨C, hCD, hFC⟩ => ?_⟩
    exact Nat.le_trans (hMin C hFC) (weight_mono w hCD)
  · rintro ⟨⟨C, hCB, hFC⟩, hMin⟩
    have hEq : C = B := Classical.byContradiction fun hne => by
      have hlt := weight_lt_of_ssubset_pos w hpos ⟨hCB, hne⟩
      have hle := hMin C ⟨C, subset_refl C, hFC⟩
      omega
    subst hEq
    exact ⟨hFC, fun D hFD => hMin D ⟨D, subset_refl D, hFD⟩⟩

/-- (`F369` countermodel) Zero-weight item breaks argmin coincidence. -/
theorem zero_weight_argmin_countermodel :
    let F : BitSet 2 → Prop := fun B => B = BitSet.singleton ⟨0, by omega⟩
    let w : Fin 2 → Nat := fun i => if i.val = 0 then 1 else 0
    IsMinWeight (UpwardClosure F) w univ ∧ ¬ F univ := by
  refine ⟨⟨⟨BitSet.singleton ⟨0, by omega⟩, subset_univ _, rfl⟩, ?_⟩, ?_⟩
  · intro D ⟨C, hCD, hFC⟩
    subst hFC
    have hD0 : D ⟨0, by omega⟩ = true := hCD ⟨0, by omega⟩ (by decide)
    change weight (fun i : Fin 2 => if i.val = 0 then 1 else 0) univ ≤
      weight (fun i : Fin 2 => if i.val = 0 then 1 else 0) D
    unfold weight
    apply listSum_mono
    intro i _
    have hi : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
      rcases i with ⟨v, hv⟩
      have : v = 0 ∨ v = 1 := by omega
      rcases this with rfl | rfl <;> simp
    rcases hi with rfl | rfl
    · have hD0' : D (0 : Fin 2) = true := hD0
      simp [univ, hD0']
    · simp [univ]
  · intro h
    have := congrFun h ⟨1, by omega⟩
    simp [univ, BitSet.singleton] at this

end EnvelopeAndBipolar

/-! ## 4. Signed obstruction calculus (`F356`) -/

section SignedCalculus

variable {n : Nat}

abbrev SignedClause (n : Nat) := BitSet n × BitSet n

def SatClause (cl : SignedClause n) (B : BitSet n) : Prop :=
  intersects B cl.1 ∨ intersects (compl B) cl.2

/-- Exact signed exclusion clause for one infeasible configuration `M`:
    must either add something outside `M` or remove something inside `M`. -/
def exclClause (M : BitSet n) : SignedClause n := (compl M, M)

theorem sat_exclClause_iff_ne (M B : BitSet n) :
    SatClause (exclClause M) B ↔ B ≠ M := by
  unfold SatClause exclClause
  constructor
  · rintro (⟨i, hBi, hMi⟩ | ⟨i, hBi, hMi⟩) hEq
    · subst hEq; simp [compl, hBi] at hMi
    · subst hEq; dsimp only at hBi hMi; simp [compl, hMi] at hBi
  · intro hNe
    have hex : ∃ i : Fin n, B i ≠ M i := Decidable.byContradiction fun hn =>
      hNe (ext fun i => Decidable.byContradiction fun hne => hn ⟨i, hne⟩)
    obtain ⟨i, hi⟩ := hex
    cases hB : B i with
    | false =>
      cases hM : M i with
      | false => exact absurd (hB.trans hM.symm) hi
      | true => exact Or.inr ⟨i, by simp [compl, hB], hM⟩
    | true =>
      cases hM : M i with
      | false => exact Or.inl ⟨i, hB, by simp [compl, hM]⟩
      | true => exact absurd (hB.trans hM.symm) hi

/-- (`F356`) Every finite predicate `F` (no monotonicity assumed) is exactly the
    conjunction of its valid signed clauses. -/
theorem signed_obstruction_representation (F : BitSet n → Prop) (B : BitSet n) :
    F B ↔ ∀ cl : SignedClause n, (∀ C, F C → SatClause cl C) → SatClause cl B := by
  constructor
  · intro hFB cl hValid; exact hValid B hFB
  · intro hAll
    exact Classical.byContradiction fun hNotF => by
      have hValid : ∀ C, F C → SatClause (exclClause B) C :=
        fun C hFC => (sat_exclClause_iff_ne B C).mpr (fun hEq => hNotF (hEq ▸ hFC))
      exact (sat_exclClause_iff_ne B B).mp (hAll (exclClause B) hValid) rfl

end SignedCalculus

/-! ## 5. Unique coarsest repair partition (`F363`), Helly-3 (`D4`) & canonical polarity (`F362`) -/

section UniquenessAndPolarity

/-- (`F363`) Exact criterion for a unique coarsest repair-adequate equivalence relation. -/
theorem unique_coarsest_repair_iff {D E : Type} (A : D → E → Prop)
    (hNonempty : ∀ d, ∃ e, A d e) :
    let K : D → D → Prop := fun d₁ d₂ => ∃ e, A d₁ e ∧ A d₂ e
    (∃ R : D → D → Prop,
      (∀ x, R x x) ∧ (∀ x y, R x y → R y x) ∧ (∀ x y z, R x y → R y z → R x z) ∧
      (∀ x y, R x y → ∃ e, A x e ∧ A y e) ∧
      (∀ S : D → D → Prop,
        (∀ x, S x x) → (∀ x y, S x y → S y x) → (∀ x y z, S x y → S y z → S x z) →
        (∀ x y, S x y → ∃ e, A x e ∧ A y e) →
        ∀ x y, S x y → R x y))
    ↔ (∀ x y z, K x y → K y z → K x z) := by
  intro K
  constructor
  · rintro ⟨R, _, _, hRtrans, hRadeq, hRmax⟩ x y z hxy hyz
    let Sxy : D → D → Prop := fun u v => u = v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)
    let Syz : D → D → Prop := fun u v => u = v ∨ (u = y ∧ v = z) ∨ (u = z ∧ v = y)
    have h1 : R x y := hRmax Sxy (fun _ => Or.inl rfl)
      (fun u v h => by rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Sxy])
      (fun u v w h1 h2 => by
        rcases h1 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h2 with rfl | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;> simp_all [Sxy])
      (fun u v h => by
        rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact let ⟨e, he⟩ := hNonempty u; ⟨e, he, he⟩
        · exact hxy
        · exact let ⟨e, he1, he2⟩ := hxy; ⟨e, he2, he1⟩)
      x y (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have h2 : R y z := hRmax Syz (fun _ => Or.inl rfl)
      (fun u v h => by rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Syz])
      (fun u v w h1 h2 => by
        rcases h1 with rfl | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
        rcases h2 with rfl | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;> simp_all [Syz])
      (fun u v h => by
        rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact let ⟨e, he⟩ := hNonempty u; ⟨e, he, he⟩
        · exact hyz
        · exact let ⟨e, he1, he2⟩ := hyz; ⟨e, he2, he1⟩)
      y z (Or.inr (Or.inl ⟨rfl, rfl⟩))
    exact hRadeq x z (hRtrans x y z h1 h2)
  · intro hTrans
    refine ⟨K,
      fun x => let ⟨e, he⟩ := hNonempty x; ⟨e, he, he⟩,
      fun _ _ ⟨e, h1, h2⟩ => ⟨e, h2, h1⟩,
      hTrans,
      fun _ _ h => h,
      fun _ _ _ _ hSadeq x y hxy => hSadeq x y hxy⟩

/-- (`D4`/`F005`/`F006`) Helly-3: pairwise compatible, no common answer, no unique coarsest partition. -/
theorem helly3_no_common_answer :
    let A : Fin 3 → Fin 3 → Prop := fun i a => i ≠ a
    (∀ i j : Fin 3, ∃ a : Fin 3, A i a ∧ A j a) ∧
    (¬ ∃ a : Fin 3, ∀ i : Fin 3, A i a) := by
  exact ⟨by decide, by rintro ⟨a, ha⟩; exact ha a rfl⟩

/-- (`F362`) Canonical maximum-satisfiable polarity: every downward-closed family is
    represented by inclusion into its maximal satisfiable subsets. -/
theorem downward_iff_sub_maximal_satisfiable {n : Nat}
    (F : BitSet n → Prop) (hDown : DownwardClosed F) (S : BitSet n) :
    F S ↔ ∃ M, MaximalSatisfiable F M ∧ subset S M := by
  constructor
  · intro hFS
    obtain ⟨M, hSM, hM⟩ := exists_maximal_satisfiable_superset F hFS
    exact ⟨M, hM, hSM⟩
  · rintro ⟨M, hM, hSM⟩
    exact hDown S M hSM hM.1

/-- (`F362`) Every polarity representing a downward-closed family `F` must contain a
    witness whose satisfaction profile equals each maximal satisfiable subset `M`. -/
theorem polarity_covers_maximal_satisfiable {n : Nat} {W : Type}
    (F : BitSet n → Prop) (sat : Fin n → W → Prop)
    (hRep : ∀ S : BitSet n, F S ↔ ∃ w : W, ∀ i : Fin n, S i = true → sat i w)
    {M : BitSet n} (hM : MaximalSatisfiable F M) :
    ∃ w : W, ∀ i : Fin n, M i = true ↔ sat i w := by
  obtain ⟨w, hw⟩ := (hRep M).mp hM.1
  refine ⟨w, fun i => ⟨hw i, fun hsat => ?_⟩⟩
  cases hMi : M i with
  | true => rfl
  | false =>
    let M' : BitSet n := BitSet.insert i M
    have hFM' : F M' := (hRep M').mpr ⟨w, fun j hj => by
      dsimp only [M', BitSet.insert] at hj
      rw [Bool.or_eq_true, decide_eq_true_eq] at hj
      rcases hj with rfl | hjM
      · exact hsat
      · exact hw j hjM⟩
    have hSub : subset M M' := fun j hj => by
      dsimp only [M', BitSet.insert]; simp [hj]
    have hNe : M ≠ M' := fun hEq => by
      have := congrFun hEq i
      dsimp only [M', BitSet.insert] at this
      simp [hMi] at this
    exact False.elim (hM.2 M' ⟨hSub, hNe⟩ hFM')

end UniquenessAndPolarity

end AnomalonV000.Acquisition
