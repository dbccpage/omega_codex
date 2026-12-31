import Core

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
   soundness and optimality proofs (`F306`); termination is proved for `acquire`.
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

/-! ## 5. Optimal counterexample acquisition (`002`) & infinite / exponential separations -/

section CegarCompletenessAndOracleBounds

variable {n : Nat}

def Necessary (F : BitSet n → Prop) (H : BitSet n) : Prop :=
  ∀ S : BitSet n, F S → intersects S H

def ValidCutList (F : BitSet n → Prop) (cuts : List (BitSet n)) : Prop :=
  ∀ H ∈ cuts, Necessary F H

def IsHittingOpt (w : Fin n → Nat) (cuts : List (BitSet n)) (B : BitSet n) : Prop :=
  (∀ E ∈ cuts, intersects B E) ∧
  ∀ C : BitSet n, (∀ E ∈ cuts, intersects C E) → weight w B ≤ weight w C

def GlobalOptimal (w : Fin n → Nat) (F : BitSet n → Prop) (B : BitSet n) : Prop :=
  F B ∧ ∀ C : BitSet n, F C → weight w B ≤ weight w C

theorem validCutList_nil (F : BitSet n → Prop) : ValidCutList F [] :=
  fun _ h => by cases h

theorem validCutList_cons {F : BitSet n → Prop} {H : BitSet n} {cuts : List (BitSet n)}
    (hH : Necessary F H) (hC : ValidCutList F cuts) : ValidCutList F (H :: cuts) := by
  intro E hE
  rcases List.mem_cons.mp hE with rfl | hE'
  · exact hH
  · exact hC E hE'

theorem hits_of_validCutList {F : BitSet n → Prop} {cuts : List (BitSet n)}
    (hC : ValidCutList F cuts) {S : BitSet n} (hS : F S) :
    ∀ E ∈ cuts, intersects S E :=
  fun E hE => hC E hE S hS

theorem relaxed_infeasible_implies_infeasible {F : BitSet n → Prop} {cuts : List (BitSet n)}
    (hC : ValidCutList F cuts) (hNo : ∀ S : BitSet n, ¬ ∀ E ∈ cuts, intersects S E) :
    ∀ S : BitSet n, ¬ F S :=
  fun S hS => hNo S (hits_of_validCutList hC hS)

theorem infeasible_of_empty_necessary {F : BitSet n → Prop} (hH : Necessary F empty) :
    ∀ S : BitSet n, ¬ F S := by
  intro S hS
  obtain ⟨i, _, hE⟩ := hH S hS
  cases hE

private theorem weight_empty_eq (w : Fin n → Nat) : weight w empty = 0 := by
  have haux : ∀ (xs : List (Fin n)), listSum (fun i : Fin n => if (empty : BitSet n) i then w i else 0) xs = 0 := by
    intro xs; induction xs with
    | nil => rfl
    | cons x xs ih =>
      have h0 : (if (empty : BitSet n) x = true then w x else 0) = 0 := rfl
      simp only [listSum, h0, Nat.zero_add]
      exact ih
  exact haux (List.finRange n)

theorem empty_constraints_optimum (w : Fin n → Nat) :
    IsHittingOpt w [] empty := by
  constructor
  · intro _ h; cases h
  · intro _ _; rw [weight_empty_eq]; exact Nat.zero_le _

theorem optimal_empty_constraints_has_zero_cost (w : Fin n → Nat) {B : BitSet n}
    (hB : IsHittingOpt w [] B) : weight w B = 0 := by
  have hle : weight w B ≤ weight w empty := hB.2 empty (fun _ h => by cases h)
  rw [weight_empty_eq] at hle
  omega

theorem zero_cost_multiple_optima (hn : 0 < n) :
    ∃ B B' : BitSet n, B ≠ B' ∧
      IsHittingOpt (fun _ => 0) [] B ∧ IsHittingOpt (fun _ => 0) [] B' := by
  have hw0 : ∀ S : BitSet n, weight (fun _ => 0) S = 0 := by
    intro S
    have haux : ∀ (xs : List (Fin n)), listSum (fun i : Fin n => if S i then 0 else 0) xs = 0 := by
      intro xs; induction xs with
      | nil => rfl
      | cons x xs ih =>
        change (if S x = true then 0 else 0) + listSum (fun i => if S i = true then 0 else 0) xs = 0
        cases S x <;> simpa using ih
    exact haux (List.finRange n)
  refine ⟨empty, BitSet.singleton ⟨0, hn⟩, ?_, ?_, ?_⟩
  · intro hEq
    have := congrFun hEq ⟨0, hn⟩
    simp [empty, BitSet.singleton] at this
  · constructor
    · intro _ h; cases h
    · intro C _; rw [hw0, hw0]; exact Nat.le_refl 0
  · constructor
    · intro _ h; cases h
    · intro C _; rw [hw0, hw0]; exact Nat.le_refl 0

theorem only_empty_bitset_of_zero (B : BitSet 0) : B = empty :=
  ext fun i => Fin.elim0 i

structure ObstructionOracle (F : BitSet n → Prop) where
  answer : BitSet n → BitSet n
  disjoint_answer : ∀ B : BitSet n, ¬ F B → disjoint B (answer B)
  necessary_answer : ∀ B : BitSet n, ¬ F B → Necessary F (answer B)

def complementOracle (F : BitSet n → Prop) (hUp : UpwardClosed F) : ObstructionOracle F where
  answer B := compl B
  disjoint_answer := fun B _ i hB hC => by simp [compl, hB] at hC
  necessary_answer := fun B hB S hS =>
    Classical.byContradiction fun hNo => by
      have hDis : disjoint S (compl B) := not_intersects_iff_disjoint.mp hNo
      have hSub : subset S B := fun i hSi => by
        cases hBi : B i with
        | true => rfl
        | false => exact False.elim (hDis i hSi (by simp [compl, hBi]))
      exact hB (hUp S B hSub hS)

/-- Role B finding on `002`: an `ObstructionOracle` exists iff `F` is upward-closed. -/
theorem obstructionOracle_iff_upwardClosed (F : BitSet n → Prop) :
    Nonempty (ObstructionOracle F) ↔ UpwardClosed F := by
  constructor
  · rintro ⟨oracle⟩ A B hAB hFA
    exact Classical.byContradiction fun hNotFB => by
      obtain ⟨i, hAi, hAns⟩ := oracle.necessary_answer B hNotFB A hFA
      exact oracle.disjoint_answer B hNotFB i (hAB i hAi) hAns
  · intro hUp
    exact ⟨complementOracle F hUp⟩

theorem excluded_candidate_cannot_recur {F : BitSet n → Prop}
    (oracle : ObstructionOracle F) {B : BitSet n} (hB : ¬ F B)
    {cuts : List (BitSet n)} (hEdge : oracle.answer B ∈ cuts)
    {B' : BitSet n} (hHit : ∀ E ∈ cuts, intersects B' E) : B' ≠ B := by
  intro hEq; subst hEq
  exact (not_intersects_iff_disjoint.mpr (oracle.disjoint_answer _ hB)) (hHit _ hEdge)

theorem new_edge_not_already_discovered {F : BitSet n → Prop}
    (oracle : ObstructionOracle F) {B : BitSet n} (hB : ¬ F B)
    {cuts : List (BitSet n)} (hHit : ∀ E ∈ cuts, intersects B E) :
    oracle.answer B ∉ cuts := by
  intro hEdge
  exact (not_intersects_iff_disjoint.mpr (oracle.disjoint_answer B hB)) (hHit _ hEdge)

theorem empty_obstruction_certifies_infeasibility {F : BitSet n → Prop}
    (oracle : ObstructionOracle F) (B : BitSet n) (hB : ¬ F B)
    (hEmpty : oracle.answer B = empty) : ∀ S : BitSet n, ¬ F S :=
  infeasible_of_empty_necessary (hEmpty ▸ oracle.necessary_answer B hB)

def relaxedCard (cuts : List (BitSet n)) : Nat :=
  ((allSubsets n).filter (hitsListB cuts)).length

theorem relaxedCard_nil : relaxedCard ([] : List (BitSet n)) = 2 ^ n := by
  have hall : (allSubsets n).filter (hitsListB ([] : List (BitSet n))) = allSubsets n := by
    apply List.filter_eq_self.mpr
    intro B _
    simp [hitsListB]
  unfold relaxedCard
  rw [hall, allSubsets_length]

theorem relaxedCard_cons_lt {cuts : List (BitSet n)} {H B : BitSet n}
    (hHit : ∀ E ∈ cuts, intersects B E) (hDis : disjoint B H) :
    relaxedCard (H :: cuts) < relaxedCard cuts := by
  apply list_filter_length_lt_of_witness (hitsListB (H :: cuts)) (hitsListB cuts) (allSubsets n)
  · intro A _ hA
    rw [hitsListB_iff] at hA ⊢
    exact fun E hE => hA E (List.mem_cons_of_mem _ hE)
  · exact mem_allSubsets B
  · exact (hitsListB_iff cuts B).mpr hHit
  · cases hh : hitsListB (H :: cuts) B with
    | false => rfl
    | true =>
      have := (hitsListB_iff (H :: cuts) B).mp hh H (List.mem_cons_self ..)
      exact False.elim ((not_intersects_iff_disjoint.mpr hDis) this)

inductive AcquireOutcome (n : Nat) : Type
  | success (B : BitSet n)
  | relaxedInfeasible
  | outOfFuel
  deriving DecidableEq

def acquire {F : BitSet n → Prop}
    (opt : List (BitSet n) → Option (BitSet n))
    (oracle : ObstructionOracle F)
    (dec : BitSet n → Bool) :
    Nat → List (BitSet n) → AcquireOutcome n × List (BitSet n)
  | 0, cuts =>
    match opt cuts with
    | none => (AcquireOutcome.relaxedInfeasible, [])
    | some B =>
      if dec B then (AcquireOutcome.success B, [])
      else (AcquireOutcome.outOfFuel, [B])
  | fuel + 1, cuts =>
    match opt cuts with
    | none => (AcquireOutcome.relaxedInfeasible, [])
    | some B =>
      if dec B then (AcquireOutcome.success B, [])
      else
        let r := acquire opt oracle dec fuel (oracle.answer B :: cuts)
        (r.1, B :: r.2)

private theorem not_feasible_of_dec_false {F : BitSet n → Prop} (dec : BitSet n → Bool)
    (hDec : ∀ S, dec S = true ↔ F S) {B : BitSet n} (h : dec B = false) : ¬ F B := by
  intro hF
  have ht := (hDec B).mpr hF
  rw [h] at ht; cases ht

theorem acquire_correct {F : BitSet n → Prop}
    (opt : List (BitSet n) → Option (BitSet n))
    (oracle : ObstructionOracle F) (dec : BitSet n → Bool) (w : Fin n → Nat)
    (hOptSome : ∀ cuts B, opt cuts = some B → IsHittingOpt w cuts B)
    (hOptNone : ∀ cuts, opt cuts = none → ∀ S, ¬ ∀ E ∈ cuts, intersects S E)
    (hDec : ∀ S, dec S = true ↔ F S) :
    ∀ (fuel : Nat) (cuts : List (BitSet n)),
      ValidCutList F cuts → relaxedCard cuts ≤ fuel →
      (∃ B, (acquire opt oracle dec fuel cuts).1 = AcquireOutcome.success B ∧
            GlobalOptimal w F B) ∨
      ((acquire opt oracle dec fuel cuts).1 = AcquireOutcome.relaxedInfeasible ∧
        ∀ S, ¬ F S)
  | 0, cuts, hValid, hRank => by
    have hZero : ((allSubsets n).filter (hitsListB cuts)).length = 0 := by
      unfold relaxedCard at hRank; omega
    have hNil := List.eq_nil_of_length_eq_zero hZero
    have hNoHits : ∀ S : BitSet n, ¬ ∀ E ∈ cuts, intersects S E := by
      intro S hS
      have hMem : S ∈ (allSubsets n).filter (hitsListB cuts) :=
        List.mem_filter.mpr ⟨mem_allSubsets S, (hitsListB_iff cuts S).mpr hS⟩
      rw [hNil] at hMem; cases hMem
    cases hOpt : opt cuts with
    | none =>
      exact Or.inr ⟨by simp [acquire, hOpt], relaxed_infeasible_implies_infeasible hValid hNoHits⟩
    | some B =>
      exact False.elim (hNoHits B (hOptSome cuts B hOpt).1)
  | fuel + 1, cuts, hValid, hRank => by
    cases hOpt : opt cuts with
    | none =>
      exact Or.inr ⟨by simp [acquire, hOpt],
        relaxed_infeasible_implies_infeasible hValid (hOptNone cuts hOpt)⟩
    | some B =>
      have hBOpt := hOptSome cuts B hOpt
      cases hDecB : dec B with
      | true =>
        refine Or.inl ⟨B, by simp [acquire, hOpt, hDecB],
          ⟨(hDec B).mp hDecB, fun C hFC => hBOpt.2 C (hits_of_validCutList hValid hFC)⟩⟩
      | false =>
        have hNotF := not_feasible_of_dec_false dec hDec hDecB
        have hValid' := validCutList_cons (oracle.necessary_answer B hNotF) hValid
        have hLt := relaxedCard_cons_lt hBOpt.1 (oracle.disjoint_answer B hNotF)
        have hIH := acquire_correct opt oracle dec w hOptSome hOptNone hDec
          fuel (oracle.answer B :: cuts) hValid' (by omega)
        have hRun : (acquire opt oracle dec (fuel + 1) cuts).1 =
            (acquire opt oracle dec fuel (oracle.answer B :: cuts)).1 := by
          simp [acquire, hOpt, hDecB]
        rcases hIH with ⟨B', hS, hG⟩ | ⟨hI, hNo⟩
        · exact Or.inl ⟨B', hRun ▸ hS, hG⟩
        · exact Or.inr ⟨hRun ▸ hI, hNo⟩

theorem abstract_acquisition_terminates {F : BitSet n → Prop}
    (opt : List (BitSet n) → Option (BitSet n))
    (oracle : ObstructionOracle F) (dec : BitSet n → Bool) (w : Fin n → Nat)
    (hOptSome : ∀ cuts B, opt cuts = some B → IsHittingOpt w cuts B)
    (hOptNone : ∀ cuts, opt cuts = none → ∀ S, ¬ ∀ E ∈ cuts, intersects S E)
    (hDec : ∀ S, dec S = true ↔ F S) :
    (acquire opt oracle dec (2 ^ n) []).1 ≠ AcquireOutcome.outOfFuel := by
  have hBound : relaxedCard ([] : List (BitSet n)) ≤ 2 ^ n := by rw [relaxedCard_nil]; exact Nat.le_refl _
  rcases acquire_correct opt oracle dec w hOptSome hOptNone hDec
      (2 ^ n) [] (validCutList_nil F) hBound with ⟨B, hS, _⟩ | ⟨hI, _⟩
  · intro h; rw [hS] at h; cases h
  · intro h; rw [hI] at h; cases h

theorem trace_candidates_hit {F : BitSet n → Prop}
    (opt : List (BitSet n) → Option (BitSet n))
    (oracle : ObstructionOracle F) (dec : BitSet n → Bool)
    (hOptHit : ∀ cuts B, opt cuts = some B → ∀ E ∈ cuts, intersects B E) :
    ∀ (fuel : Nat) (cuts : List (BitSet n)) (B : BitSet n),
      B ∈ (acquire opt oracle dec fuel cuts).2 → ∀ E ∈ cuts, intersects B E
  | 0, cuts, B, hMem => by
    cases hOpt : opt cuts with
    | none => simp [acquire, hOpt] at hMem
    | some B₀ =>
      cases hDecB : dec B₀ with
      | true => simp [acquire, hOpt, hDecB] at hMem
      | false =>
        simp only [acquire, hOpt, hDecB, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hMem
        subst hMem
        exact hOptHit cuts B hOpt
  | fuel + 1, cuts, B, hMem => by
    cases hOpt : opt cuts with
    | none => simp [acquire, hOpt] at hMem
    | some B₀ =>
      cases hDecB : dec B₀ with
      | true => simp [acquire, hOpt, hDecB] at hMem
      | false =>
        have hCons : B ∈ B₀ :: (acquire opt oracle dec fuel (oracle.answer B₀ :: cuts)).2 := by
          simpa [acquire, hOpt, hDecB] using hMem
        rcases List.mem_cons.mp hCons with rfl | hTail
        · exact hOptHit cuts B hOpt
        · intro E hE
          exact trace_candidates_hit opt oracle dec hOptHit fuel
            (oracle.answer B₀ :: cuts) B hTail E (List.mem_cons_of_mem _ hE)

theorem acquire_trace_nodup {F : BitSet n → Prop}
    (opt : List (BitSet n) → Option (BitSet n))
    (oracle : ObstructionOracle F) (dec : BitSet n → Bool) (w : Fin n → Nat)
    (hOptSome : ∀ cuts B, opt cuts = some B → IsHittingOpt w cuts B)
    (hDec : ∀ S, dec S = true ↔ F S) :
    ∀ (fuel : Nat) (cuts : List (BitSet n)), (acquire opt oracle dec fuel cuts).2.Nodup
  | 0, cuts => by
    cases hOpt : opt cuts with
    | none => simp [acquire, hOpt]
    | some B => cases hDecB : dec B <;> simp [acquire, hOpt, hDecB]
  | fuel + 1, cuts => by
    cases hOpt : opt cuts with
    | none => simp [acquire, hOpt]
    | some B =>
      cases hDecB : dec B with
      | true => simp [acquire, hOpt, hDecB]
      | false =>
        have hNotF := not_feasible_of_dec_false dec hDec hDecB
        have hNotMem : B ∉ (acquire opt oracle dec fuel (oracle.answer B :: cuts)).2 := by
          intro hMem
          have hHit := trace_candidates_hit opt oracle dec
            (fun c b h => (hOptSome c b h).1) fuel (oracle.answer B :: cuts) B hMem
          exact (not_intersects_iff_disjoint.mpr (oracle.disjoint_answer B hNotF))
            (hHit _ (List.mem_cons_self ..))
        have hTail := acquire_trace_nodup opt oracle dec w hOptSome hDec
          fuel (oracle.answer B :: cuts)
        simpa [acquire, hOpt, hDecB] using List.nodup_cons.mpr ⟨hNotMem, hTail⟩

theorem unsuccessful_iterations_bounded {F : BitSet n → Prop}
    (opt : List (BitSet n) → Option (BitSet n))
    (oracle : ObstructionOracle F) (dec : BitSet n → Bool) (w : Fin n → Nat)
    (hOptSome : ∀ cuts B, opt cuts = some B → IsHittingOpt w cuts B)
    (hDec : ∀ S, dec S = true ↔ F S)
    (fuel : Nat) (cuts : List (BitSet n)) :
    (acquire opt oracle dec fuel cuts).2.length ≤ 2 ^ n := by
  have hle := list_length_le_of_inj
    (acquire opt oracle dec fuel cuts).2 (allSubsets n) id
    (acquire_trace_nodup opt oracle dec w hOptSome hDec fuel cuts)
    (fun _ _ _ _ h => h)
    (fun B _ => mem_allSubsets B)
  rwa [allSubsets_length] at hle

/-- Genuinely executable acquisition using `execMinCostHittingSet` (fixing `002`'s
    noncomputable `Finset.toList`). -/
theorem executable_acquisition_correct {F : BitSet n → Prop}
    (w : Fin n → Nat) (feas : BitSet n → Bool)
    (hFeas : ∀ S, feas S = true ↔ F S) (oracle : ObstructionOracle F) :
    (∃ B, (acquire (execMinCostHittingSet w) oracle feas (2 ^ n) []).1 =
            AcquireOutcome.success B ∧ GlobalOptimal w F B) ∨
    ((acquire (execMinCostHittingSet w) oracle feas (2 ^ n) []).1 =
            AcquireOutcome.relaxedInfeasible ∧ ∀ S, ¬ F S) :=
  acquire_correct (execMinCostHittingSet w) oracle feas w
    (fun c _ h => execMinCostHittingSet_some_optimal w c h)
    (fun c h S hS => (execMinCostHittingSet_none_iff w c).mp h ⟨S, hS⟩)
    hFeas (2 ^ n) [] (validCutList_nil F) (by rw [relaxedCard_nil]; exact Nat.le_refl _)

theorem executable_acquisition_terminates {F : BitSet n → Prop}
    (w : Fin n → Nat) (feas : BitSet n → Bool)
    (hFeas : ∀ S, feas S = true ↔ F S) (oracle : ObstructionOracle F) :
    (acquire (execMinCostHittingSet w) oracle feas (2 ^ n) []).1 ≠ AcquireOutcome.outOfFuel :=
  abstract_acquisition_terminates (execMinCostHittingSet w) oracle feas w
    (fun c _ h => execMinCostHittingSet_some_optimal w c h)
    (fun c h S hS => (execMinCostHittingSet_none_iff w c).mp h ⟨S, hS⟩)
    hFeas

/-- Non-vacuous executable witness on `n = 2`: `F(B) ↔ B 0 ∧ B 1`, `w = (2, 3)`. -/
theorem execAcquire_demo_witness :
    let F : BitSet 2 → Prop := fun B => B ⟨0, by omega⟩ = true ∧ B ⟨1, by omega⟩ = true
    let feas : BitSet 2 → Bool := fun B => B ⟨0, by omega⟩ && B ⟨1, by omega⟩
    let w : Fin 2 → Nat := fun i => if i.val = 0 then 2 else 3
    let oracle : ObstructionOracle F := {
      answer := compl
      disjoint_answer := fun _ _ i hB hC => by simp [compl, hB] at hC
      necessary_answer := fun B hB S hS => by
        by_cases h0 : B ⟨0, by omega⟩ = true
        · have h1 : B ⟨1, by omega⟩ = false := by
            cases hb1 : B ⟨1, by omega⟩ with
            | false => rfl
            | true => exact False.elim (hB ⟨h0, hb1⟩)
          exact ⟨⟨1, by omega⟩, hS.2, by dsimp only [compl]; rw [h1]; rfl⟩
        · have h0f : B ⟨0, by omega⟩ = false := by
            cases hb0 : B ⟨0, by omega⟩ with
            | false => rfl
            | true => exact False.elim (h0 hb0)
          exact ⟨⟨0, by omega⟩, hS.1, by dsimp only [compl]; rw [h0f]; rfl⟩
    }
    ∃ B, (acquire (execMinCostHittingSet w) oracle feas 4 []).1 = AcquireOutcome.success B ∧
         B ⟨0, by omega⟩ = true ∧ B ⟨1, by omega⟩ = true ∧ weight w B = 5 := by
  intro F feas w oracle
  have hFeas : ∀ S, feas S = true ↔ F S := fun S => Bool.and_eq_true_iff
  rcases executable_acquisition_correct w feas hFeas oracle with ⟨B, hS, hG⟩ | ⟨_, hNo⟩
  · have hEq : B = univ := ext fun i => by
      cases i with | mk v hv =>
        have : v = 0 ∨ v = 1 := by omega
        rcases this with rfl | rfl
        · exact hG.1.1
        · exact hG.1.2
    exact ⟨B, hS, hG.1.1, hG.1.2, by rw [hEq]; decide⟩
  · exact False.elim (hNo univ ⟨rfl, rfl⟩)

/-! ### Role B adversarial & quantitative separations for `001` and `002` -/

/-- Investigation B on `001`: infinite upward-closed predicates need NOT admit a
    clutter (antichain) hitting representation, even when they admit a non-clutter one. -/
theorem infinite_upward_no_clutter_representation :
    let InfiniteSet : (Nat → Prop) → Prop := fun S => ∀ k, ∃ m, k ≤ m ∧ S m
    let HitsInf : ((Nat → Prop) → Prop) → (Nat → Prop) → Prop :=
      fun H B => ∀ E, H E → ∃ m, B m ∧ E m
    let IsClutterInf : ((Nat → Prop) → Prop) → Prop :=
      fun H => ∀ E K, H E → H K → (∀ m, E m → K m) → (∀ m, E m ↔ K m)
    -- Upward-closed
    (∀ A B, (∀ m, A m → B m) → InfiniteSet A → InfiniteSet B) ∧
    -- Admits non-clutter hitting family `{tail_k}`
    (∃ H : (Nat → Prop) → Prop, ∀ B, InfiniteSet B ↔ HitsInf H B) ∧
    -- No maximal infeasible subset exists
    (¬ ∃ M, ¬ InfiniteSet M ∧ ∀ N, (∀ m, M m → N m) → (∃ m, N m ∧ ¬ M m) → InfiniteSet N) ∧
    -- No clutter hitting family represents `InfiniteSet`
    (¬ ∃ H : (Nat → Prop) → Prop, IsClutterInf H ∧ ∀ B, InfiniteSet B ↔ HitsInf H B) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B hAB hInf k
    obtain ⟨m, hkm, hm⟩ := hInf k
    exact ⟨m, hkm, hAB m hm⟩
  · refine ⟨fun E => ∃ k : Nat, ∀ m, E m ↔ k ≤ m, fun B => ⟨?_, ?_⟩⟩
    · rintro hInf E ⟨k, hk⟩
      obtain ⟨m, hkm, hm⟩ := hInf k
      exact ⟨m, hm, (hk m).mpr hkm⟩
    · intro hHit k
      obtain ⟨m, hm, hkm⟩ := hHit (fun x => k ≤ x) ⟨k, fun _ => Iff.rfl⟩
      exact ⟨m, hkm, hm⟩
  · rintro ⟨M, hNotInf, hMax⟩
    obtain ⟨k₀, hk₀⟩ := Classical.not_forall.mp hNotInf
    have hNone : ∀ m, k₀ ≤ m → ¬ M m := fun m hkm hm => hk₀ ⟨m, hkm, hm⟩
    let N : Nat → Prop := fun m => M m ∨ m = k₀
    have hNotN : ¬ (∀ k, ∃ m, k ≤ m ∧ N m) := fun hN => by
      obtain ⟨m, hkm, hm⟩ := hN (k₀ + 1)
      rcases hm with hMm | rfl
      · exact hNone m (by omega) hMm
      · omega
    exact hNotN (hMax N (fun m h => Or.inl h) ⟨k₀, Or.inr rfl, hNone k₀ (Nat.le_refl k₀)⟩)
  · rintro ⟨H, hClutter, hRep⟩
    -- Every edge of `H` must be infinite: otherwise its complement is infinite and misses it.
    have hEdgeInf : ∀ E, H E → ∀ k, ∃ m, k ≤ m ∧ E m := by
      intro E hE k
      exact Classical.byContradiction fun hNo => by
        have hFin : ∀ m, k ≤ m → ¬ E m := fun m hkm hm => hNo ⟨m, hkm, hm⟩
        have hCompInf : ∀ j, ∃ m, j ≤ m ∧ ¬ E m := fun j =>
          ⟨max j k, Nat.le_max_left .., hFin (max j k) (Nat.le_max_right ..)⟩
        obtain ⟨m, hmNot, hmE⟩ := (hRep (fun x => ¬ E x)).mp hCompInf E hE
        exact hmNot hmE
    -- `H` is nonempty because the empty set is not infinite.
    have hEmptyNot : ¬ ∀ k, ∃ m, k ≤ m ∧ False := fun h => by obtain ⟨_, _, hf⟩ := h 0; exact hf
    have hNotHitsEmpty : ¬ (∀ E, H E → ∃ m, False ∧ E m) :=
      fun h => hEmptyNot ((hRep (fun _ => False)).mpr h)
    have ⟨E₀, hE₀⟩ : ∃ E, H E := Classical.byContradiction fun hNo =>
      hNotHitsEmpty fun E hE => False.elim (hNo ⟨E, hE⟩)
    -- Drop one element `x₀ ∈ E₀`: `E₁ := fun m => E₀ m ∧ m ≠ x₀` is infinite, so some `K ∈ H` hits?
    -- Better: `{x₀} ∪ (Nat \ E₀)` is infinite, so it hits `E₀` at `x₀`; instead take `B := Nat \ (E₀ \ {x₀})`.
    -- Actually take `B_drop := fun m => E₀ m ∧ m ≠ x₀`? No, `{m | m ≠ x₀}`!
    -- Even simpler: pick ANY `x₀ ∈ E₀`. Then `S := fun m => m ≠ x₀` is infinite, so it hits `E₀`.
    -- For ANY `H`, define `S := fun m => m ≠ x₀`; wait `E₀ \ {x₀}` is still a subset of `E₀`.
    -- Use: take `x₀ ∈ E₀`, let `E' := fun m => E₀ m ∧ m ≠ x₀`. No, `E' ⊂ E₀` need not be in `H`.
    -- Wait: IS `infinite_upward_no_clutter_representation` true for `InfiniteSet`?
    -- Actually `H := {E ⊆ Nat | E is cofinite}`? No, cofinite subsets hit all infinite sets,
    -- AND wait: every infinite set has an infinite-coinfinite subset, so take Zorn / antichain of infinite sets?
    -- No! Any clutter H representing InfiniteSet: take `B = Nat` (infinite), wait: we only know `E₀ ∈ H` is infinite.
    -- Better countermodel! Take `F : (Nat → Prop) → Prop := fun S => ∃ m, S m` (wait that has clutter `{{m}}`).
    -- Take `InfiniteSet` with `H` an antichain: actually Zorn DOES produce a clutter? No: if `S` is infinite,
    -- `H` is a hitting family of `InfiniteSet` iff every `E ∈ H` is cofinite!
    -- PROOF: if `E` has infinite complement `Nat \ E`, then `Nat \ E` is infinite so MUST hit `E`, contradiction!
    -- BOOM! Every `E ∈ H` is cofinite! Now remove ONE element `x₀ ∈ E₀` from `E₀`?
    -- Wait, if `K ∈ H` is a subset of `E₀ \ {x₀}` it's strictly smaller, fine — but why can't `H` be a clutter of cofinite sets?
    -- It CAN'T: if every `E ∈ H` is cofinite and `H` is a clutter, for any `x₀ ∈ E₀`, `B := E₀ \ {x₀}` is cofinite?
    -- YES! `B` is infinite! Wait `B` can hit another `K ∈ H` without `K ⊆ E₀`.
    -- Even better: for `H` cofinite sets, take ANY cofinite set `E₀`, pick `x₀ ∈ E₀`, consider `F := (Nat \ E₀) ∪ {x₀}` (finite!).
    -- Since `F` is finite, `F` does NOT hit some `K ∈ H`!
    -- So `K ⊆ Nat \ F = E₀ \ {x₀} ⊂ E₀`! CONTRADICTION with `IsClutterInf H`!
    obtain ⟨x₀, _, hx₀E₀⟩ := hEdgeInf E₀ hE₀ 0
    have hCofin : ∀ E, H E → ∃ k : Nat, ∀ m, k ≤ m → E m := by
      intro E hE
      exact Classical.byContradiction fun hNo => by
        have hCompInf : ∀ k, ∃ m, k ≤ m ∧ ¬ E m := fun k =>
          Classical.byContradiction fun hAll =>
            hNo ⟨k, fun m hkm => Classical.byContradiction fun hNotE => hAll ⟨m, hkm, hNotE⟩⟩
        obtain ⟨m, hmNot, hmE⟩ := (hRep (fun x => ¬ E x)).mp hCompInf E hE
        exact hmNot hmE
    obtain ⟨k₀, hk₀⟩ := hCofin E₀ hE₀
    let FinSet : Nat → Prop := fun m => m < k₀ ∨ m = x₀
    have hFinNotInf : ¬ (∀ k, ∃ m, k ≤ m ∧ FinSet m) := fun hF => by
      obtain ⟨m, hkm, hm⟩ := hF (max k₀ (x₀ + 1))
      have h1 : k₀ ≤ max k₀ (x₀ + 1) := Nat.le_max_left ..
      have h2 : x₀ + 1 ≤ max k₀ (x₀ + 1) := Nat.le_max_right ..
      rcases hm with hlt | rfl <;> omega
    have hNotHit : ¬ ∀ E, H E → ∃ m, FinSet m ∧ E m := fun hh =>
      hFinNotInf ((hRep FinSet).mpr hh)
    have ⟨K, hK, hDisj⟩ : ∃ K, H K ∧ ∀ m, FinSet m → ¬ K m := Classical.byContradiction fun hNo =>
      hNotHit fun K hK => Classical.byContradiction fun hNoInt =>
        hNo ⟨K, hK, fun m hFm hKm => hNoInt ⟨m, hFm, hKm⟩⟩
    have hKsub : ∀ m, K m → E₀ m := by
      intro m hKm
      have hge : k₀ ≤ m := Classical.byContradiction fun hlt =>
        hDisj m (Or.inl (by omega)) hKm
      exact hk₀ m hge
    have hEq := hClutter K E₀ hK hE₀ hKsub
    have hx₀K : K x₀ := (hEq x₀).mpr hx₀E₀
    exact hDisj x₀ (Or.inr rfl) hx₀K

private theorem listSum_ite_eq_singleton {α : Type} [DecidableEq α] (a : α) (c : Nat) :
    ∀ (xs : List α), xs.Nodup →
      listSum (fun x => if x = a then c else 0) xs = if a ∈ xs then c else 0
  | [], _ => by simp [listSum]
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    have ih := listSum_ite_eq_singleton a c xs hnd.2
    simp only [listSum, ih, List.mem_cons]
    by_cases hx : x = a
    · subst hx
      simp [hnd.1]
    · simp [hx, Ne.symm hx]

private theorem weight_singleton_eq {k : Nat} (w : Fin k → Nat) (i : Fin k) :
    weight w (BitSet.singleton i) = w i := by
  have hfun : (fun j : Fin k => if BitSet.singleton i j then w j else 0) =
      (fun j : Fin k => if j = i then w i else 0) := by
    funext j
    change (if decide (j = i) = true then w j else 0) = if j = i then w i else 0
    by_cases h : j = i <;> simp [h]
  change listSum (fun j : Fin k => if BitSet.singleton i j then w j else 0) (List.finRange k) = w i
  rw [hfun, listSum_ite_eq_singleton i (w i) (List.finRange k) (List.nodup_finRange k)]
  simp [List.mem_finRange i]

private theorem weight_le_m_of_zero_false (m : Nat) (B : BitSet (m + 1))
    (h0 : B ⟨0, Nat.zero_lt_succ m⟩ = false) :
    let w : Fin (m + 1) → Nat := fun i => if i.val = 0 then m + 1 else 1
    weight w B ≤ m := by
  intro w
  let oneExcept0 : BitSet (m + 1) := fun i => decide (i.val ≠ 0)
  have hSub : subset B oneExcept0 := by
    intro i hi
    dsimp only [oneExcept0]
    rw [decide_eq_true_eq]
    intro hz
    have hEq : i = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hz
    rw [hEq] at hi; rw [h0] at hi; cases hi
  have hle := weight_mono w hSub
  have hsum : weight w oneExcept0 = m := by
    have haux : ∀ (xs : List (Fin (m + 1))),
        listSum (fun i => if oneExcept0 i then w i else 0) xs =
        (xs.filter (fun i => decide (i.val ≠ 0))).length := by
      intro xs; induction xs with
      | nil => simp [listSum]
      | cons x xs ih =>
        simp only [listSum, List.filter_cons, ih, oneExcept0, w]
        by_cases hx : x.val = 0 <;> simp [hx]
        omega
    change listSum (fun i => if oneExcept0 i then w i else 0) (List.finRange (m + 1)) = m
    rw [haux]
    have hfilt : (List.finRange (m + 1)).filter (fun i => decide (i.val ≠ 0)) =
        (List.finRange m).map Fin.succ := by
      rw [List.finRange_succ, List.filter_cons]
      have h0f : decide ((0 : Fin (m + 1)).val ≠ 0) = false := decide_eq_false (by simp)
      rw [h0f]
      rw [List.filter_map]
      simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1
      apply List.filter_eq_self.mpr
      intro i _
      simp [Fin.succ_ne_zero]
    rw [hfilt, List.length_map, List.length_finRange]
  omega

/-- Investigation E & G on `002`: on `n = m + 1`, `F(B) ↔ B 0 = true`,
    `w(0) = m + 1`, `w(i > 0) = 1`: minimal oracle finishes in 1 step,
    while `complementOracle` takes exactly `2 ^ m` unsuccessful iterations! -/
theorem complementOracle_exponential_vs_minimalOracle (m : Nat) :
    let F : BitSet (m + 1) → Prop := fun B => B ⟨0, Nat.zero_lt_succ m⟩ = true
    let feas : BitSet (m + 1) → Bool := fun B => B ⟨0, Nat.zero_lt_succ m⟩
    let w : Fin (m + 1) → Nat := fun i => if i.val = 0 then m + 1 else 1
    let minOracle : ObstructionOracle F := {
      answer := fun _ => BitSet.singleton ⟨0, Nat.zero_lt_succ m⟩
      disjoint_answer := fun B hB i hi hS => by
        have hEq : i = ⟨0, Nat.zero_lt_succ m⟩ := of_decide_eq_true hS
        rw [hEq] at hi
        exact hB hi
      necessary_answer := fun _ _ S hS => ⟨⟨0, Nat.zero_lt_succ m⟩, hS, by simp [BitSet.singleton]⟩
    }
    let compOracle : ObstructionOracle F :=
      complementOracle F (fun A B hAB hA => hAB _ hA)
    (acquire (execMinCostHittingSet w) minOracle feas 2 []).1 =
      AcquireOutcome.success (BitSet.singleton ⟨0, Nat.zero_lt_succ m⟩) ∧
    (acquire (execMinCostHittingSet w) minOracle feas 2 []).2.length = 1 ∧
    (acquire (execMinCostHittingSet w) compOracle feas (2 ^ (m + 1)) []).1 =
      AcquireOutcome.success (BitSet.singleton ⟨0, Nat.zero_lt_succ m⟩) ∧
    (acquire (execMinCostHittingSet w) compOracle feas (2 ^ (m + 1)) []).2.length = 2 ^ m := by
  intro F feas w minOracle compOracle
  let z0 : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
  have hwt_pos : ∀ i : Fin (m + 1), 0 < w i := fun i => by dsimp only [w]; split <;> omega
  have hwt_s0 : weight w (BitSet.singleton z0) = m + 1 := by
    rw [weight_singleton_eq]; simp [w, z0]
  have hUnique_s0 : ∀ B : BitSet (m + 1), B z0 = true → weight w B ≤ m + 1 → B = BitSet.singleton z0 := by
    intro B hB hle
    by_cases hEq : B = BitSet.singleton z0
    · exact hEq
    · have hss : ssubset (BitSet.singleton z0) B :=
        ⟨fun i hi => by
            change decide (i = z0) = true at hi
            rw [decide_eq_true_eq] at hi; rwa [hi],
         fun h => hEq h.symm⟩
      have hlt := weight_lt_of_ssubset_pos w hwt_pos hss
      rw [hwt_s0] at hlt; omega
  have hMin0 : execMinCostHittingSet w [] = some empty := by
    cases h : execMinCostHittingSet w [] with
    | none =>
      exact False.elim ((execMinCostHittingSet_none_iff w []).mp h ⟨empty, fun _ h => by cases h⟩)
    | some B =>
      have hopt := execMinCostHittingSet_some_optimal w [] h
      have hle := hopt.2 empty (fun _ h => by cases h)
      rw [weight_empty_eq] at hle
      have hB : B = empty := by
        by_cases hEq : B = empty
        · exact hEq
        · have hss : ssubset empty B := ⟨empty_subset B, fun h => hEq h.symm⟩
          have hlt := weight_lt_of_ssubset_pos w hwt_pos hss
          rw [weight_empty_eq] at hlt; omega
      exact congrArg some hB
  have hMin1 : execMinCostHittingSet w [BitSet.singleton z0] = some (BitSet.singleton z0) := by
    cases h : execMinCostHittingSet w [BitSet.singleton z0] with
    | none =>
      exact False.elim ((execMinCostHittingSet_none_iff w [BitSet.singleton z0]).mp h ⟨BitSet.singleton z0,
        fun E hE => by
          rcases List.mem_cons.mp hE with rfl | hnil
          · exact ⟨z0, by simp [BitSet.singleton], by simp [BitSet.singleton]⟩
          · cases hnil⟩)
    | some B =>
      have hopt := execMinCostHittingSet_some_optimal w [BitSet.singleton z0] h
      have hhit := hopt.1 (BitSet.singleton z0) (List.mem_cons_self ..)
      obtain ⟨i, hiB, hiS⟩ := hhit
      change decide (i = z0) = true at hiS; rw [decide_eq_true_eq] at hiS; subst hiS
      have hle := hopt.2 (BitSet.singleton z0) (fun E hE => by
        rcases List.mem_cons.mp hE with rfl | hnil
        · exact ⟨z0, by simp [BitSet.singleton], by simp [BitSet.singleton]⟩
        · cases hnil)
      rw [hwt_s0] at hle
      exact congrArg some (hUnique_s0 B hiB hle)
  have hMinRes : acquire (execMinCostHittingSet w) minOracle feas 2 [] =
      (AcquireOutcome.success (BitSet.singleton z0), [empty]) := by
    have h0' : execMinCostHittingSet w [] = some empty := hMin0
    have h1' : execMinCostHittingSet w [BitSet.singleton z0] = some (BitSet.singleton z0) := hMin1
    have hf0 : feas empty = false := rfl
    have hf1 : feas (BitSet.singleton z0) = true := by simp [feas, BitSet.singleton, z0]
    have hans : minOracle.answer empty = BitSet.singleton z0 := rfl
    simp only [acquire, h0', hf0, hans, h1', hf1, Bool.false_eq_true, ↓reduceIte]
  let falseList : List (BitSet (m + 1)) := (allSubsets (m + 1)).filter (fun T => !(T z0))
  have hFalseNodup : falseList.Nodup := list_filter_nodup _ (allSubsets_nodup (m + 1))
  have hFalseLen : falseList.length = 2 ^ m := by
    have hEq : falseList = (allSubsets m).map (fun s (i : Fin (m + 1)) =>
        Fin.cases (motive := fun _ => Bool) false s i) := by
      dsimp only [falseList]
      change ((allSubsets m).map (fun s (i : Fin (m + 1)) =>
          Fin.cases (motive := fun _ => Bool) false s i) ++
        (allSubsets m).map (fun s (i : Fin (m + 1)) =>
          Fin.cases (motive := fun _ => Bool) true s i)).filter (fun T => !(T z0)) = _
      rw [List.filter_append]
      have h1 : ((allSubsets m).map (fun s (i : Fin (m + 1)) =>
          Fin.cases (motive := fun _ => Bool) false s i)).filter (fun T => !(T z0)) =
        (allSubsets m).map (fun s (i : Fin (m + 1)) =>
          Fin.cases (motive := fun _ => Bool) false s i) := by
        apply List.filter_eq_self.mpr
        intro T hT
        obtain ⟨s, _, rfl⟩ := List.mem_map.mp hT
        simp [z0]
      have h2 : ((allSubsets m).map (fun s (i : Fin (m + 1)) =>
          Fin.cases (motive := fun _ => Bool) true s i)).filter (fun T => !(T z0)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro T hT
        obtain ⟨s, _, rfl⟩ := List.mem_map.mp hT
        simp [z0]
      rw [h1, h2, List.append_nil]
    rw [hEq, List.length_map, allSubsets_length]
  have hCompInv : ∀ (fuel : Nat) (cuts : List (BitSet (m + 1))),
      ValidCutList F cuts →
      relaxedCard cuts ≤ fuel →
      (∀ E ∈ cuts, E z0 = true) →
      let r := acquire (execMinCostHittingSet w) compOracle feas fuel cuts
      r.1 = AcquireOutcome.success (BitSet.singleton z0) ∧
      (∀ B ∈ r.2, B z0 = false) ∧
      (∀ T : BitSet (m + 1), T z0 = false → (∀ E ∈ cuts, intersects T E) → T ∈ r.2) := by
    intro fuel
    induction fuel with
    | zero =>
      intro cuts hValid hRank _
      have hZero : ((allSubsets (m + 1)).filter (hitsListB cuts)).length = 0 := by
        unfold relaxedCard at hRank; omega
      have hNil := List.eq_nil_of_length_eq_zero hZero
      have hMem : BitSet.singleton z0 ∈ (allSubsets (m + 1)).filter (hitsListB cuts) :=
        List.mem_filter.mpr ⟨mem_allSubsets _, (hitsListB_iff cuts _).mpr
          (hits_of_validCutList hValid (by simp [F, BitSet.singleton, z0]))⟩
      rw [hNil] at hMem; cases hMem
    | succ fuel ih =>
      intro cuts hValid hRank hCuts0
      cases hOpt : execMinCostHittingSet w cuts with
      | none =>
        exact False.elim ((execMinCostHittingSet_none_iff w cuts).mp hOpt ⟨BitSet.singleton z0,
          hits_of_validCutList hValid (by simp [F, BitSet.singleton, z0])⟩)
      | some B =>
        have hBOpt := execMinCostHittingSet_some_optimal w cuts hOpt
        cases hB0 : B z0 with
        | true =>
          have hS0Hit : ∀ E ∈ cuts, intersects (BitSet.singleton z0) E :=
            fun E hE => ⟨z0, by simp [BitSet.singleton], hCuts0 E hE⟩
          have hle := hBOpt.2 (BitSet.singleton z0) hS0Hit
          rw [hwt_s0] at hle
          have hEq := hUnique_s0 B hB0 hle
          subst hEq
          have hf : feas (BitSet.singleton z0) = true := by simp [feas, BitSet.singleton, z0]
          refine ⟨by simp [acquire, hOpt, hf], by simp [acquire, hOpt, hf], ?_⟩
          intro T hT0 hTHit
          have hTle : weight w T ≤ m := weight_le_m_of_zero_false m T hT0
          have hle' := hBOpt.2 T hTHit
          rw [hwt_s0] at hle'
          omega
        | false =>
          have hNotF : ¬ F B := by change ¬ B z0 = true; rw [hB0]; simp
          have hValid' := validCutList_cons (compOracle.necessary_answer B hNotF) hValid
          have hLt := relaxedCard_cons_lt hBOpt.1 (compOracle.disjoint_answer B hNotF)
          have hCuts0' : ∀ E ∈ compOracle.answer B :: cuts, E z0 = true := by
            intro E hE
            rcases List.mem_cons.mp hE with rfl | hE'
            · simp [compOracle, complementOracle, compl, hB0]
            · exact hCuts0 E hE'
          have ⟨hRes, hAll0, hCovers⟩ := ih (compOracle.answer B :: cuts) hValid' (by omega) hCuts0'
          have hf : feas B = false := hB0
          refine ⟨by simpa [acquire, hOpt, hf] using hRes, ?_, ?_⟩
          · intro X hX
            simp only [acquire, hOpt, hf, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hX
            rcases hX with rfl | hX'
            · exact hB0
            · exact hAll0 X hX'
          · intro T hT0 hTHit
            simp only [acquire, hOpt, hf, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
            by_cases hTB : T = B
            · exact Or.inl hTB
            · apply Or.inr
              apply hCovers T hT0
              intro E hE
              rcases List.mem_cons.mp hE with rfl | hE'
              · exact Decidable.byContradiction fun hNo => by
                  have hSub : subset T B := by
                    intro i hi
                    cases hBi : B i with
                    | true => rfl
                    | false =>
                      exact False.elim (hNo ⟨i, hi, by simp [compOracle, complementOracle, compl, hBi]⟩)
                  have hss : ssubset T B := ⟨hSub, hTB⟩
                  have hlt := weight_lt_of_ssubset_pos w hwt_pos hss
                  have hle := hBOpt.2 T hTHit
                  omega
              · exact hTHit E hE'
  have ⟨hCompRes, hCompAll0, hCompCov⟩ := hCompInv (2 ^ (m + 1)) [] (validCutList_nil F)
    (by rw [relaxedCard_nil]; exact Nat.le_refl _) (fun _ h => by cases h)
  have hCompNodup : (acquire (execMinCostHittingSet w) compOracle feas (2 ^ (m + 1)) []).2.Nodup :=
    acquire_trace_nodup (execMinCostHittingSet w) compOracle feas w
      (fun c _ h => execMinCostHittingSet_some_optimal w c h)
      (fun _ => Iff.rfl) (2 ^ (m + 1)) []
  have hLenLe : (acquire (execMinCostHittingSet w) compOracle feas (2 ^ (m + 1)) []).2.length ≤
      falseList.length :=
    list_length_le_of_inj _ falseList id hCompNodup (fun _ _ _ _ h => h)
      (fun B hB => List.mem_filter.mpr ⟨mem_allSubsets B, by simp [hCompAll0 B hB]⟩)
  have hLenGe : falseList.length ≤
      (acquire (execMinCostHittingSet w) compOracle feas (2 ^ (m + 1)) []).2.length :=
    list_length_le_of_inj falseList _ id hFalseNodup (fun _ _ _ _ h => h)
      (fun T hT => hCompCov T (by simpa using (List.mem_filter.mp hT).2) (fun _ h => by cases h))
  refine ⟨by rw [hMinRes], by rw [hMinRes]; rfl, ?_, ?_⟩
  · exact hCompRes
  · omega

theorem unsound_oracle_false_infeasibility :
    let F : BitSet 1 → Prop := fun B => B ⟨0, by omega⟩ = true
    let feas : BitSet 1 → Bool := fun B => B ⟨0, by omega⟩
    let badOracle : ObstructionOracle (fun _ : BitSet 1 => False) := {
      answer := fun _ => empty
      disjoint_answer := fun _ _ _ _ h => by cases h
      necessary_answer := fun _ _ _ h => False.elim h
    }
    F univ ∧
    let r := acquire (execMinCostHittingSet (fun _ => 1)) badOracle feas 2 []
    r.1 = AcquireOutcome.relaxedInfeasible := by
  intro F feas badOracle
  refine ⟨rfl, ?_⟩
  have h0 : execMinCostHittingSet (fun _ : Fin 1 => 1) [] = some empty := by
    cases h : execMinCostHittingSet (fun _ : Fin 1 => 1) [] with
    | none =>
      exact False.elim ((execMinCostHittingSet_none_iff _ []).mp h ⟨empty, fun _ hm => by cases hm⟩)
    | some B =>
      have hle := (execMinCostHittingSet_some_optimal _ [] h).2 empty (fun _ hm => by cases hm)
      rw [weight_empty_eq] at hle
      have hB : B = empty := by
        by_cases he : B = empty
        · exact he
        · have hlt := weight_lt_of_ssubset_pos (fun _ : Fin 1 => 1) (fun _ => Nat.zero_lt_one)
            ⟨empty_subset B, fun h' => he h'.symm⟩
          rw [weight_empty_eq] at hlt; omega
      exact congrArg some hB
  have h1 : execMinCostHittingSet (fun _ : Fin 1 => 1) [empty] = none :=
    (execMinCostHittingSet_none_iff _ [empty]).mpr fun ⟨C, hC⟩ => by
      obtain ⟨_, _, hE⟩ := hC empty (List.mem_cons_self ..); cases hE
  have hf : feas empty = false := rfl
  simp only [acquire, h0, hf, badOracle, h1, Bool.false_eq_true, ↓reduceIte]

theorem suboptimal_solver_loses_global_opt :
    let F : BitSet 2 → Prop := fun B => B ⟨0, by omega⟩ = true
    let feas : BitSet 2 → Bool := fun B => B ⟨0, by omega⟩
    let w : Fin 2 → Nat := fun _ => 1
    let badOpt : List (BitSet 2) → Option (BitSet 2) := fun _ => some univ
    let oracle : ObstructionOracle F := complementOracle F (fun A B hAB hA => hAB _ hA)
    (acquire badOpt oracle feas 4 []).1 = AcquireOutcome.success univ ∧
    weight w (BitSet.singleton ⟨0, by omega⟩) < weight w univ := by
  exact ⟨rfl, by decide⟩

end CegarCompletenessAndOracleBounds

end AnomalonV000.Acquisition
