import Mathlib

noncomputable section

universe u

variable {U : Type u} [Fintype U] [DecidableEq U]

def ProperSubset (A B : Finset U) : Prop := A ⊆ B ∧ A ≠ B

def UpwardClosed (F : Finset U → Prop) : Prop :=
  ∀ A B, A ⊆ B → F A → F B

def MaximalInfeasible (F : Finset U → Prop) (M : Finset U) : Prop :=
  ¬ F M ∧ ∀ N, ProperSubset M N → F N

def Obstructions (F : Finset U → Prop) (E : Finset U) : Prop :=
  ∃ M, MaximalInfeasible F M ∧ E = Finset.univ \ M

def Intersects (A B : Finset U) : Prop :=
  ∃ x, x ∈ A ∧ x ∈ B

def AreDisjoint (A B : Finset U) : Prop :=
  ∀ x, x ∈ A → x ∈ B → False

def Hits (H : Finset U → Prop) (B : Finset U) : Prop :=
  ∀ E, H E → Intersects B E

def MinimalEdge (H : Finset U → Prop) (E : Finset U) : Prop :=
  H E ∧ ∀ K, H K → K ⊆ E → K = E

def IsClutter (H : Finset U → Prop) : Prop :=
  ∀ ⦃E K : Finset U⦄, H E → H K → E ⊆ K → E = K

def Blocker (H : Finset U → Prop) (T : Finset U) : Prop :=
  Hits H T ∧ ∀ S, ProperSubset S T → ¬ Hits H S

abbrev MinimalTransversal (H : Finset U → Prop) (T : Finset U) : Prop :=
  Blocker H T

def MinimalFeasible (F : Finset U → Prop) (B : Finset U) : Prop :=
  F B ∧ ∀ C, ProperSubset C B → ¬ F C

private theorem exists_max_card (C : Finset (Finset U)) (hC : C.Nonempty) :
    ∃ S ∈ C, ∀ T ∈ C, T.card ≤ S.card := by
  classical
  revert hC
  induction C using Finset.induction_on with
  | empty =>
      intro hC
      exact False.elim (by simpa using hC)
  | @insert a C ha ih =>
      intro hC
      by_cases hCn : C.Nonempty
      · obtain ⟨S, hS, hSmax⟩ := ih hCn
        by_cases hcard : S.card ≤ a.card
        · refine ⟨a, by simp, ?_⟩
          intro T hT
          rcases Finset.mem_insert.mp hT with hTa | hTC
          · subst T
            exact le_rfl
          · exact le_trans (hSmax T hTC) hcard
        · have hcard' : a.card ≤ S.card := by omega
          refine ⟨S, by simp [hS], ?_⟩
          intro T hT
          rcases Finset.mem_insert.mp hT with hTa | hTC
          · subst T
            exact hcard'
          · exact hSmax T hTC
      · refine ⟨a, by simp, ?_⟩
        intro T hT
        rcases Finset.mem_insert.mp hT with hTa | hTC
        · subst T
          exact le_rfl
        · exact False.elim (hCn ⟨T, hTC⟩)

private theorem exists_min_card (C : Finset (Finset U)) (hC : C.Nonempty) :
    ∃ S ∈ C, ∀ T ∈ C, S.card ≤ T.card := by
  classical
  revert hC
  induction C using Finset.induction_on with
  | empty =>
      intro hC
      exact False.elim (by simpa using hC)
  | @insert a C ha ih =>
      intro hC
      by_cases hCn : C.Nonempty
      · obtain ⟨S, hS, hSmin⟩ := ih hCn
        by_cases hcard : a.card ≤ S.card
        · refine ⟨a, by simp, ?_⟩
          intro T hT
          rcases Finset.mem_insert.mp hT with hTa | hTC
          · subst T
            exact le_rfl
          · exact le_trans hcard (hSmin T hTC)
        · have hcard' : S.card ≤ a.card := by omega
          refine ⟨S, by simp [hS], ?_⟩
          intro T hT
          rcases Finset.mem_insert.mp hT with hTa | hTC
          · subst T
            exact hcard'
          · exact hSmin T hTC
      · refine ⟨a, by simp, ?_⟩
        intro T hT
        rcases Finset.mem_insert.mp hT with hTa | hTC
        · subst T
          exact le_rfl
        · exact False.elim (hCn ⟨T, hTC⟩)

private theorem proper_subset_card_lt {A B : Finset U}
    (h : ProperSubset A B) : A.card < B.card := by
  apply Finset.card_lt_card
  exact Finset.ssubset_iff_subset_ne.mpr h

theorem exists_maximal_infeasible_superset
    (F : Finset U → Prop) {A : Finset U} (hA : ¬ F A) :
    ∃ M, A ⊆ M ∧ MaximalInfeasible F M := by
  classical
  let C : Finset (Finset U) :=
    Finset.univ.powerset.filter (fun N => A ⊆ N ∧ ¬ F N)
  have hAmem : A ∈ C := by
    change A ∈ Finset.univ.powerset.filter (fun N => A ⊆ N ∧ ¬ F N)
    exact Finset.mem_filter.mpr ⟨by simp, ⟨by simp, hA⟩⟩
  obtain ⟨M, hMmem, hMmax⟩ := exists_max_card C ⟨A, hAmem⟩
  have hMprops : A ⊆ M ∧ ¬ F M := by
    change M ∈ Finset.univ.powerset.filter (fun N => A ⊆ N ∧ ¬ F N) at hMmem
    exact (Finset.mem_filter.mp hMmem).2
  refine ⟨M, hMprops.1, hMprops.2, ?_⟩
  intro N hMN
  by_contra hFN
  have hAN : A ⊆ N := hMprops.1.trans hMN.1
  have hNmem : N ∈ C := by
    change N ∈ Finset.univ.powerset.filter (fun T => A ⊆ T ∧ ¬ F T)
    exact Finset.mem_filter.mpr ⟨by simp, ⟨hAN, hFN⟩⟩
  have hle := hMmax N hNmem
  have hlt := proper_subset_card_lt hMN
  omega

theorem maximal_infeasible_antichain
    (F : Finset U → Prop) {M N : Finset U}
    (hM : MaximalInfeasible F M) (hN : MaximalInfeasible F N)
    (hMN : M ⊆ N) : M = N := by
  by_contra hne
  exact hN.1 (hM.2 N ⟨hMN, hne⟩)

theorem not_hits_iff_disjoint_edge
    (H : Finset U → Prop) (B : Finset U) :
    ¬ Hits H B ↔ ∃ E, H E ∧ AreDisjoint B E := by
  classical
  constructor
  · intro h
    by_contra hn
    have hhit : Hits H B := by
      intro E hE
      by_contra hnot
      apply hn
      refine ⟨E, hE, ?_⟩
      intro x hxB hxE
      apply hnot
      exact ⟨x, hxB, hxE⟩
    exact h hhit
  · rintro ⟨E, hE, hdis⟩ hhit
    rcases hhit E hE with ⟨x, hxB, hxE⟩
    exact hdis x hxB hxE

theorem hitting_predicate_upward (H : Finset U → Prop) :
    UpwardClosed (fun B => Hits H B) := by
  intro A B hAB hA E hE
  rcases hA E hE with ⟨x, hxA, hxE⟩
  exact ⟨x, hAB hxA, hxE⟩

theorem feasible_iff_hits_obstructions
    (F : Finset U → Prop) (hUp : UpwardClosed F) (B : Finset U) :
    F B ↔ Hits (Obstructions F) B := by
  classical
  constructor
  · intro hFB E hE
    rcases hE with ⟨M, hM, hEM⟩
    have hnotSub : ¬ B ⊆ M := by
      intro hBM
      exact hM.1 (hUp B M hBM hFB)
    have hInter : Intersects B (Finset.univ \ M) := by
      by_contra hNo
      apply hnotSub
      intro x hxB
      by_contra hxM
      exact hNo ⟨x, hxB,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxM⟩⟩
    rw [hEM]
    exact hInter
  · intro hHit
    by_contra hFB
    obtain ⟨M, hBM, hM⟩ := exists_maximal_infeasible_superset F hFB
    have hE : Obstructions F (Finset.univ \ M) := ⟨M, hM, rfl⟩
    rcases hHit (Finset.univ \ M) hE with ⟨x, hxB, hxComp⟩
    exact (Finset.mem_sdiff.mp hxComp).2 (hBM hxB)

theorem obstruction_hypergraph_is_clutter (F : Finset U → Prop) :
    IsClutter (Obstructions F) := by
  intro E K hE hK hEK
  rcases hE with ⟨M, hM, hEM⟩
  rcases hK with ⟨N, hN, hKN⟩
  have hcomp : Finset.univ \ M ⊆ Finset.univ \ N := by
    simpa [hEM, hKN] using hEK
  have hNM : N ⊆ M := by
    intro x hxN
    by_contra hxM
    have hxMcomp : x ∈ Finset.univ \ M :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxM⟩
    have hxNcomp : x ∈ Finset.univ \ N := hcomp hxMcomp
    exact (Finset.mem_sdiff.mp hxNcomp).2 hxN
  have hEq : N = M := maximal_infeasible_antichain F hN hM hNM
  subst N
  exact hEM.trans hKN.symm

theorem clutter_edge_is_minimal
    {H : Finset U → Prop} (hClutter : IsClutter H)
    {E : Finset U} (hE : H E) : MinimalEdge H E := by
  constructor
  · exact hE
  · intro K hK hKE
    exact hClutter hK hE hKE

theorem every_obstruction_is_minimal (F : Finset U → Prop)
    {E : Finset U} (hE : Obstructions F E) :
    MinimalEdge (Obstructions F) E :=
  clutter_edge_is_minimal (obstruction_hypergraph_is_clutter F) hE

theorem univ_sdiff_sdiff_cancel (S : Finset U) :
    Finset.univ \ (Finset.univ \ S) = S := by
  ext x
  simp

theorem maximal_infeasible_iff_minimal_obstruction_complement
    (F : Finset U → Prop) (M : Finset U) :
    MaximalInfeasible F M ↔
      MinimalEdge (Obstructions F) (Finset.univ \ M) := by
  constructor
  · intro hM
    have hE : Obstructions F (Finset.univ \ M) := ⟨M, hM, rfl⟩
    exact clutter_edge_is_minimal (obstruction_hypergraph_is_clutter F) hE
  · intro hEdge
    rcases hEdge.1 with ⟨N, hN, hEq⟩
    have hMN : M = N := by
      calc
        M = Finset.univ \ (Finset.univ \ M) :=
          (univ_sdiff_sdiff_cancel M).symm
        _ = Finset.univ \ (Finset.univ \ N) := by rw [hEq]
        _ = N := univ_sdiff_sdiff_cancel N
    simpa [hMN] using hN

theorem minimal_obstruction_iff_exists_maximal_infeasible
    (F : Finset U → Prop) (E : Finset U) :
    MinimalEdge (Obstructions F) E ↔
      ∃ M, MaximalInfeasible F M ∧ E = Finset.univ \ M := by
  constructor
  · intro hE
    rcases hE.1 with ⟨M, hM, hEq⟩
    exact ⟨M, hM, hEq⟩
  · rintro ⟨M, hM, hEq⟩
    exact every_obstruction_is_minimal F ⟨M, hM, hEq⟩

theorem maximal_infeasible_hit_iff_minimal_edge_complement
    (H : Finset U → Prop) (B : Finset U) :
    MaximalInfeasible (fun S => Hits H S) B ↔
      ∃ E, MinimalEdge H E ∧ B = Finset.univ \ E := by
  classical
  constructor
  · rintro ⟨hBad, hMax⟩
    obtain ⟨E, hE, hDis⟩ := (not_hits_iff_disjoint_edge H B).mp hBad
    have hBsub : B ⊆ Finset.univ \ E := by
      intro x hxB
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
      intro hxE
      exact hDis x hxB hxE
    have hCompBad : ¬ Hits H (Finset.univ \ E) := by
      intro hHit
      rcases hHit E hE with ⟨x, hxComp, hxE⟩
      exact (Finset.mem_sdiff.mp hxComp).2 hxE
    have hBE : B = Finset.univ \ E := by
      by_contra hNe
      exact hCompBad (hMax (Finset.univ \ E) ⟨hBsub, hNe⟩)
    have hEmin : MinimalEdge H E := by
      refine ⟨hE, ?_⟩
      intro K hK hKE
      by_contra hNe
      have hWitness : ∃ x, x ∈ E ∧ x ∉ K := by
        by_contra hn
        apply hNe
        apply Finset.Subset.antisymm hKE
        intro x hxE
        by_contra hxK
        exact hn ⟨x, hxE, hxK⟩
      rcases hWitness with ⟨x, hxE, hxK⟩
      have hCompSub : Finset.univ \ E ⊆ Finset.univ \ K := by
        intro y hy
        rcases Finset.mem_sdiff.mp hy with ⟨hyU, hyE⟩
        refine Finset.mem_sdiff.mpr ⟨hyU, ?_⟩
        intro hyK
        exact hyE (hKE hyK)
      have hCompNe : Finset.univ \ E ≠ Finset.univ \ K := by
        intro heq
        have hxKcomp : x ∈ Finset.univ \ K :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxK⟩
        have hxEcomp : x ∈ Finset.univ \ E := by
          rw [heq]
          exact hxKcomp
        exact (Finset.mem_sdiff.mp hxEcomp).2 hxE
      have hBcompK : ProperSubset B (Finset.univ \ K) := by
        constructor
        · rw [hBE]
          exact hCompSub
        · intro heqB
          apply hCompNe
          calc
            Finset.univ \ E = B := hBE.symm
            _ = Finset.univ \ K := heqB
      have hHitCompK := hMax (Finset.univ \ K) hBcompK
      have hCompKBad : ¬ Hits H (Finset.univ \ K) := by
        intro hHit
        rcases hHit K hK with ⟨y, hyComp, hyK⟩
        exact (Finset.mem_sdiff.mp hyComp).2 hyK
      exact hCompKBad hHitCompK
    exact ⟨E, hEmin, hBE⟩
  · rintro ⟨E, hEmin, hBE⟩
    subst B
    constructor
    · intro hHit
      rcases hHit E hEmin.1 with ⟨x, hxComp, hxE⟩
      exact (Finset.mem_sdiff.mp hxComp).2 hxE
    · intro N hProper
      have hNE : Intersects N E := by
        by_contra hNo
        have hNsub : N ⊆ Finset.univ \ E := by
          intro x hxN
          by_contra hxE
          exact hNo ⟨x, hxN, by simpa using hxE⟩
        have hEq : N = Finset.univ \ E :=
          Finset.Subset.antisymm hNsub hProper.1
        exact hProper.2 hEq.symm
      intro K hK
      by_contra hNoNK
      have hKsub : K ⊆ E := by
        intro x hxK
        by_contra hxE
        have hxComp : x ∈ Finset.univ \ E :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxE⟩
        have hxN : x ∈ N := hProper.1 hxComp
        exact hNoNK ⟨x, hxN, hxK⟩
      have hKEq : K = E := hEmin.2 K hK hKsub
      subst K
      exact hNoNK hNE

theorem minimal_edges_of_hitting_representation
    (F H : Finset U → Prop)
    (hRep : ∀ B, F B ↔ Hits H B) (E : Finset U) :
    MinimalEdge H E ↔ Obstructions F E := by
  constructor
  · intro hMin
    have hMaxH : MaximalInfeasible (fun B => Hits H B) (Finset.univ \ E) :=
      (maximal_infeasible_hit_iff_minimal_edge_complement H
        (Finset.univ \ E)).2 ⟨E, hMin, rfl⟩
    have hMaxF : MaximalInfeasible F (Finset.univ \ E) := by
      constructor
      · intro hF
        exact hMaxH.1 ((hRep (Finset.univ \ E)).1 hF)
      · intro N hN
        exact (hRep N).2 (hMaxH.2 N hN)
    exact ⟨Finset.univ \ E, hMaxF, (univ_sdiff_sdiff_cancel E).symm⟩
  · intro hObs
    rcases hObs with ⟨M, hM, hEM⟩
    have hMaxH : MaximalInfeasible (fun B => Hits H B) M := by
      constructor
      · intro hHit
        exact hM.1 ((hRep M).2 hHit)
      · intro N hN
        exact (hRep N).1 (hM.2 N hN)
    obtain ⟨K, hK, hMK⟩ :=
      (maximal_infeasible_hit_iff_minimal_edge_complement H M).1 hMaxH
    have hEK : E = K := by
      calc
        E = Finset.univ \ M := hEM
        _ = Finset.univ \ (Finset.univ \ K) := by rw [hMK]
        _ = K := univ_sdiff_sdiff_cancel K
    rw [hEK]
    exact hK

theorem minimal_representation_unique
    (F H1 H2 : Finset U → Prop)
    (hRep1 : ∀ B, F B ↔ Hits H1 B)
    (hRep2 : ∀ B, F B ↔ Hits H2 B)
    (E : Finset U) :
    MinimalEdge H1 E ↔ MinimalEdge H2 E := by
  exact (minimal_edges_of_hitting_representation F H1 hRep1 E).trans
    (minimal_edges_of_hitting_representation F H2 hRep2 E).symm

theorem exists_minimal_hitting_subset
    (H : Finset U → Prop) (T : Finset U) (hT : Hits H T) :
    ∃ S, S ⊆ T ∧ Blocker H S := by
  classical
  let C : Finset (Finset U) := T.powerset.filter (fun S => Hits H S)
  have hTmem : T ∈ C := by
    change T ∈ T.powerset.filter (fun S => Hits H S)
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset_self T, hT⟩
  obtain ⟨S, hSmem, hSmin⟩ := exists_min_card C ⟨T, hTmem⟩
  have hSmem' : S ∈ T.powerset.filter (fun S => Hits H S) := by
    change S ∈ C at hSmem
    exact hSmem
  rcases Finset.mem_filter.mp hSmem' with ⟨hSpow, hSHit⟩
  have hSsub : S ⊆ T := Finset.mem_powerset.mp hSpow
  refine ⟨S, hSsub, hSHit, ?_⟩
  intro R hRS hRHit
  have hRT : R ⊆ T := hRS.1.trans hSsub
  have hRmem : R ∈ C := by
    change R ∈ T.powerset.filter (fun S => Hits H S)
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hRT, hRHit⟩
  have hlt := proper_subset_card_lt hRS
  have hle := hSmin R hRmem
  omega

theorem hits_blocker_iff_contains_edge
    (H : Finset U → Prop) (E : Finset U) :
    Hits (Blocker H) E ↔ ∃ K, H K ∧ K ⊆ E := by
  classical
  constructor
  · intro hHit
    by_contra hNoEdge
    have hCompHits : Hits H (Finset.univ \ E) := by
      intro K hK
      have hNotSub : ¬ K ⊆ E := by
        intro hKE
        exact hNoEdge ⟨K, hK, hKE⟩
      have hWitness : ∃ x, x ∈ K ∧ x ∉ E := by
        by_contra hn
        apply hNotSub
        intro x hxK
        by_contra hxE
        exact hn ⟨x, hxK, hxE⟩
      rcases hWitness with ⟨x, hxK, hxE⟩
      exact ⟨x,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxE⟩, hxK⟩
    obtain ⟨T, hTsub, hTblock⟩ :=
      exists_minimal_hitting_subset H (Finset.univ \ E) hCompHits
    rcases hHit T hTblock with ⟨x, hxE, hxT⟩
    have hxComp : x ∈ Finset.univ \ E := hTsub hxT
    exact (Finset.mem_sdiff.mp hxComp).2 hxE
  · rintro ⟨K, hK, hKE⟩ T hT
    rcases hT.1 K hK with ⟨x, hxT, hxK⟩
    exact ⟨x, hKE hxK, hxT⟩

theorem blocker_is_clutter (H : Finset U → Prop) : IsClutter (Blocker H) := by
  intro A B hA hB hAB
  by_contra hne
  exact (hB.2 A ⟨hAB, hne⟩) hA.1

theorem blocker_involution
    (H : Finset U → Prop) (hClutter : IsClutter H) (E : Finset U) :
    Blocker (Blocker H) E ↔ H E := by
  constructor
  · intro hDouble
    obtain ⟨K, hK, hKE⟩ :=
      (hits_blocker_iff_contains_edge H E).mp hDouble.1
    by_cases hEq : K = E
    · simpa [hEq] using hK
    · have hKHits : Hits (Blocker H) K :=
        (hits_blocker_iff_contains_edge H K).2
          ⟨K, hK, by intro x hx; exact hx⟩
      exact absurd hKHits (hDouble.2 K ⟨hKE, hEq⟩)
  · intro hE
    have hHit : Hits (Blocker H) E :=
      (hits_blocker_iff_contains_edge H E).2
        ⟨E, hE, by intro x hx; exact hx⟩
    refine ⟨hHit, ?_⟩
    intro S hSE hSHit
    obtain ⟨K, hK, hKS⟩ :=
      (hits_blocker_iff_contains_edge H S).mp hSHit
    have hKE : K ⊆ E := hKS.trans hSE.1
    have hEq : K = E := hClutter hK hE hKE
    have hES : E ⊆ S := by
      intro x hxE
      have hxK : x ∈ K := by simpa [hEq] using hxE
      exact hKS hxK
    have hSEq : S = E := Finset.Subset.antisymm hSE.1 hES
    exact hSE.2 hSEq

theorem minimal_feasible_iff_minimal_transversal
    (F : Finset U → Prop) (hUp : UpwardClosed F) (B : Finset U) :
    MinimalFeasible F B ↔ MinimalTransversal (Obstructions F) B := by
  constructor
  · rintro ⟨hFB, hMin⟩
    refine ⟨(feasible_iff_hits_obstructions F hUp B).mp hFB, ?_⟩
    intro C hCB hHit
    exact hMin C hCB ((feasible_iff_hits_obstructions F hUp C).2 hHit)
  · rintro ⟨hHit, hMin⟩
    refine ⟨(feasible_iff_hits_obstructions F hUp B).2 hHit, ?_⟩
    intro C hCB hFC
    exact hMin C hCB ((feasible_iff_hits_obstructions F hUp C).1 hFC)

theorem hitting_representation_iff_upward
    (F : Finset U → Prop) :
    (∃ H : Finset U → Prop, ∀ B, F B ↔ Hits H B) ↔ UpwardClosed F := by
  constructor
  · rintro ⟨H, hRep⟩
    intro A B hAB hFA
    have hHit : Hits H B := by
      intro E hE
      rcases (hRep A).1 hFA E hE with ⟨x, hxA, hxE⟩
      exact ⟨x, hAB hxA, hxE⟩
    exact (hRep B).2 hHit
  · intro hUp
    refine ⟨Obstructions F, ?_⟩
    intro B
    exact feasible_iff_hits_obstructions F hUp B

theorem blocker_empty_family (T : Finset U) :
    Blocker (fun _ : Finset U => False) T ↔ T = ∅ := by
  classical
  constructor
  · intro hBlock
    by_contra hNe
    have hProper : ProperSubset (∅ : Finset U) T :=
      ⟨by simp, ne_comm.mp hNe⟩
    have hHit : Hits (fun _ : Finset U => False) (∅ : Finset U) := by
      intro E hE
      exact False.elim hE
    exact hBlock.2 ∅ hProper hHit
  · intro hT
    subst T
    constructor
    · intro E hE
      exact False.elim hE
    · intro S hS hHit
      apply hS.2
      exact Finset.Subset.antisymm hS.1 (by simp)

theorem no_blocker_when_empty_edge
    (H : Finset U → Prop) (hEmpty : H (∅ : Finset U)) (T : Finset U) :
    ¬ Blocker H T := by
  intro hBlock
  rcases hBlock.1 ∅ hEmpty with ⟨x, hxT, hxEmpty⟩
  simpa using hxEmpty

theorem blocker_involution_empty_family (E : Finset U) :
    Blocker (Blocker (fun _ : Finset U => False)) E ↔ False := by
  have hClutter : IsClutter (fun _ : Finset U => False) := by
    intro A B hA hB hAB
    exact False.elim hA
  simpa using
    (blocker_involution (fun _ : Finset U => False) hClutter E)

theorem blocker_involution_empty_edge_case
    (H : Finset U → Prop) (hClutter : IsClutter H)
    (hEmpty : H (∅ : Finset U)) (E : Finset U) :
    Blocker (Blocker H) E ↔ E = ∅ := by
  have hHE : H E ↔ E = ∅ := by
    constructor
    · intro hE
      have hEq : (∅ : Finset U) = E := hClutter hEmpty hE (by simp)
      exact hEq.symm
    · intro hE
      simpa [hE] using hEmpty
  exact (blocker_involution H hClutter E).trans hHE

def NonmonotoneExample (B : Finset Bool) : Prop := B = ∅

theorem nonmonotone_example_witness :
    NonmonotoneExample (∅ : Finset Bool) ∧
      (∅ : Finset Bool) ⊆ ({false} : Finset Bool) ∧
      ¬ NonmonotoneExample ({false} : Finset Bool) := by
  simp [NonmonotoneExample]

theorem nonmonotone_example_not_upward :
    ¬ UpwardClosed NonmonotoneExample := by
  intro hUp
  have hEmpty : NonmonotoneExample (∅ : Finset Bool) := by
    simp [NonmonotoneExample]
  have hSub : (∅ : Finset Bool) ⊆ ({false} : Finset Bool) := by
    simp
  have hBad : NonmonotoneExample ({false} : Finset Bool) :=
    hUp (∅ : Finset Bool) ({false} : Finset Bool) hSub hEmpty
  simpa [NonmonotoneExample] using hBad

theorem nonmonotone_example_has_no_hitting_representation :
    ¬ ∃ H : Finset Bool → Prop,
      ∀ B, NonmonotoneExample B ↔ Hits H B := by
  intro hRep
  have hUp : UpwardClosed NonmonotoneExample :=
    (hitting_representation_iff_upward NonmonotoneExample).mp hRep
  exact nonmonotone_example_not_upward hUp

#print axioms exists_maximal_infeasible_superset
#print axioms feasible_iff_hits_obstructions
#print axioms obstruction_hypergraph_is_clutter
#print axioms maximal_infeasible_iff_minimal_obstruction_complement
#print axioms minimal_obstruction_iff_exists_maximal_infeasible
#print axioms minimal_edges_of_hitting_representation
#print axioms minimal_feasible_iff_minimal_transversal
#print axioms blocker_involution
#print axioms hitting_representation_iff_upward
#print axioms blocker_involution_empty_family
#print axioms blocker_involution_empty_edge_case
#print axioms nonmonotone_example_has_no_hitting_representation
