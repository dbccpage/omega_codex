import Topology50

open SymbolGame.Topology

namespace Reasoning.GradeOne.OriginalTopology

-- OWE-4595
theorem benchmark_01_10 :
    (type_of% @SymbolGame.Topology.thm_01_isOpen_univ) ∧
    (type_of% @SymbolGame.Topology.thm_02_isOpen_empty) ∧
    (type_of% @SymbolGame.Topology.thm_03_isClosed_empty) ∧
    (type_of% @SymbolGame.Topology.thm_04_isClosed_univ) ∧
    (type_of% @SymbolGame.Topology.thm_05_isClosed_union) ∧
    (type_of% @SymbolGame.Topology.thm_06_isOpen_union) ∧
    (type_of% @SymbolGame.Topology.thm_07_interior_subset) ∧
    (type_of% @SymbolGame.Topology.thm_08_subset_closure) ∧
    (type_of% @SymbolGame.Topology.thm_09_interior_of_isOpen) ∧
    (type_of% @SymbolGame.Topology.thm_10_closure_of_isClosed) :=
  ⟨@SymbolGame.Topology.thm_01_isOpen_univ,
   @SymbolGame.Topology.thm_02_isOpen_empty,
   @SymbolGame.Topology.thm_03_isClosed_empty,
   @SymbolGame.Topology.thm_04_isClosed_univ,
   @SymbolGame.Topology.thm_05_isClosed_union,
   @SymbolGame.Topology.thm_06_isOpen_union,
   @SymbolGame.Topology.thm_07_interior_subset,
   @SymbolGame.Topology.thm_08_subset_closure,
   @SymbolGame.Topology.thm_09_interior_of_isOpen,
   @SymbolGame.Topology.thm_10_closure_of_isClosed⟩

-- OWE-4601
theorem benchmark_44_44 :
    (type_of% @SymbolGame.Topology.thm_44_connected_clopen) :=
  @SymbolGame.Topology.thm_44_connected_clopen

-- OWE-4595
theorem complement_laws {α : Type} (s t : Set α) :
    Set.compl (Set.compl s) = s ∧
    Set.compl (Set.union s t) = Set.inter (Set.compl s) (Set.compl t) ∧
    Set.compl (Set.inter s t) = Set.union (Set.compl s) (Set.compl t) := by
  refine ⟨Set.compl_compl s, ?_, ?_⟩
  · apply Set.ext
    intro x
    change ¬(s x ∨ t x) ↔ ¬s x ∧ ¬t x
    exact ⟨fun h => ⟨fun p => h (.inl p), fun q => h (.inr q)⟩,
      fun ⟨h,k⟩ r => r.elim h k⟩
  · apply Set.ext
    intro x
    change ¬(s x ∧ t x) ↔ ¬s x ∨ ¬t x
    constructor
    · intro h
      by_cases p : s x
      · exact .inr fun q => h ⟨p,q⟩
      · exact .inl p
    · intro h ⟨p,q⟩
      exact h.elim (fun k => k p) (fun k => k q)

end Reasoning.GradeOne.OriginalTopology
