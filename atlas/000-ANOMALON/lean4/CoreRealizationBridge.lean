import CoreFinsetBridge
import ObstructionRealization
import ObstructionHypergraphRealization

set_option autoImplicit false

/-!
# Obstruction realization: the core and `Finset` developments

AuthorityEffect: None.

The core side is `ObstructionRealization.lean` over `BitSet n`. The other side is
`ObstructionHypergraphRealization.lean` over `Finset V`.
`CoreFinsetBridge.toSet e` carries bit vectors to sets along `e : Fin n ≃ V`.

Proved here, for every finite vertex type `V`:
* `Compatible`, `MaximalCompatible`, `MinimalIncompatible`, the clutter property
  and `Realizes` correspond under `toSet e`;
* from the core theorems: `canonical_realizes`, `minimalIncompatible_iff_mem`,
  the lower bound `card_maximalCompatible_le` and
  `minimum_assignment_space_cardinality`.

Differences in terms:
* The core takes the edges of the two cardinality theorems as a `List`, the
  `Finset` side as a `Finset (Finset V)`. A list naming the family is chosen.
* Core `Realizes` takes an assignment type in `Type` and `A : Fin n → Y → Prop`.
  The `Finset` side allows any universe and takes `A : V → Set Y`. The bound for
  a general finite `Y` passes through `Fin (Fintype.card Y)`.
* The core `canonical_realizes` and `minimalIncompatible_iff_mem` take any
  predicate on bit vectors. The `Finset` side takes finite families.

Not proved here: transfer of the weighted statements, of the core executable
enumeration as a `Finset` program, or of the core uniqueness up to bijection.
Also not derived: `exists_maximal_compatible`, `canonical_realizes_set`,
`arbitrary_minimal_obstruction_arity`, and the lemmas on empty and singleton
families.
-/

namespace CoreRealizationBridge

open AnomalonV000 CoreFinsetBridge

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} (e : Fin n ≃ V)

/-- A `Finset` family read as a core hypergraph predicate. -/
def pullFamily (H : Finset (Finset V)) : Core.BitSet n → Prop := fun E => toSet e E ∈ H

/-- A core edge list naming a `Finset` family. -/
noncomputable def edgeList (H : Finset (Finset V)) : List (Core.BitSet n) :=
  H.toList.map (toSet e).symm

theorem mem_edgeList (H : Finset (Finset V)) :
    (fun E => E ∈ edgeList e H) = pullFamily e H := by
  funext E
  apply propext
  simp only [edgeList, pullFamily, List.mem_map, Finset.mem_toList]
  constructor
  · rintro ⟨S, hS, rfl⟩
    simpa using hS
  · intro h
    exact ⟨_, h, (toSet e).symm_apply_apply E⟩

theorem compatible_iff (H : Finset (Finset V)) (S : Core.BitSet n) :
    ObstructionRealization.Compatible (pullFamily e H) S ↔
      ObstructionHypergraph.Compatible H (toSet e S) := by
  unfold ObstructionRealization.Compatible ObstructionHypergraph.Compatible pullFamily
  rw [forall_iff e (fun E => E ∈ H → ¬ E ⊆ toSet e S)]
  exact forall_congr' fun E => imp_congr Iff.rfl (not_congr (subset_iff e E S))

theorem maximalCompatible_iff (H : Finset (Finset V)) (M : Core.BitSet n) :
    ObstructionRealization.MaximalCompatible (pullFamily e H) M ↔
      ObstructionHypergraph.MaximalCompatible H (toSet e M) := by
  unfold ObstructionRealization.MaximalCompatible ObstructionHypergraph.MaximalCompatible
  refine and_congr (compatible_iff e H M) ?_
  rw [forall_iff e]
  refine forall_congr' fun T => imp_congr (compatible_iff e H T)
    (imp_congr (subset_iff e M T) ?_)
  exact (toSet e).injective.eq_iff.symm

theorem minimalIncompatible_iff (H : Finset (Finset V)) (S : Core.BitSet n) :
    ObstructionRealization.MinimalIncompatible (pullFamily e H) S ↔
      ObstructionHypergraph.MinimalIncompatible H (toSet e S) := by
  unfold ObstructionRealization.MinimalIncompatible ObstructionHypergraph.MinimalIncompatible
  refine and_congr (not_congr (compatible_iff e H S)) ?_
  rw [forall_iff e]
  refine forall_congr' fun T => imp_congr ?_ (compatible_iff e H T)
  rw [Finset.ssubset_iff_subset_ne]
  exact ssubset_iff e T S

theorem isClutter_iff (H : Finset (Finset V)) :
    Acquisition.IsClutter (pullFamily e H) ↔ ObstructionHypergraph.IsClutter H := by
  unfold Acquisition.IsClutter ObstructionHypergraph.IsClutter pullFamily
  constructor
  · intro h S hS T hT hST
    obtain ⟨A, rfl⟩ := (toSet e).surjective S
    obtain ⟨B, rfl⟩ := (toSet e).surjective T
    exact congrArg _ (h hS hT ((subset_iff e A B).2 hST))
  · intro h A B hA hB hAB
    exact (toSet e).injective (h _ hA _ hB ((subset_iff e A B).1 hAB))

/-- A core realization and a `Finset` realization are the same property after
reindexing the vertices. Assignment types in `Type`. -/
theorem realizes_iff (H : Finset (Finset V)) {Y : Type} (A : V → Set Y) :
    ObstructionRealization.Realizes (pullFamily e H) (fun i y => y ∈ A (e i)) ↔
      ObstructionHypergraph.Realizes H A := by
  unfold ObstructionRealization.Realizes ObstructionHypergraph.Realizes
  rw [forall_iff e]
  refine forall_congr' fun S => iff_congr (exists_congr fun y => ?_) (compatible_iff e H S)
  constructor
  · intro h v hv
    have := h (e.symm v) ((mem_toSet e S v).1 hv)
    simpa using this
  · intro h i hi
    exact h (e i) ((mem_toSet e S (e i)).2 (by simpa using hi))

/-! ## `Finset` theorems derived from the core ones -/

omit [DecidableEq V] in
/-- `canonical_realizes`, from the core theorem, for every finite `V`. -/
theorem canonical_realizes_from_core (H : Finset (Finset V)) :
    ObstructionHypergraph.Realizes H (ObstructionHypergraph.canonicalAcceptable H) := by
  classical
  let e := (Fintype.equivFin V).symm
  intro S
  obtain ⟨A, rfl⟩ := (toSet e).surjective S
  rw [← compatible_iff e, ← ObstructionRealization.canonical_realizes (pullFamily e H) A]
  constructor
  · rintro ⟨⟨M, hM⟩, h⟩
    obtain ⟨B, rfl⟩ := (toSet e).surjective M
    refine ⟨⟨B, (maximalCompatible_iff e H B).2 hM⟩, fun i hi => ?_⟩
    have hmem : e i ∈ toSet e B := h (e i) ((mem_toSet e A (e i)).2 (by simpa using hi))
    change B i = true
    simpa using hmem
  · rintro ⟨⟨B, hB⟩, h⟩
    refine ⟨⟨toSet e B, (maximalCompatible_iff e H B).1 hB⟩, fun v hv => ?_⟩
    have hbit : B (e.symm v) = true := h (e.symm v) ((mem_toSet e A v).1 hv)
    exact (mem_toSet e B v).2 hbit

omit [DecidableEq V] in
/-- `minimalIncompatible_iff_mem`, from the core theorem. -/
theorem minimalIncompatible_iff_mem_from_core (H : Finset (Finset V))
    (hH : ObstructionHypergraph.IsClutter H) (S : Finset V) :
    ObstructionHypergraph.MinimalIncompatible H S ↔ S ∈ H := by
  classical
  let e := (Fintype.equivFin V).symm
  obtain ⟨A, rfl⟩ := (toSet e).surjective S
  rw [← minimalIncompatible_iff e]
  exact ObstructionRealization.minimalIncompatible_iff_mem (pullFamily e H)
    ((isClutter_iff e H).2 hH) A

/-- The core list of maximal compatible sets counts the `Finset` subtype. -/
theorem card_maximalCompatible_eq (H : Finset (Finset V))
    [Fintype {M : Finset V // ObstructionHypergraph.MaximalCompatible H M}] :
    Fintype.card {M : Finset V // ObstructionHypergraph.MaximalCompatible H M} =
      (ObstructionRealization.execMaxCompat (edgeList e H)).length := by
  have hnodup : ((ObstructionRealization.execMaxCompat (edgeList e H)).map (toSet e)).Nodup :=
    List.Nodup.map (toSet e).injective (ObstructionRealization.execMaxCompat_nodup _)
  rw [Fintype.card_of_subtype
    ((ObstructionRealization.execMaxCompat (edgeList e H)).map (toSet e)).toFinset,
    List.toFinset_card_of_nodup hnodup, List.length_map]
  intro M
  obtain ⟨B, rfl⟩ := (toSet e).surjective M
  rw [List.mem_toFinset, List.mem_map_of_injective (toSet e).injective,
    ObstructionRealization.mem_execMaxCompat_iff, mem_edgeList, maximalCompatible_iff]

omit [DecidableEq V] in
/-- `card_maximalCompatible_le`, from the core lower bound. -/
theorem card_maximalCompatible_le_from_core (H : Finset (Finset V))
    {Y : Type*} [Fintype Y] {A : V → Set Y} (hA : ObstructionHypergraph.Realizes H A) :
    Fintype.card {M : Finset V // ObstructionHypergraph.MaximalCompatible H M} ≤
      Fintype.card Y := by
  classical
  let e := (Fintype.equivFin V).symm
  let f := Fintype.equivFin Y
  have hA' : ObstructionHypergraph.Realizes H (fun v => {k | f.symm k ∈ A v}) := by
    intro S
    rw [← hA S]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨f.symm k, hk⟩
    · rintro ⟨y, hy⟩
      exact ⟨f y, fun v hv => by simpa using hy v hv⟩
  have hcore := (realizes_iff e H _).2 hA'
  rw [← mem_edgeList] at hcore
  rw [card_maximalCompatible_eq e H]
  exact ObstructionRealization.card_maximalCompatible_le (edgeList e H) _ hcore

omit [DecidableEq V] in
/-- `minimum_assignment_space_cardinality`, from the two derivations above. -/
theorem minimum_assignment_space_cardinality_from_core (H : Finset (Finset V)) :
    ObstructionHypergraph.Realizes H (ObstructionHypergraph.canonicalAcceptable H) ∧
      ∀ {Y : Type*} [Fintype Y] (A : V → Set Y),
        ObstructionHypergraph.Realizes H A →
          Fintype.card {M : Finset V // ObstructionHypergraph.MaximalCompatible H M} ≤
            Fintype.card Y :=
  ⟨canonical_realizes_from_core H, fun _ hA => card_maximalCompatible_le_from_core H hA⟩

/-! ## Same statements

Each line checks that the theorem derived from the core has the type of the original. -/

example : @canonical_realizes_from_core = @ObstructionHypergraph.canonical_realizes := rfl
example : @minimalIncompatible_iff_mem_from_core = @ObstructionHypergraph.minimalIncompatible_iff_mem := rfl
example : @card_maximalCompatible_le_from_core = @ObstructionHypergraph.card_maximalCompatible_le := rfl
example : @minimum_assignment_space_cardinality_from_core = @ObstructionHypergraph.minimum_assignment_space_cardinality := rfl

end CoreRealizationBridge

#print axioms CoreRealizationBridge.canonical_realizes_from_core
#print axioms CoreRealizationBridge.minimalIncompatible_iff_mem_from_core
#print axioms CoreRealizationBridge.card_maximalCompatible_le_from_core
#print axioms CoreRealizationBridge.minimum_assignment_space_cardinality_from_core
