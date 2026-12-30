import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.EigenvalueStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open IntermediateField Filter Topology
open scoped Pointwise
private theorem eventually_mem_adjoin_of_nhds {p : ℕ} [Fact p.Prime] (x : PadicAlgCl p) : ∀ᶠ y in 𝓝 x, x ∈ ℚ_[p]⟮y⟯ := by
  have f : {z | IsConjRoot ℚ_[p] x z ∧ x ≠ z}.Finite := ((minpoly ℚ_[p] x).rootSet_finite _).subset fun z h =>
    (isConjRoot_iff_mem_minpoly_rootSet (Algebra.IsIntegral.isIntegral x)).1 h.1
  have e : ∀ᶠ y in 𝓝 x, ∀ z ∈ {z | IsConjRoot ℚ_[p] x z ∧ x ≠ z}, ‖x - y‖ < ‖x - z‖ := (eventually_all_finite f).2 fun z h =>
    (Continuous.tendsto' (f := fun y => ‖x - y‖) (by fun_prop) x 0 (by simp)).eventually_lt_const (norm_sub_pos_iff.2 h.2)
  exact e.mono fun y h => IsKrasner.krasner (Algebra.IsSeparable.isSeparable _ x) (IsAlgClosed.splits _) (Algebra.IsIntegral.isIntegral y) fun z a b => h z ⟨a, b⟩
theorem compactMatrixGroupFiniteEntryField_holds : CompactMatrixGroupFiniteEntryField := by
  intro p _ G _ _ _ r ρ c
  classical
  have fd (T : Set (PadicAlgCl p)) (h : T.Finite) : FiniteDimensional ℚ_[p] (adjoin ℚ_[p] T) :=
    have := h.to_subtype; finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨D, cD, hD⟩ := (isCompact_iUnion fun t : Fin r × Fin r => isCompact_range (c.matrix_elem t.1 t.2)).isSeparable
  have := (Set.countable_ofPred_finite_subset cD).to_subtype
  obtain ⟨T, o, ho⟩ := nonempty_interior_of_iUnion_of_closed (f := fun T : {t : Set (PadicAlgCl p) | t.Finite ∧ t ⊆ D} => {x : G | ∀ i k, ρ x i k ∈ adjoin ℚ_[p] T.1}) (fun T => by
    have := fd _ T.2.1
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun k => (Submodule.closed_of_finiteDimensional (adjoin ℚ_[p] T.1).toSubmodule).preimage (c.matrix_elem i k)) (Set.eq_univ_of_forall fun x => by
    choose y a b using fun t : Fin r × Fin r => ((mem_closure_iff_frequently.1 (hD (Set.mem_iUnion.2 ⟨t, x, rfl⟩))).and_eventually (eventually_mem_adjoin_of_nhds _)).exists
    exact Set.mem_iUnion.2 ⟨⟨Set.range y, Set.finite_range y, Set.range_subset_iff.2 a⟩, fun i k => adjoin.mono _ _ _ (Set.singleton_subset_iff.2 (Set.mem_range_self (f := y) (i, k))) (b (i, k))⟩)
  obtain ⟨s, hs⟩ := compact_covered_by_mul_left_translates isCompact_univ ⟨o, ho⟩
  refine ⟨_, fd (T.1 ∪ Set.range fun t : s × Fin r × Fin r => ρ t.1.1⁻¹ t.2.1 t.2.2) (T.2.1.union (Set.finite_range _)), fun x i k => ?_⟩
  obtain ⟨g, m, h⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ x))
  rw [← inv_mul_cancel_left g x, map_mul, Matrix.mul_apply]
  exact sum_mem fun j _ => mul_mem (subset_adjoin _ _ (.inr ⟨(⟨g, m⟩, i, j), rfl⟩)) (adjoin.mono _ _ _ Set.subset_union_left (h j k))
end ProPGrothendieck.MarkedExtensions₂.B
