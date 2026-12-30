import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.ProPSurfaceExtensions.FiniteSubgroups.CosetClassCount

noncomputable section
namespace ProPGrothendieck.SO.D
open ProPGrothendieck.SO.V MulAction Multiplicative Subgroup Topology AbsoluteGrothendieck.SecondMomentDistributions
variable {p : ℕ} [hp : Fact p.Prime]

section
variable {E : Type} [Group E] [TopologicalSpace E] [MeasureValuedCocycles.Pf E] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {j : Y.Q →* E}
omit [TopologicalSpace E] [MeasureValuedCocycles.Pf E] in
theorem eq_one_of_pow_prime_eq_one_of_mem_range (ij : Function.Injective j) : ∀ z ∈ j.range, z ^ p = 1 → z = 1 := by
  rintro _ ⟨q, rfl⟩ e
  rw [← map_pow] at e
  rw [surfaceGroup_eq_one_of_pow_p Y q (ij (e.trans (map_one j).symm)), map_one]
theorem exists_finset_dense_closure (cj : Continuous j) (oj : IsOpen (j.range : Set E)) : ∃ t : Finset E, Dense (Subgroup.closure (t : Set E) : Set E) := by
  classical
  obtain ⟨s, ds⟩ := U.exists_finset_dense_subgroup_closure Y
  have := j.range.quotient_finite_of_isOpen oj
  have := Fintype.ofFinite (E ⧸ j.range)
  refine ⟨s.image j ∪ Finset.univ.image (Quotient.out : E ⧸ j.range → E), fun e => ?_⟩
  have h1 : ∀ x ∈ j.range, x ∈ (Subgroup.closure ((s.image j ∪ Finset.univ.image (Quotient.out : E ⧸ j.range → E) : Finset E) : Set E)).topologicalClosure := by
    rintro _ ⟨q, rfl⟩
    refine map_mem_closure cj (ds q) fun x hx => ?_
    exact (Subgroup.closure_le (K := (Subgroup.closure ((s.image j ∪ Finset.univ.image (Quotient.out : E ⧸ j.range → E) : Finset E) : Set E)).comap j)).2
      (fun y hy => Subgroup.subset_closure (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy)))) hx
  have h2 := mul_mem (le_topologicalClosure _ (Subgroup.subset_closure (Finset.mem_coe.2 (Finset.mem_union_right (s.image j) (Finset.mem_image_of_mem Quotient.out (Finset.mem_univ (e : E ⧸ j.range)))))))
    (h1 _ (QuotientGroup.eq.1 (Quotient.out_eq' (e : E ⧸ j.range))))
  rw [mul_inv_cancel_left] at h2
  exact h2

theorem H2_range_subgroupOf_ker (ci : InfiniteIndexClosedSubgroups) (cj : Continuous j) (ij : Function.Injective j) [nj : j.range.Normal] (ix : j.range.index = p) (α : E →* Multiplicative ℤ_[p]) (cα : Continuous α) (nα : α ≠ 1) :
    H2 p (j.range.subgroupOf α.ker) := by
  have : MeasureValuedCocycles.Pf Y.Q := {}
  have cl : IsClosed ((α.comp j).ker : Set Y.Q) := (isClosed_singleton (x := (1 : Multiplicative ℤ_[p]))).preimage (cα.comp cj)
  have no : ¬ IsOpen ((α.comp j).ker : Set Y.Q) := fun o => nα (MonoidHom.ext fun e => by
    have := finiteIndex_of_isOpen_subgroup o
    have h1 : ∀ q, α (j q) = 1 := fun q => padicInt_torsionFree_multiplicative (α.comp j).ker.index_ne_zero_of_finite (by
      rw [← map_pow, ← map_pow]; exact (α.comp j).ker.pow_index_mem q)
    obtain ⟨q, hq⟩ := ix ▸ j.range.pow_index_mem e
    exact padicInt_torsionFree_multiplicative hp.1.ne_zero (by rw [← map_pow, ← hq, h1]))
  have := profinite_of_isClosed₃ cl
  let f : (α.comp j).ker →* (j.range.subgroupOf α.ker) :=
    { toFun := fun q => ⟨⟨j q.1, q.2⟩, ⟨q.1, rfl⟩⟩
      map_one' := Subtype.ext (Subtype.ext (map_one j))
      map_mul' := fun x y => Subtype.ext (Subtype.ext (map_mul j x.1 y.1)) }
  have bij : Function.Bijective f := ⟨fun x y h => Subtype.ext (ij (congrArg (fun z => z.1.1) h)), fun z => by
    obtain ⟨q, hq⟩ := z.2
    exact ⟨⟨q, by show α (j q) = 1; rw [hq]; exact z.1.2⟩, Subtype.ext (Subtype.ext hq)⟩⟩
  have cf : Continuous (MulEquiv.ofBijective f bij).toEquiv := Continuous.subtype_mk (Continuous.subtype_mk (cj.comp continuous_subtype_val) _) _
  exact H2_of_mulEquiv (MulEquiv.ofBijective f bij) cf cf.homeoOfEquivCompactToT2.symm.continuous ((ci p Y).2 _ cl no)

theorem finite_orderP_classes_coset_index_p (ci : InfiniteIndexClosedSubgroups) (sd : SubgroupCohomologyStatement) [FirstCountableTopology E] (pr : ProP p E) (cj : Continuous j) (ij : Function.Injective j) (oj : IsOpen (j.range : Set E)) [nj : j.range.Normal] (ix : j.range.index = p)
    (α : E →* Multiplicative ℤ_[p]) (cα : Continuous α) (nα : α ≠ 1) (b : E) : ∃ R : Set E, R.Finite ∧ ∀ c, c ^ p = 1 → b⁻¹ * c ∈ j.range → ∃ r ∈ R, IsConj r c := by
  have tf := eq_one_of_pow_prime_eq_one_of_mem_range ij
  by_cases hb : b ∈ j.range
  · exact ⟨{1}, Set.finite_singleton 1, fun c c1 cb => ⟨1, rfl, by rw [tf c (by simpa using mul_mem hb cb) c1]⟩⟩
  obtain ⟨α', σ, cα', hσ, -⟩ := exists_surjective_form_same_ker α cα nα
  have nα' : α' ≠ 1 := fun q => by
    rw [q] at hσ
    exact one_ne_zero (α := ℤ_[p]) (congrArg toAdd hσ).symm
  obtain ⟨t, de⟩ := exists_finset_dense_closure cj oj
  let st : Setoid {c : E // c ^ p = 1 ∧ b⁻¹ * c ∈ j.range} := ⟨fun x y => IsConj x.1 y.1, fun _ => .refl _, fun h => h.symm, fun h h' => h.trans h'⟩
  have fq : Finite (Quotient st) := by
    by_contra inf
    rw [not_finite_iff_infinite] at inf
    have b' := (Infinite.natEmbedding (Quotient st) 0).out
    refine absurd (card_orderP_classes_le_generators sd pr oj ix tf α' cα' hσ (H2_range_subgroupOf_ker ci cj ij ix α' cα' nα') de (b := b'.1) (fun q => hb (by simpa using mul_mem q (inv_mem b'.2.2))) b'.2.1
      (fun a : Fin (t.card + 1) => (Infinite.natEmbedding (Quotient st) a.1).out.1) (fun a => ⟨(Quotient.out (Infinite.natEmbedding (Quotient st) a.1)).2.1, by
        simpa using mul_mem (inv_mem b'.2.2) (Quotient.out (Infinite.natEmbedding (Quotient st) a.1)).2.2⟩) fun a a' n h => n (Fin.ext ((Infinite.natEmbedding (Quotient st)).injective ?_))) (by omega)
    rw [← Quotient.out_eq (Infinite.natEmbedding (Quotient st) a.1), ← Quotient.out_eq (Infinite.natEmbedding (Quotient st) a'.1)]
    exact Quotient.sound h
  exact ⟨Set.range fun q : Quotient st => q.out.1, Set.finite_range _, fun c c1 cb => ⟨_, ⟨Quotient.mk st ⟨c, c1, cb⟩, rfl⟩, Quotient.mk_out (s := st) ⟨c, c1, cb⟩⟩⟩
end
end ProPGrothendieck.SO.D
