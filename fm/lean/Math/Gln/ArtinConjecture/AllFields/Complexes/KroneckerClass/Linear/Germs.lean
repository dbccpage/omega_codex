import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic.Distributions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.AcyclicCarriers.Homotopy
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Kron.Lin
open Set Filter Topology

theorem exists_factor {R A B C M : Type} [CommRing R] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup M] [Module R A] [Module R B]
    [Module R C] [Module R M] (a : A →ₗ[R] B) (d : B →ₗ[R] C) (b : A →ₗ[R] M) (_ : Module.Free R (LinearMap.range d)) (da : ∀ x, d (a x) = 0)
    (ex : ∀ f, d f = 0 → ∃ x, a x = f) (le : LinearMap.ker a ≤ LinearMap.ker b) : ∃ φ : B →ₗ[R] M, ∀ x, φ (a x) = b x := by
  obtain ⟨σ, hσ⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  have dσ (u) : d (σ u) = u := congrArg Subtype.val (LinearMap.congr_fun hσ u)
  let π := (LinearMap.id - σ ∘ₗ d.rangeRestrict).codRestrict (LinearMap.range a) fun f => ex _ (by simp [dσ])
  refine ⟨Submodule.liftQ _ b le ∘ₗ a.quotKerEquivRange.symm.toLinearMap ∘ₗ π, fun x => ?_⟩
  have : π (a x) = ⟨a x, LinearMap.mem_range_self a x⟩ := Subtype.ext (by
    change a x - σ (d.rangeRestrict (a x)) = a x
    rw [show d.rangeRestrict (a x) = 0 from Subtype.ext (da x)]; simp)
  simp [this]

variable {X Z M ι K : Type} [TopologicalSpace X] [AddCommGroup Z] [AddCommGroup M]

variable (Z) in
def steps (O : Set X) : AddSubgroup (X → Z) where
  carrier := {f | IsLocallyConstant f ∧ (range f).Finite ∧ ∃ U, IsTest O U ∧ ∀ y ∉ U, f y = 0}
  zero_mem' := ⟨.const 0, finite_range_const, ∅, .empty, fun _ _ => rfl⟩
  add_mem' := fun ⟨a, b, U, t, z⟩ ⟨a', b', U', t', z'⟩ => ⟨a.add a', (b.add b').subset (range_subset_iff.2 fun y =>
    add_mem_add (mem_range_self y) (mem_range_self y)), _, t.union t', by simp +contextual [z, z']⟩
  neg_mem' := fun ⟨a, b, U, t, z⟩ => ⟨a.neg, b.neg.subset (range_subset_iff.2 (by simp)), U, t, by simpa using z⟩

variable [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]

theorem exists_of_germs {O : Set X} (W : ι → Set X) (z : ι → Z) (m : ι → Set X → M) (D : X → K → Z →+ ℤ)
    (op : ∀ i, IsOpen (W i)) (dist : ∀ i, IsDist (O ∩ W i) (m i)) (bdd : ∀ w, ∃ B, ∀ y k, |D y k w| ≤ B)
    (cyc : ∀ y ∈ O, ∀ k i, y ∈ W i → D y k (z i) = 0)
    (gen : ∀ y ∈ O, ∀ Q : AddSubgroup Z, (∀ i, y ∈ W i → z i ∈ Q) → ∀ w, (∀ k, D y k w = 0) → w ∈ Q)
    (sol : ∀ y ∈ O, ∃ h : Z →+ Germ (smallTestSets y) M, ∀ i, y ∈ W i → h (z i) = m i) :
    ∃ h : Set X → Z →+ M, (∀ w, IsDist O (h · w)) ∧ ∀ i U, IsTest O U → U ⊆ W i → h U (z i) = m i U := by
  have (U) (t : IsTest O U) : ∃ ind : Z →+ steps Z O, ∀ w y, (ind w).1 y = if y ∈ U then w else 0 := by
    refine ⟨.mk' (fun w => ⟨fun y => if y ∈ U then w else 0, ((LocallyConstant.const X w).indicator t.isClopen).2,
      finite_range_ite finite_range_const finite_range_const, U, t, fun _ h => if_neg h⟩) fun _ _ => ?_, fun _ _ => rfl⟩
    exact Subtype.ext (funext fun y => ite_add_zero)
  choose! ind hind using this
  let a := Finsupp.linearCombination ℤ fun j : Σ i, {U // IsTest (O ∩ W i) U} => ind j.2 (z j.1)
  let b := Finsupp.linearCombination ℤ fun j : Σ i, {U // IsTest (O ∩ W i) U} => m j.1 j.2
  have ha (x y) : (a x).1 y = ∑ j ∈ x.support, x j • if y ∈ j.2.1 then z j.1 else 0 := by
    simp only [a, Finsupp.linearCombination_apply, Finsupp.sum, AddSubmonoidClass.coe_finset_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => congrArg (x j • ·) (hind _ (j.2.2.mono inter_subset_left) _ _)
  let d : steps Z O →+ X × K → ℤ := .mk' (fun f u => D u.1 u.2 (f.1 u.1)) fun _ _ => funext fun _ => map_add _ _ _
  have free : Module.Free ℤ d.range := ArtinSoluble.L.Op.AcyclicCarriers.free_bounded _ (by
    rintro _ ⟨f, rfl⟩
    choose B hB using bdd
    exact (f.2.2.1.biUnion fun w _ => finite_Icc (-B w) (B w)).subset
      (range_subset_iff.2 fun u => mem_biUnion (mem_range_self u.1) (abs_le.1 (hB _ _ _))))
  refine (exists_factor a d.toIntLinearMap b free (fun x => funext fun u => ?_) (fun f df => ?_) fun x hx => ?_).elim fun φ hφ =>
    ⟨fun U => φ.toAddMonoidHom.comp (ind U), fun w U U' t t' dis => ?_, fun i U t s => ?_⟩
  · change D _ _ ((a x).1 _) = 0
    rw [ha, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h
    · simp [cyc _ (j.2.2.3 h).1 _ _ (j.2.2.3 h).2]
    · simp
  · obtain ⟨lc, -, U, t, zero⟩ := f.2
    let R := ((steps Z O).subtype.comp a.toAddMonoidHom).range
    suffices h : f.1 ∈ R from Exists.imp (fun _ h => Subtype.ext h) h
    have d : IsDist O fun U : Set X => U.indicator f.1 := fun _ _ _ _ d => indicator_union_of_disjoint d _
    rw [← indicator_eq_self.2 (Function.support_subset_iff'.2 zero)]
    refine d.mem_of_local t fun y hy => ?_
    have hO := mem_of_superset (t.2.mem_nhds hy) t.3
    let Q : AddSubgroup Z :=
      { carrier := {w | ∀ᶠ V in smallTestSets y, ind V w ∈ LinearMap.range a}
        zero_mem' := by simp only [mem_setOf, map_zero, zero_mem, eventually_true]
        add_mem' := by simp only [mem_setOf, map_add]; exact fun p q => (p.and q).mono fun V h => add_mem h.1 h.2
        neg_mem' := by simp only [mem_setOf, map_neg, neg_mem_iff]; exact id }
    have : ∀ᶠ V in smallTestSets y, ind V (f.1 y) ∈ LinearMap.range a := gen y (t.3 hy) Q (fun i hi =>
      (eventually_isTest (inter_mem hO ((op i).mem_nhds hi))).mono fun V v => ⟨.single ⟨i, V, v⟩ 1, by simp [a]⟩) _ fun k => congrFun df (y, k)
    filter_upwards [this, eventually_isTest hO, eventually_isTest (lc.eventually_eq y)] with V ⟨x, e⟩ v c
    refine ⟨x, funext fun y' => ?_⟩
    change (a x).1 y' = _
    rw [e, hind V v, indicator_apply]
    split_ifs with h
    exacts [(c.3 h).symm, rfl]
  · refine sum_eq_zero_of_local (s := x.support) (fun j _ => (dist j.1).smul (x j)) (fun j _ => j.2.2) fun y => ?_
    by_cases hy : y ∈ O
    swap
    · exact .of_forall fun _ => Finset.sum_eq_zero fun j _ => if_neg fun h => hy (j.2.2.3 h).1
    obtain ⟨h, e⟩ := sol y hy
    have : Germ.coeAddHom (smallTestSets y) (∑ j ∈ x.support, x j • if y ∈ j.2.1 then m j.1 else 0) = h ((a x).1 y) := by
      simp only [ha, map_sum, map_zsmul]
      refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
      split_ifs with k
      exacts [(e _ (j.2.2.3 k).2).symm, by rw [map_zero, map_zero]]
    rw [show a x = 0 from hx] at this
    filter_upwards [Germ.coe_eq.1 (this.trans h.map_zero)] with V e
    simpa [ite_apply] using e
  · refine (congrArg φ (Subtype.ext (funext fun y => ?_))).trans (φ.map_add (ind U w) (ind U' w))
    have : y ∈ U → y ∉ U' := fun h => Set.disjoint_left.1 dis h
    simp only [AddSubgroup.coe_add, Pi.add_apply, hind _ t, hind _ t', hind _ (t.union t')]
    by_cases h : y ∈ U <;> simp [h, this]
  · simpa [a, b] using hφ (.single ⟨i, U, t.of_sub (subset_inter t.3 s)⟩ 1)

end ArtinAllFields.Kron.Lin
