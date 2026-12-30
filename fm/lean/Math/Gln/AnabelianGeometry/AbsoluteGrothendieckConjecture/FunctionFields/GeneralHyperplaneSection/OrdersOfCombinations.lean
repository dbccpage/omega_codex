import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PointsAndPlaces

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
variable {k' : Type} [Field k'] [CharZero k'] [IsAlgClosed k'] [Algebra k k'] {F' : Type} [Field F']
  [Algebra (RatFunc k') F'] [FiniteDimensional (RatFunc k') F'] [Algebra k' F']
  [IsScalarTower k' (RatFunc k') F'] {ι : F →+* F'}

theorem valuation_combination_sub_value_lt_one {V' : Place k' F'} {φ : F →ₐ[k] k'} (hφ : IsVal ι V' φ) {n : ℕ} (c : Fin n → k')
    (g : Fin n → F) :
    V'.1.valuation (∑ j, algebraMap k' F' (c j) * ι (g j) - algebraMap k' F' (∑ j, c j * φ (g j))) < 1 := by
  have hrw : ∑ j, algebraMap k' F' (c j) * ι (g j) - algebraMap k' F' (∑ j, c j * φ (g j)) =
      ∑ j, algebraMap k' F' (c j) * (ι (g j) - algebraMap k' F' (φ (g j))) := by
    simp only [map_sum, map_mul, mul_sub, Finset.sum_sub_distrib]
  rw [hrw]
  refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V'.1.valuation_le_one_iff _).2 (V'.2.1 _))) (hφ (g j))

theorem ord_new (hι : IsConstExt k k' ι) {V' : Place k' F'} {φ : F →ₐ[k] k'} (hφ : IsVal ι V' φ)
    {n : ℕ} (c : Fin n → k') (g : Fin n → F) :
    (∑ j, c j * φ (g j) ≠ 0 → ord V' (∑ j, algebraMap k' F' (c j) * ι (g j)) = 0) ∧
    (∑ j, c j * φ (g j) = 0 → ∑ j, algebraMap k' F' (c j) * ι (g j) = 0 ∨
      1 ≤ ord V' (∑ j, algebraMap k' F' (c j) * ι (g j))) := by
  have h := valuation_combination_sub_value_lt_one hφ c g
  set z := ∑ j, algebraMap k' F' (c j) * ι (g j)
  set C := ∑ j, c j * φ (g j)
  refine ⟨fun hC => ?_, fun hC => ?_⟩
  · have hCv : V'.1.valuation (algebraMap k' F' C) = 1 := places_val_const V' hC
    have hz : V'.1.valuation z = 1 := by
      have : z = algebraMap k' F' C + (z - algebraMap k' F' C) := by ring
      rw [this, Valuation.map_add_eq_of_lt_left _ (by rw [hCv]; exact h), hCv]
    obtain ⟨t, ht⟩ := exists_isUnif_thm V'
    exact ord_eq_of_val V' ht (by rw [hz, zpow_zero])
  · rw [hC, map_zero, sub_zero] at h
    exact (val_lt_one_iff V' z).1 h

theorem ord_combination_eq_iInf_ord (hι : IsConstExt k k' ι) {V' : Place k' F'} {V : Place k F} (h : Over ι V' V)
    {n : ℕ} (θ : Fin (n + 1) → k') (hθ : LinearIndependent k θ) (f : Fin (n + 1) → F)
    (hf : ∀ i, f i ≠ 0) :
    ∑ i, algebraMap k' F' (θ i) * ι (f i) ≠ 0 ∧
      ord V' (∑ i, algebraMap k' F' (θ i) * ι (f i)) = ⨅ i, ord V (f i) := by
  obtain ⟨j0, hj0⟩ := exists_eq_ciInf_of_finite (f := fun i => ord V (f i))
  have hmax : ∀ j, V.1.valuation (f j) ≤ V.1.valuation (f j0) := fun j =>
    (val_le_iff V (hf j) (hf j0)).2 (by rw [hj0]; exact ciInf_le (Set.finite_range _).bddBelow j)
  have hv := valuation_sum_eq_of_linearIndependent hι h (fun g hg => exists_value_thm V hg) θ hθ f j0 (hf j0) hmax
  have hι0 : ι (f j0) ≠ 0 := (map_ne_zero ι).2 (hf j0)
  have hs : ∑ i, algebraMap k' F' (θ i) * ι (f i) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hv
    exact hι0 ((Valuation.zero_iff _).1 hv.symm)
  refine ⟨hs, ?_⟩
  have e1 := (val_le_iff V' hs hι0).1 hv.le
  have e2 := (val_le_iff V' hι0 hs).1 hv.ge
  rw [le_antisymm e2 e1, pt_ord hι h, ← hj0]

theorem indep_img (hι : IsConstExt k k' ι) {n : ℕ} (f : Fin n → F) (hf : LinearIndependent k f)
    (w : Fin n → k') (h : ∑ i, algebraMap k' F' (w i) * ι (f i) = 0) : ∀ i, w i = 0 := by
  classical
  let W := Submodule.span k (Set.range w)
  have hWf : FiniteDimensional k W := FiniteDimensional.span_of_finite k (Set.finite_range w)
  have hmem : ∀ i, w i ∈ W := fun i => Submodule.subset_span ⟨i, rfl⟩
  let b := Module.finBasis k W
  let a : Fin n → Fin (Module.finrank k W) → k := fun i j => b.repr ⟨w i, hmem i⟩ j
  have hw : ∀ i, w i = ∑ j, a i j • (b j : k') := by
    intro i
    have := b.sum_repr ⟨w i, hmem i⟩
    calc w i = ((⟨w i, hmem i⟩ : W) : k') := rfl
      _ = ((∑ j, b.repr ⟨w i, hmem i⟩ j • b j : W) : k') := by rw [this]
      _ = ∑ j, a i j • (b j : k') := by
        simp only [a, AddSubmonoidClass.coe_finset_sum, SetLike.val_smul]
  have hsum : ∑ j, algebraMap k' F' (b j : k') * ι (∑ i, a i j • f i) = 0 := by
    rw [← h]
    have e : ∀ i, algebraMap k' F' (w i) * ι (f i) =
        ∑ j, algebraMap k' F' (b j : k') * ι (a i j • f i) := by
      intro i
      rw [hw i, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, hι.const]
      ring
    simp only [e, map_sum, Finset.mul_sum]
    exact Finset.sum_comm
  have hb : LinearIndependent k (fun j => (b j : k')) := b.linearIndependent.map' W.subtype (by simp)
  have h0 := pt_indep hι _ _ _ hb hsum
  have ha : ∀ i j, a i j = 0 := fun i j =>
    Fintype.linearIndependent_iff.1 hf (fun i => a i j) (h0 j) i
  intro i
  rw [hw i]
  simp [ha]

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
