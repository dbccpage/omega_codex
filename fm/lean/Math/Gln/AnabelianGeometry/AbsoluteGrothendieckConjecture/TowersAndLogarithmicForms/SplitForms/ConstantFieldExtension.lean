import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.SplitForms.LinearDisjointness

namespace AbsoluteGrothendieck.CrossedProductTowers.SplitForms
open MvPolynomial

noncomputable section
variable {K C Ω : Type} [Field K] [Field C] [Field Ω] [Algebra K C] [Algebra K Ω] [Algebra C Ω] [IsScalarTower K C Ω]

theorem coeff_eq_zero_of_linearIndependent_constExt [IsAlgClosed K] (F : IntermediateField K Ω) {τ : Ω} (hτ : τ ∈ F) (ht : Transcendental C τ)
    (hrel : ∀ u ∈ F, u ≠ 0 →
      ∃ r : Polynomial (Polynomial K), r.coeff 0 ≠ 0 ∧ r.eval₂ (Polynomial.aeval τ).toRingHom u = 0)
    {ι : Type} [Fintype ι] (v : ι → Ω) (hv : ∀ i, v i ∈ F) (hind : LinearIndependent K v) (c : ι → C)
    (hc : ∑ i, algebraMap C Ω (c i) * v i = 0) (i0 : ι) : c i0 = 0 := by
  by_contra h0
  let A : Subalgebra K C := Algebra.adjoin K (insert (c i0)⁻¹ (Set.range c))
  have : Algebra.FiniteType K A :=
    (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_def.mpr ⟨_, (Set.finite_range c).insert _, rfl⟩)
  obtain ⟨φ⟩ := nonempty_algHom_of_finiteType_isAlgClosed (K := K) (A := A)
  let c' : ι → A := fun i => ⟨c i, Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩
  let d : A := ⟨(c i0)⁻¹, Algebra.subset_adjoin (Or.inl rfl)⟩
  have hd : c' i0 * d = 1 := Subtype.ext (mul_inv_cancel₀ h0)
  have h1 := linear_relation_specialization ((IsScalarTower.toAlgHom K C Ω).comp A.val) φ F hτ (by
    rw [injective_iff_map_eq_zero]
    intro q hq
    have h2 : Polynomial.aeval τ (q.map A.val.toRingHom) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact hq
    exact Polynomial.map_injective _ Subtype.val_injective
      ((transcendental_iff.mp ht _ h2).trans (Polynomial.map_zero _).symm)) hrel v hv c' hc
  have h3 := Fintype.linearIndependent_iff.mp hind (fun i => φ (c' i)) (by simpa [Algebra.smul_def] using h1) i0
  have h4 := congrArg φ hd
  rw [map_mul, h3, zero_mul, map_one] at h4
  exact zero_ne_one h4

theorem aeval_mul_eq_pow_mul_of_isHomogeneous₂ {n d : ℕ} {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous d) (a : Ω) (y : Fin n → Ω) :
    aeval (fun i => a * y i) f = a ^ d * aeval y f := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have : ∑ i ∈ m.support, m i = d := by
    rw [← hf (mem_support_iff.mp hm), Finsupp.weight_apply]; simp [Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]; ring

theorem homogeneous_vanishing_constant_field_extension [IsAlgClosed K] (F : IntermediateField K Ω) {τ : Ω} (hτ : τ ∈ F) (ht : Transcendental C τ)
    (hrel : ∀ u ∈ F, u ≠ 0 →
      ∃ r : Polynomial (Polynomial K), r.coeff 0 ≠ 0 ∧ r.eval₂ (Polynomial.aeval τ).toRingHom u = 0)
    {Ω' : Type} [Field Ω'] [Algebra K Ω'] [Algebra C Ω'] [IsScalarTower K C Ω'] {n d : ℕ} (r : Fin n → Ω)
    (hr : ∀ i, r i ∈ F) (y' : Fin n → Ω')
    (H : ∀ g : MvPolynomial (Fin n) K, g.IsHomogeneous d → aeval r g = 0 → aeval y' g = 0)
    (f : MvPolynomial (Fin n) C) (hf : f.IsHomogeneous d) (h0 : aeval r f = 0) : aeval y' f = 0 := by
  classical
  let E : (f.support → K) →ₗ[K] Ω := Fintype.linearCombination K fun m => ∏ i, r i ^ m.1 i
  let E' : (f.support → K) →ₗ[K] Ω' := Fintype.linearCombination K fun m => ∏ i, y' i ^ m.1 i
  have hker : ∀ a, E a = 0 → E' a = 0 := by
    intro a ha
    have := H (∑ m : f.support, monomial m.1 (a m)) (IsHomogeneous.sum _ _ _ fun m _ =>
      isHomogeneous_monomial _ (by rw [← hf (mem_support_iff.mp m.2), Finsupp.degree_eq_weight_one]; rfl)) (by
      simpa [E, Fintype.linearCombination_apply, aeval_monomial, Finsupp.prod_fintype, Algebra.smul_def] using ha)
    simpa [E', Fintype.linearCombination_apply, aeval_monomial, Finsupp.prod_fintype, Algebra.smul_def] using this
  let b := Module.finBasis K (LinearMap.range E)
  choose a ha using fun l => (b l).2
  let α : f.support → _ → K := fun m => b.repr ⟨E (Pi.single m 1), _, rfl⟩
  have hE : ∀ m : f.support, ∏ i, r i ^ m.1 i = ∑ l, algebraMap K Ω (α m l) * (b l : Ω) := by
    intro m
    have := congrArg Subtype.val (b.sum_repr ⟨E (Pi.single m 1), _, rfl⟩)
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at this
    simp only [← Algebra.smul_def, α]
    rw [this]; simp [E]
  have hE' : ∀ m : f.support, ∏ i, y' i ^ m.1 i = ∑ l, algebraMap K Ω' (α m l) * E' (a l) := by
    intro m
    have := hker (Pi.single m 1 - ∑ l, α m l • a l) (by
      simp only [map_sub, map_sum, map_smul, ha]
      simp only [Algebra.smul_def, ← hE m]; simp [E])
    simp only [map_sub, map_sum, map_smul, sub_eq_zero] at this
    simp only [← Algebra.smul_def]
    rw [← this]; simp [E']
  have hbF : ∀ l, (b l : Ω) ∈ F := by
    intro l
    rw [← ha l]
    simp only [E, Fintype.linearCombination_apply]
    exact sum_mem fun m _ => F.smul_mem (prod_mem fun i _ => pow_mem (hr i) _)
  have hz := coeff_eq_zero_of_linearIndependent_constExt F hτ ht hrel (fun l => (b l : Ω)) hbF
    (b.linearIndependent.map' (LinearMap.range E).subtype (Submodule.ker_subtype _))
    (fun l => ∑ m : f.support, f.coeff m * algebraMap K C (α m l)) (by
      rw [aeval_def, eval₂_eq', ← Finset.sum_coe_sort] at h0
      simp only [hE, Finset.mul_sum] at h0
      rw [Finset.sum_comm] at h0
      simp only [map_sum, map_mul, ← IsScalarTower.algebraMap_apply, Finset.sum_mul, mul_assoc]
      exact h0)
  rw [aeval_def, eval₂_eq', ← Finset.sum_coe_sort]
  simp only [hE', Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ => ?_
  have := congrArg (fun x => algebraMap C Ω' x * E' (a l)) (hz l)
  simpa only [map_sum, map_mul, ← IsScalarTower.algebraMap_apply, Finset.sum_mul, mul_assoc, map_zero,
    zero_mul] using this

theorem aeval_eq_zero_on_affine_chart {Ω' : Type} [Field Ω'] [Algebra K Ω'] {n : ℕ} (r : Fin n → Ω) (r' : Fin n → Ω') (k : Fin n)
    (hk : r k = 1) (hk' : r' k = 1)
    (H : ∀ (d : ℕ) (g : MvPolynomial (Fin n) K), g.IsHomogeneous d → aeval r g = 0 → aeval r' g = 0)
    (g : MvPolynomial (Fin n) K) (h0 : aeval r g = 0) : aeval r' g = 0 := by
  have := H g.totalDegree (∑ i ∈ Finset.range (g.totalDegree + 1), homogeneousComponent i g * X k ^ (g.totalDegree - i))
    (IsHomogeneous.sum _ _ _ fun i hi => by
      have h1 := (homogeneousComponent_isHomogeneous i g).mul (isHomogeneous_X_pow k (g.totalDegree - i))
      rwa [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))] at h1) (by
    simp only [map_sum, map_mul, map_pow, aeval_X, hk, one_pow, mul_one]
    rw [← map_sum, sum_homogeneousComponent, h0])
  simp only [map_sum, map_mul, map_pow, aeval_X, hk', one_pow, mul_one] at this
  rwa [← map_sum, sum_homogeneousComponent] at this

end
end AbsoluteGrothendieck.CrossedProductTowers.SplitForms
