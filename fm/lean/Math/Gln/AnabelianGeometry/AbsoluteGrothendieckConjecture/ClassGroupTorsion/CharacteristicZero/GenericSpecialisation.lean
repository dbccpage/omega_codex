import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.CharacteristicZero.SpecialisationFilter

namespace AbsoluteGrothendieck.ClassGroupPTorsion
open Polynomial Filter
noncomputable section
variable {Ω : Type} [Field Ω] (k : Type) [Field k] [Algebra (RatFunc k) Ω]

theorem eventually_specialization_ratFunc (c : RatFunc k) : ∀ᶠ s : subringSpecialization Ω in pcF Ω k, algebraMap (RatFunc k) Ω c ∈ s.S ∧
    ∃ c' : RatFunc (Fb s.l), s.φ (algebraMap (RatFunc k) Ω c) = algebraMap (RatFunc (Fb s.l)) (pcO s.l) c' := by
  refine (eventually_good_specialization k (algebraMap (RatFunc k) Ω c)).mono fun s h => ⟨h.2.1, ?_⟩
  have h1 := h.2.2.1
  rw [minpoly.eq_X_sub_C, natDegree_X_sub_C] at h1
  obtain ⟨c', hc⟩ := minpoly.natDegree_eq_one_iff.1 h1
  exact ⟨c', hc.symm⟩

theorem eventually_specialization_mem_adjoin (G : Set Ω) {y : Ω} (hy : y ∈ IntermediateField.adjoin (RatFunc k) G) :
    ∀ᶠ s : subringSpecialization Ω in pcF Ω k, s.φ y ∈ IntermediateField.adjoin (RatFunc (Fb s.l)) (s.φ '' G) := by
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx => exact Eventually.of_forall fun s => IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩
  | algebraMap c =>
    filter_upwards [eventually_specialization_ratFunc (Ω := Ω) k c] with s h
    obtain ⟨c', hc⟩ := h.2
    rw [hc]; exact IntermediateField.algebraMap_mem _ _
  | add x y _ _ hx hy =>
    filter_upwards [hx, hy, eventually_mem_specialization_subring k x, eventually_mem_specialization_subring k y] with s h1 h2 h3 h4
    rw [specialization_map_add s h3 h4]; exact add_mem h1 h2
  | inv x _ hx =>
    filter_upwards [hx, eventually_mem_specialization_subring k x, eventually_mem_specialization_subring k x⁻¹] with s h1 h3 h4
    rw [specialization_map_inv s h3 h4]; exact inv_mem h1
  | mul x y _ _ hx hy =>
    filter_upwards [hx, hy, eventually_mem_specialization_subring k x, eventually_mem_specialization_subring k y] with s h1 h2 h3 h4
    rw [specialization_map_mul s h3 h4]; exact mul_mem h1 h2

theorem eventually_specialization_mem_span (G : Set Ω) {y : Ω} (hy : y ∈ Submodule.span (RatFunc k) G) :
    ∀ᶠ s : subringSpecialization Ω in pcF Ω k, s.φ y ∈ Submodule.span (RatFunc (Fb s.l)) (s.φ '' G) := by
  induction hy using Submodule.span_induction with
  | mem x hx => exact Eventually.of_forall fun s => Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => exact Eventually.of_forall fun s => by rw [specialization_map_zero]; exact zero_mem _
  | add x y _ _ hx hy =>
    filter_upwards [hx, hy, eventually_mem_specialization_subring k x, eventually_mem_specialization_subring k y] with s h1 h2 h3 h4
    rw [specialization_map_add s h3 h4]; exact add_mem h1 h2
  | smul c x _ hx =>
    filter_upwards [hx, eventually_mem_specialization_subring k x, eventually_specialization_ratFunc (Ω := Ω) k c] with s h1 h3 h4
    obtain ⟨c', hc⟩ := h4.2
    rw [Algebra.smul_def, specialization_map_mul s h4.1 h3, hc, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ h1

variable [Algebra k Ω] [IsScalarTower k (RatFunc k) Ω]

theorem eventually_specialization_aeval (w : Ω) (q : k[X]) : ∀ᶠ s : subringSpecialization Ω in pcF Ω k, ∃ q' : (Fb s.l)[X],
    s.φ (aeval w q) = aeval (s.φ w) q' := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb =>
    filter_upwards [ha, hb, eventually_mem_specialization_subring k (aeval w a), eventually_mem_specialization_subring k (aeval w b)] with s h1 h2 h3 h4
    obtain ⟨a', ha'⟩ := h1
    obtain ⟨b', hb'⟩ := h2
    exact ⟨a' + b', by rw [map_add, specialization_map_add s h3 h4, ha', hb', map_add]⟩
  | monomial n c =>
    filter_upwards [eventually_good_specialization k (algebraMap k Ω c), eventually_mem_specialization_subring k w] with s h1 h2
    obtain ⟨c', hc⟩ := h1.2.2.2 ⟨c, by rw [IsScalarTower.algebraMap_apply k (RatFunc k) Ω]; rfl⟩
    refine ⟨monomial n c', ?_⟩
    rw [aeval_monomial, aeval_monomial, specialization_map_mul s h1.2.1 (pow_mem h2 n), specialization_map_pow s h2, hc,
      IsScalarTower.algebraMap_apply (Fb s.l) (RatFunc (Fb s.l)) (pcO s.l)]
    rfl

omit [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω] in
theorem integral_iff_exists_monic_relation (w y : Ω) : IsIntegralOverAdjoin₂ k w y ↔
    ∃ (n : ℕ) (q : Fin n → k[X]), y ^ n + ∑ i : Fin n, aeval w (q i) * y ^ (i : ℕ) = 0 := by
  constructor
  · rintro ⟨P, hP, h⟩
    refine ⟨P.natDegree, fun i => P.coeff i, ?_⟩
    rw [eval₂_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, map_one, one_mul, add_comm,
      Finset.sum_range] at h
    exact h
  · rintro ⟨n, q, h⟩
    refine ⟨X ^ n + ∑ i : Fin n, C (q i) * X ^ (i : ℕ), monic_X_pow_add (degree_sum_fin_lt _), ?_⟩
    simpa [eval₂_finsetSum] using h

theorem eventually_integral_specialization {w y : Ω} (h : IsIntegralOverAdjoin₂ k w y) : ∀ᶠ s : subringSpecialization Ω in pcF Ω k, IsIntegralOverAdjoin₂ (Fb s.l) (s.φ w) (s.φ y) := by
  obtain ⟨n, q, h⟩ := (integral_iff_exists_monic_relation k w y).1 h
  filter_upwards [eventually_all.2 fun i : Fin n => eventually_specialization_aeval k w (q i),
    eventually_all.2 fun i : Fin n => eventually_mem_specialization_subring k (aeval w (q i)), eventually_mem_specialization_subring k y] with s h1 h2 h3
  choose q' hq' using h1
  refine (integral_iff_exists_monic_relation _ _ _).2 ⟨n, q', ?_⟩
  have h4 := congrArg s.φ h
  rw [specialization_map_zero, specialization_map_add s (pow_mem h3 n) (sum_mem fun i _ => mul_mem (h2 i) (pow_mem h3 _)), specialization_map_pow s h3,
    specialization_map_sum s _ _ fun i _ => mul_mem (h2 i) (pow_mem h3 _)] at h4
  rw [← h4]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [specialization_map_mul s (h2 i) (pow_mem h3 _), specialization_map_pow s h3, hq']

omit [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω] in
theorem integral_map_algHom_iff {E : Type} [Field E] [Algebra k E] (j : E →ₐ[k] Ω) (w y : E) :
    IsIntegralOverAdjoin₂ k (j w) (j y) ↔ IsIntegralOverAdjoin₂ k w y := by
  rw [integral_iff_exists_monic_relation, integral_iff_exists_monic_relation]
  refine exists_congr fun n => exists_congr fun q => ?_
  rw [← map_eq_zero_iff j j.toRingHom.injective]
  simp [aeval_algHom_apply]

end
end AbsoluteGrothendieck.ClassGroupPTorsion
