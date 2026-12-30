import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.ResidueMap

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence Polynomial
open scoped Classical
theorem chr_int {K k ι : Type} [Field K] [Field k] [Infinite k] {O : ValuationSubring K} {π : K → k} (h : IsResidueMap₂ O π) (s : Finset ι) (t : ι → K) (m : ι → ℕ)
    (hm : ∀ i, 1 ≤ m i) (H : ∀ a ∈ O, ∏ i ∈ s, (t i - a) ^ m i ∈ O) : ∀ i ∈ s, t i ∈ O := by
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (s.image fun i => π (t i))
  obtain ⟨a, ha, rfl⟩ := h.sur y
  have h1 : ∀ i, t i ∉ O → 1 < O.valuation (t i - a) := fun i hi => by
    rw [← not_le, O.valuation_le_one_iff]
    exact fun e => hi (by simpa using add_mem e ha)
  have h2 : ∀ i ∈ s, 1 ≤ O.valuation (t i - a) := fun i hi => by
    by_cases e : t i ∈ O
    · rw [← not_lt, ← h.eq_iff e ha]
      exact fun e' => hy (Finset.mem_image.2 ⟨i, hi, e'⟩)
    · exact (h1 i e).le
  intro i hi
  by_contra e
  have := (O.valuation_le_one_iff _).2 (H a ha)
  rw [map_prod, ← Finset.mul_prod_erase s _ hi] at this
  have h3 : 1 ≤ ∏ j ∈ s.erase i, O.valuation ((t j - a) ^ m j) :=
    Finset.one_le_prod' fun j hj => by rw [map_pow]; exact one_le_pow₀ (h2 j (Finset.mem_of_mem_erase hj))
  have h4 : 1 < O.valuation ((t i - a) ^ m i) := by rw [map_pow]; exact one_lt_pow₀ (h1 i e) (by have := hm i; omega)
  exact absurd this (not_le.2 (h4.trans_le (le_mul_of_one_le_right' h3)))
theorem count_roots_prod_X_sub_C_pow {k ι : Type} [Field k] (s : Finset ι) (α : ι → k) (m : ι → ℕ) (c : k) :
    (∏ i ∈ s, (X - C (-α i)) ^ m i).roots.count (-c) = ∑ i ∈ s with α i = c, m i := by
  rw [roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _)), Multiset.count_bind, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [roots_pow, roots_X_sub_C, Multiset.count_nsmul, Multiset.count_singleton]
  by_cases e : α i = c
  · simp [e]
  · simp [e, Ne.symm e]
theorem chr_cnt {k ι ι' : Type} [Field k] [Infinite k] (s : Finset ι) (α : ι → k) (m : ι → ℕ) (s' : Finset ι') (α' : ι' → k) (m' : ι' → ℕ)
    (H : ∀ a, ∏ i ∈ s, (α i - a) ^ m i = ∏ i ∈ s', (α' i - a) ^ m' i) (c : k) : ∑ i ∈ s with α i = c, m i = ∑ i ∈ s' with α' i = c, m' i := by
  rw [← count_roots_prod_X_sub_C_pow, ← count_roots_prod_X_sub_C_pow]
  congr 2
  refine Polynomial.funext fun z => ?_
  simpa [eval_prod, add_comm] using H (-z)
theorem chr_sep {A k ι : Type} [CommRing A] [Field k] [Finite ι] (χ : ι → A →+* k) (ψ : A →+* k) (H : ∀ y, ∃ a, ψ a = y ∧ ∀ i, χ i a = y) :
    ∃ b, ψ b = 1 ∧ ∀ i, χ i b = if χ i = ψ then 1 else 0 := by
  have := Fintype.ofFinite ι
  have h : ∀ i, ∃ b, ψ b = 1 ∧ (χ i ≠ ψ → χ i b = 0) := fun i => by
    by_cases e : χ i = ψ
    · exact ⟨1, map_one _, fun h => absurd e h⟩
    · obtain ⟨f, hf⟩ := DFunLike.ne_iff.1 e
      obtain ⟨a, ha, ha'⟩ := H (χ i f)
      obtain ⟨c, hc, -⟩ := H (ψ f - χ i f)⁻¹
      exact ⟨(f - a) * c, by rw [map_mul, map_sub, ha, hc, mul_inv_cancel₀ (sub_ne_zero.2 hf.symm)], fun _ => by simp [ha' i]⟩
  choose b hb using h
  have h1 : ψ (∏ i, b i) = 1 := by simp [map_prod, fun i => (hb i).1]
  refine ⟨∏ i, b i, h1, fun i => ?_⟩
  split_ifs with e
  · rw [e, h1]
  · rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) ((hb i).2 e)
end ProPGrothendieck.NodalCurveReduction
