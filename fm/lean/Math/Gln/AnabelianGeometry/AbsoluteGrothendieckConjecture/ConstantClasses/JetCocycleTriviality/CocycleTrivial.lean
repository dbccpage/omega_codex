import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.JetCocycleTriviality.FixedVectors

namespace AbsoluteGrothendieck.ConstantClassPlane.JetCocycleTriviality
open Matrix PowerSeries
noncomputable section

variable {K : Type} [Field K] [CharZero K] {V : Type} [AddCommGroup V] [Module K⟦X⟧ V]

theorem exists_trivialising_matrix_of_eigenvector_span (Θ : V →ₗ[K⟦X⟧] V) {G : Type} (a : G → K →+* K)
    (S : ∀ σ, V →ₛₗ[PowerSeries.map (a σ)] V) {m N : ℕ} (e : Fin m → V)
    (c : G → Matrix (Fin m) (Fin m) K⟦X⟧) (v : Fin N → V) (w : Fin N → ℕ)
    (he : ∀ i, Θ (e i) = e i) (hS : ∀ σ i, S σ (e i) = ∑ l, c σ l i • e l)
    (hv1 : ∀ σ l, w l = 1 → S σ (v l) = v l) (hv2 : ∀ l, Θ (v l) = (w l : K⟦X⟧) • v l)
    (hv3 : ∀ u, ∃ x : Fin N → K, u = ∑ l, (C (x l) : K⟦X⟧) • v l)
    (hind : ∀ f : Fin m → K⟦X⟧, ∑ i, f i • e i = 0 → ∀ i, constantCoeff (f i) = 0) :
    ∃ g : Matrix (Fin m) (Fin m) K⟦X⟧, (g.map (constantCoeff (R := K))).det ≠ 0 ∧
      ∀ σ k, ∑ l, (c σ * g.map (PowerSeries.map (a σ)) - g) l k • e l = 0 := by
  classical
  have hSe : ∀ σ (f : Fin m → K⟦X⟧), S σ (∑ i, f i • e i) =
      ∑ l, (∑ i, c σ l i * PowerSeries.map (a σ) (f i)) • e l := by
    intro σ f
    simp only [map_sum, LinearMap.map_smulₛₗ, hS, Finset.smul_sum, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm]
  have hSv : ∀ σ (x : Fin N → K), (∀ l, w l ≠ 1 → x l = 0) →
      S σ (∑ l, (C (x l) : K⟦X⟧) • v l) = ∑ l, (C (a σ (x l)) : K⟦X⟧) • v l := by
    intro σ x hx
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [LinearMap.map_smulₛₗ, PowerSeries.map_C]
    by_cases hl : w l = 1
    · rw [hv1 σ l hl]
    · simp [hx l hl]
  have hW : ∀ σ, ∀ x ∈ weightOneCoordinates (K := K) e v w, (fun l => a σ (x l)) ∈ weightOneCoordinates (K := K) e v w := by
    rintro σ x ⟨h1, f, hf⟩
    exact ⟨fun l hl => by simp [h1 l hl], _, by rw [← hSe σ f, hf, hSv σ x h1]⟩
  obtain ⟨g0, hg0, hA⟩ := exists_det_ne_zero_columns_mem_of_span_top {y : Fin m → K | ∃ f : Fin m → K⟦X⟧,
      (∀ σ, S σ (∑ i, f i • e i) = ∑ i, f i • e i) ∧ y = fun i => constantCoeff (f i)} (by
    intro y _
    obtain ⟨x0, hx0⟩ := hv3 (∑ i, (C (y i) : K⟦X⟧) • e i)
    obtain ⟨x, hx1, hx2⟩ := exists_eq_sum_C_smul_of_card_le Θ v w hv2 _ (by simp only [map_sum, map_smul, he]) _ x0 hx0 le_rfl
    have h1 := mem_span_fixed_of_stable a _ hW x ⟨hx1, _, hx2⟩
    have h2 : ∃ f : Fin m → K⟦X⟧, ∑ i, f i • e i = ∑ l, (C (x l) : K⟦X⟧) • v l ∧
        (fun i => constantCoeff (f i)) ∈ Submodule.span K {y : Fin m → K | ∃ f : Fin m → K⟦X⟧,
          (∀ σ, S σ (∑ i, f i • e i) = ∑ i, f i • e i) ∧ y = fun i => constantCoeff (f i)} := by
      clear hx1 hx2
      induction h1 using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨⟨h3, f, hf⟩, h4⟩ := hu
        refine ⟨f, hf, Submodule.subset_span ⟨f, fun σ => ?_, rfl⟩⟩
        rw [hf, hSv σ u h3]; simp only [h4]
      | zero => exact ⟨0, by simp, by
          simp only [Pi.zero_apply, map_zero]; exact Submodule.zero_mem _⟩
      | add u u' _ _ h3 h4 =>
        obtain ⟨f, hf, h3⟩ := h3
        obtain ⟨f', hf', h4⟩ := h4
        refine ⟨f + f', by simp [add_smul, Finset.sum_add_distrib, hf, hf'], ?_⟩
        simp only [Pi.add_apply, map_add]
        exact Submodule.add_mem _ h3 h4
      | smul t u _ h3 =>
        obtain ⟨f, hf, h3⟩ := h3
        refine ⟨fun i => C t * f i, by
          simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_smul, ← Finset.smul_sum, hf], ?_⟩
        simp only [map_mul, constantCoeff_C]
        exact Submodule.smul_mem _ t h3
    obtain ⟨f, hf, h3⟩ := h2
    have h4 := hind (fun i => f i - C (y i)) (by
      simp only [sub_smul, Finset.sum_sub_distrib]; rw [hf, ← hx2, sub_self])
    have h5 : y = fun i => constantCoeff (f i) := by
      funext i
      have := h4 i
      rw [map_sub, constantCoeff_C] at this
      exact (sub_eq_zero.mp this).symm
    rw [h5]; exact h3)
  choose f hf hf0 using hA
  refine ⟨Matrix.of fun i k => f k i, ?_, fun σ k => ?_⟩
  · have : (Matrix.of fun i k => f k i).map (constantCoeff (R := K)) = g0 := by
      ext i k; exact (congrFun (hf0 k) i).symm
    rw [this]; exact hg0
  · have := hf k σ
    rw [hSe] at this
    simp only [Matrix.sub_apply, mul_apply, map_apply, of_apply, sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr this

end
end AbsoluteGrothendieck.ConstantClassPlane.JetCocycleTriviality
