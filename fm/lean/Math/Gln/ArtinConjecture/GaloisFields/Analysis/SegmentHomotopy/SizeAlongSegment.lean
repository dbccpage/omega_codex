import Gln.ArtinConjecture.GaloisFields.Analysis.SegmentHomotopy.QuadraticFormLowerBound
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6seg
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

lemma q_seg (x' y : X.H) (t : ℝ) (σ : X.Φ) (v : Fin N → ℂ) :
    (star v ⬝ᵥ hm (((1 - t) • x' + t • y) σ) *ᵥ v).re =
      (1 - t) * (star v ⬝ᵥ hm (x' σ) *ᵥ v).re + t * (star v ⬝ᵥ hm (y σ) *ᵥ v).re := by
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hermitianMatrix_map_add₂, hermitianMatrix_map_smul₂, hermitianMatrix_map_smul₂, add_mulVec, smul_mulVec,
    smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, Complex.add_re, smul_eq_mul, smul_eq_mul,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul]

lemma sz_segment_le {Kc : Set X.H} (hK : IsCompact Kc) (hKc : Kc ⊆ X.cone) :
    ∃ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧ ∀ y ∈ Kc, ∀ x' ∈ X.cone, ∀ t ∈ Set.Icc (0:ℝ) 1,
      t * X.sz ((1 - t) • x' + t • y) ≤ C1 * (1 + ‖x'‖) ∧ X.sz ((1 - t) • x' + t • y) ≤ C2 * X.sz x' := by
  obtain ⟨c0, hc0, hlow⟩ := ArtinGaloisProofs.StabilizerFiniteness.lower (C := ⋃ σ : X.Φ, (fun x : X.H => x σ) '' Kc)
    (isCompact_iUnion fun σ => hK.image (continuous_apply σ))
    (fun x hx => by obtain ⟨σ, y, hy, rfl⟩ := Set.mem_iUnion.1 hx; exact hKc hy σ)
  obtain ⟨R0, hR0⟩ := hK.isBounded.exists_norm_le
  obtain ⟨R, hRd⟩ : ∃ R : ℝ, R = max R0 0 := ⟨_, rfl⟩
  have hR : 0 ≤ R := hRd ▸ le_max_right _ _
  have hyR : ∀ y ∈ Kc, ‖y‖ ≤ R := fun y hy => (hR0 y hy).trans (hRd ▸ le_max_left _ _)
  obtain ⟨D, hDd⟩ : ∃ D : ℝ, D = ∑ σ : X.Φ, ∑ i : Fin N, ∑ j : Fin N, (1:ℝ) := ⟨_, rfl⟩
  have hD : 0 ≤ D := by rw [hDd]; positivity
  have hDc : 0 ≤ D / c0 := div_nonneg hD hc0.le
  refine ⟨1 + R + D / c0, 1 + R + D / c0 + D, by positivity, by positivity, ?_⟩
  intro y hy x' hx' t ht
  have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
  have hS1 : 1 + ‖x'‖ ≤ X.sz x' := sz_ge X x'
  have hS : 0 < X.sz x' := by linarith [norm_nonneg x']
  obtain ⟨ct, hctd⟩ : ∃ ct : ℝ, ct = t * c0 + (1 - t) / X.sz x' := ⟨_, rfl⟩
  have hmin : min c0 (1 / X.sz x') ≤ ct := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_left c0 (1 / X.sz x')) ht.1
    have h2 := mul_le_mul_of_nonneg_left (min_le_right c0 (1 / X.sz x')) ht1
    rw [hctd, div_eq_mul_one_div (1 - t)]; linarith
  have hct : 0 < ct := lt_of_lt_of_le (lt_min hc0 (by positivity)) hmin
  have hyt : (1 - t) • x' + t • y ∈ X.cone := cone_convex X hx' (hKc hy) ht1 ht.1 (by ring)
  have hent : ∀ σ i j, ‖(hm (((1 - t) • x' + t • y) σ))⁻¹ i j‖ ≤ 1 / ct := fun σ i j => by
    have := inv_entry (hyt σ) (c := ct) (fun v => by
      rw [q_seg]
      have h1 := hlow (y σ) (Set.mem_iUnion.2 ⟨σ, y, hy, rfl⟩) v
      have h2 := norm_sq_le_sz_mul_form X hx' σ v
      have h2' : ‖v‖ ^ 2 / X.sz x' ≤ (star v ⬝ᵥ hm (x' σ) *ᵥ v).re := by rw [div_le_iff₀ hS]; linarith
      have e : ct * ‖v‖ ^ 2 = t * (c0 * ‖v‖ ^ 2) + (1 - t) * (‖v‖ ^ 2 / X.sz x') := by rw [hctd]; ring
      rw [e]
      linarith [mul_le_mul_of_nonneg_left h1 ht.1, mul_le_mul_of_nonneg_left h2' ht1]) i j
    rw [le_div_iff₀ hct]; linarith
  have hsum : ∑ σ, ∑ i, ∑ j, ‖(hm (((1 - t) • x' + t • y) σ))⁻¹ i j‖ ≤ D * (1 / ct) := by
    rw [hDd]; simp only [Finset.sum_mul, one_mul]
    exact Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hent σ i j
  have hnorm : ‖(1 - t) • x' + t • y‖ ≤ ‖x'‖ + R := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ht1, Real.norm_of_nonneg ht.1]
    have := hyR y hy
    nlinarith [mul_nonneg ht.1 (norm_nonneg x'), mul_le_mul_of_nonneg_left this ht.1, mul_le_mul_of_nonneg_right ht.2 hR]
  have hsz : X.sz ((1 - t) • x' + t • y) ≤ 1 + (‖x'‖ + R) + D * (1 / ct) := by
    unfold Setup.sz; linarith
  have htc : t * (1 / ct) ≤ 1 / c0 := by
    rw [mul_one_div, div_le_div_iff₀ hct hc0, hctd]
    have : 0 ≤ (1 - t) / X.sz x' := div_nonneg ht1 hS.le
    nlinarith
  have hic : 1 / ct ≤ 1 / c0 + X.sz x' := by
    rcases le_total c0 (1 / X.sz x') with h | h
    · have := one_div_le_one_div_of_le hc0 ((min_eq_left h) ▸ hmin)
      linarith
    · have := one_div_le_one_div_of_le (by positivity) ((min_eq_right h) ▸ hmin)
      rw [one_div_one_div] at this
      have : 0 ≤ 1 / c0 := by positivity
      linarith
  constructor
  · have h1 : t * X.sz ((1 - t) • x' + t • y) ≤ t * (1 + (‖x'‖ + R)) + D * (t * (1 / ct)) := by
      nlinarith [mul_le_mul_of_nonneg_left hsz ht.1]
    have h2 : t * (1 + (‖x'‖ + R)) ≤ 1 + (‖x'‖ + R) := by nlinarith [norm_nonneg x', ht.2]
    have h3 : D * (t * (1 / ct)) ≤ D / c0 := by
      have := mul_le_mul_of_nonneg_left htc hD; linarith [show D * (1 / c0) = D / c0 from mul_one_div D c0]
    nlinarith [mul_nonneg (add_nonneg hR hDc) (norm_nonneg x')]
  · have h3 : D * (1 / ct) ≤ D / c0 + D * X.sz x' := by
      have := mul_le_mul_of_nonneg_left hic hD; rw [mul_add] at this
      linarith [show D * (1 / c0) = D / c0 from mul_one_div D c0]
    nlinarith [mul_nonneg (add_nonneg hR hDc) (show 0 ≤ X.sz x' - 1 by linarith [norm_nonneg x'])]

end ArtinGaloisProofs.z6seg
