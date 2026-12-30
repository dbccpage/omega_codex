import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part26.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.AlmostPurity.InertiaLifting

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.Z
open Polynomial IntermediateField
open scoped Pointwise

variable {K F : Type} [Field K] [Field F] [Algebra K F] [IsGalois K F]

theorem exists_near_one_at_integral_conjugates (W : ValuationSubring F) (u : F) :
    ∃ b ∈ K⟮u⟯, ∀ σ : F ≃ₐ[K] F, (W.valuation (σ u) ≤ 1 → W.valuation (σ b - 1) < 1) ∧
      (1 < W.valuation (σ u) → W.valuation (σ b) < 1) := by
  have hi : IsIntegral K u := Algebra.IsIntegral.isIntegral u
  have hm := minpoly.monic hi
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image (Finset.range ((minpoly K u).natDegree + 1))
    (fun i => toLex (W.valuation (algebraMap K F ((minpoly K u).coeff i)), i)) ⟨0, by simp⟩
  set n := (minpoly K u).natDegree with hn
  set a : ℕ → F := fun i => algebraMap K F ((minpoly K u).coeff i) with ha
  have hsn : s ≤ n := by have := Finset.mem_range.1 hs; omega
  have hmx : ∀ i, i ≤ n → W.valuation (a i) ≤ W.valuation (a s) ∧
      (W.valuation (a i) = W.valuation (a s) → i ≤ s) := fun i hi' =>
    Prod.Lex.toLex_le_toLex'.1 (hmax i (Finset.mem_range.2 (by omega)))
  have han : a n = 1 := by simp [ha, hn, hm.coeff_natDegree]
  have h0 : W.valuation (a s) ≠ 0 := by
    have := (hmx n le_rfl).1
    rw [han, map_one] at this
    exact ne_zero_of_lt (lt_of_lt_of_le zero_lt_one this)
  have norms_le_uniformBound : ∀ i, n < i → a i = 0 := fun i hi' => by
    simp [ha, Polynomial.coeff_eq_zero_of_natDegree_lt hi']
  have h1 : ∀ i, W.valuation (a i) ≤ W.valuation (a s) := fun i => by
    rcases le_or_gt i n with h | h
    · exact (hmx i h).1
    · rw [norms_le_uniformBound i h, map_zero]; exact (zero_lt_iff.2 h0).le
  have h2 : ∀ j, s < j → W.valuation (a j) < W.valuation (a s) := fun j hj => by
    rcases le_or_gt j n with h | h
    · exact lt_of_le_of_ne (hmx j h).1 (fun e => by have := (hmx j h).2 e; omega)
    · rw [norms_le_uniformBound j h, map_zero]; exact zero_lt_iff.2 h0
  have has : a s ≠ 0 := (Valuation.ne_zero_iff _).1 h0
  refine ⟨(∑ j ∈ Finset.Ico s (n + 1), a j * u ^ (j - s)) / a s,
    div_mem (sum_mem fun j _ => mul_mem (_root_.algebraMap_mem _ _)
      (pow_mem (mem_adjoin_simple_self K u) _)) (_root_.algebraMap_mem _ _), fun σ => ?_⟩
  have hσ : σ ((∑ j ∈ Finset.Ico s (n + 1), a j * u ^ (j - s)) / a s)
      = (∑ j ∈ Finset.Ico s (n + 1), a j * (σ u) ^ (j - s)) / a s := by
    simp only [map_div₀, map_sum, map_mul, map_pow, ha, AlgEquiv.commutes]
  have hx : ∑ i ∈ Finset.range (n + 1), a i * (σ u) ^ i = 0 := by
    have h3 : aeval (σ u) (minpoly K u) = 0 := by
      rw [aeval_algHom_apply, minpoly.aeval, map_zero]
    rw [aeval_eq_sum_range] at h3
    simpa [Algebra.smul_def] using h3
  obtain ⟨c1, c2⟩ := valuation_sum_Ico_upper_part_lt W.valuation a n s hsn h1 h2 h0 (σ u) hx
  rw [hσ]
  constructor
  · intro hv
    have e : (∑ j ∈ Finset.Ico s (n + 1), a j * (σ u) ^ (j - s)) / a s - 1
        = (∑ j ∈ Finset.Ico s (n + 1), a j * (σ u) ^ (j - s) - a s) / a s := by field_simp
    rw [e, map_div₀]; exact (div_lt_one₀ (zero_lt_iff.2 h0)).2 (c1 hv)
  · intro hv
    rw [map_div₀]; exact (div_lt_one₀ (zero_lt_iff.2 h0)).2 (c2 hv)

omit [IsGalois K F] in
theorem df_eq {y x : F} (hx : x ∈ K⟮y⟯) (σ τ : F ≃ₐ[K] F) (h : σ y = τ y) : σ x = τ x := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff K x).1 hx
  have e : ∀ (q : K[X]) (ρ : F ≃ₐ[K] F), ρ (aeval y q) = aeval (ρ y) q := fun q ρ =>
    (aeval_algHom_apply ρ y q).symm
  rw [map_div₀, map_div₀, e, e, e, e, h]

theorem df_kf (W : ValuationSubring F) {y : F}
    (hy : ∀ σ : F ≃ₐ[K] F, (∀ a, σ a ∈ W ↔ a ∈ W) → σ y = y) (τ : F ≃ₐ[K] F) (hτ : τ y ≠ y) :
    ∃ a ∈ K⟮y⟯, ¬ (τ a ∈ W ↔ a ∈ W) := by
  by_contra hcon
  push Not at hcon
  have hm : ∀ x, x ∈ τ⁻¹ • W ↔ τ x ∈ W := fun x => by
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]; rfl
  obtain ⟨t, ht⟩ := ProPGrothendieck.SenTheoryCharts.exists_smul_valuationSubring_eq (M := K⟮y⟯) (L := F) W (τ⁻¹ • W)
    (fun a => by rw [hm]; exact (hcon _ a.2).symm)
  apply hτ
  have h1 := hy (τ * t.restrictScalars K) (fun a => by
    have h2 : (τ * t.restrictScalars K) a = τ (t a) := rfl
    rw [h2, ← hm, ← ht]
    exact ValuationSubring.smul_mem_pointwise_smul_iff (g := t))
  have h3 : t y = y := t.commutes ⟨y, mem_adjoin_simple_self K y⟩
  have h4 : (τ * t.restrictScalars K) y = τ (t y) := rfl
  rwa [h4, h3] at h1
end ProPGrothendieck.MotivicMarkedExtensions.T1.Z
