import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StokesOnQuotient.SlabPairingWeight
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory Complex Filter
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.SlabStokes
open ArtinGalois.Z

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem logWindowSet_eq {D : Set X.Z} (hD : X.IsStrictFundamentalDomain D) (T : X.Z → ℂ)
    (hs : ∀ r : ℝ, 0 < r → ∀ z : X.Z, z.1 ∈ X.cone →
      T (sc X r z) = (((r ^ (1 + X.q' + X.q))⁻¹ : ℝ) : ℂ) * T z)
    (hi : ∀ D', X.IsStrictFundamentalDomain D' → IntegrableOn T (X.slab D') X.μ)
    (he : ∀ D', X.IsStrictFundamentalDomain D' → ∫ z in X.slab D', T z ∂X.μ = ∫ z in X.slab D, T z ∂X.μ) (t : ℝ) :
    IntegrableOn T (logWindowSet X D t) X.μ ∧ ∫ z in logWindowSet X D t, T z ∂X.μ = ∫ z in X.slab D, T z ∂X.μ := by
  have hk : (0 : ℝ) < ((N * Fintype.card X.Φ : ℕ) : ℝ) := by exact_mod_cast card_pos X
  set r := Real.exp (t / ((N * Fintype.card X.Φ : ℕ) : ℝ))
  have hr : 0 < r := Real.exp_pos _
  have ht : ((N * Fintype.card X.Φ : ℕ) : ℝ) * Real.log r = t := by
    rw [Real.log_exp]; field_simp
  have hD' := fd_sc X hD hr
  have hc : ((r ^ (1 + X.q' + X.q) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hpt : ∀ z, (X.slab (sc X r ⁻¹' D)).indicator T z =
      ((r ^ (1 + X.q' + X.q) : ℝ) : ℂ) * (logWindowSet X D t).indicator T (sc X r z) := by
    intro z
    by_cases h : z ∈ X.slab (sc X r ⁻¹' D)
    · have h' := (mem_slab_preimage_sc_iff_mem_logWindowSet X hD hr z).1 h
      rw [ht] at h'
      rw [Set.indicator_of_mem h, Set.indicator_of_mem h', hs r hr z (hD'.2.1 z h.1), ← mul_assoc,
        ofReal_inv, mul_inv_cancel₀ hc, one_mul]
    · have h' : sc X r z ∉ logWindowSet X D t := by
        rw [← ht]; exact fun h'' => h ((mem_slab_preimage_sc_iff_mem_logWindowSet X hD hr z).2 h'')
      rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h', mul_zero]
  have hmS := measurableSet_slab₆ X hD'.1
  have hmW := logWindowSet_meas X hD.1 t
  have hfun : (X.slab (sc X r ⁻¹' D)).indicator T =
      fun z => ((r ^ (1 + X.q' + X.q) : ℝ) : ℂ) * (logWindowSet X D t).indicator T (sc X r z) := funext hpt
  constructor
  · have h1 : Integrable ((X.slab (sc X r ⁻¹' D)).indicator T) X.μ := (integrable_indicator_iff hmS).2 (hi _ hD')
    rw [hfun] at h1
    have h2 : Integrable ((logWindowSet X D t).indicator T ∘ sc X r) X.μ := by
      refine (h1.const_mul (((r ^ (1 + X.q' + X.q) : ℝ) : ℂ)⁻¹)).congr (Eventually.of_forall fun z => ?_)
      simp only [Function.comp]
      rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    exact (integrable_indicator_iff hmW).1 ((integrable_sc X hr _).1 h2)
  · rw [← he _ hD', ← integral_indicator hmS, ← integral_indicator hmW, hfun, integral_const_mul,
      integral_sc X hr ((logWindowSet X D t).indicator T), ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ (by positivity),
      ofReal_one, one_mul]

theorem mem_pieces {D : Set X.Z} {z : X.Z} (hz : z ∈ D) (h1 : -2 ≤ Real.log (X.m z)) (h2 : Real.log (X.m z) ≤ 3) :
    z ∈ logWindowSet X D (-2) ∪ logWindowSet X D (-1) ∪ logWindowSet X D 0 ∪ logWindowSet X D 1 ∪ logWindowSet X D 2 := by
  by_cases a : Real.log (X.m z) ≤ -1
  · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hz, h1, by linarith⟩)))
  by_cases b : Real.log (X.m z) ≤ 0
  · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hz, by linarith, by linarith⟩)))
  by_cases c : Real.log (X.m z) ≤ 1
  · exact Or.inl (Or.inl (Or.inr ⟨hz, by linarith, by linarith⟩))
  by_cases d : Real.log (X.m z) ≤ 2
  · exact Or.inl (Or.inr ⟨hz, by linarith, by linarith⟩)
  · exact Or.inr ⟨hz, by linarith, by linarith⟩

end
end ArtinGaloisProofs.SlabStokes
